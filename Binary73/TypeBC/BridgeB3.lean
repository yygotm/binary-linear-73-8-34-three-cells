import Binary73.TypeBC.BridgeB2
import Binary73.TypeBC.BridgeFinB2








namespace Binary73.TypeBC.Bridge
open BinaryBasics Binary58 CodeArithmetic Binary73.TypeBC.Model
open Binary73.Trunk51 (qbit)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

variable {C : BinaryCode 73} {U : Submodule F C}

theorem isStdL_cases (l1 l2 : Nat) (h : isStdL l1 l2 = true) :
    ∃ i < 3, l1 = stdL1 i ∧ l2 = stdL2 i := by
  have : (l1 = 0 ∧ l2 = 0) ∨ (l1 = 8 ∧ l2 = 0) ∨ (l1 = 1 ∧ l2 = 2) := by
    unfold isStdL at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    tauto
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, by decide, rfl, rfl⟩
  · exact ⟨1, by decide, rfl, rfl⟩
  · exact ⟨2, by decide, rfl, rfl⟩

theorem qwB_lt (l1 l2 g u x : Nat) : qwB l1 l2 g u x < 2 := by
  unfold qwB; exact Nat.mod_lt _ (by decide)

section
variable (f : FB C U)

theorem qB_word (p : ParentCore C U) (u x : Nat) (hu : u < 16) (hx : x < 16) :
    qbit (enc4 f.yU u + enc4 f.w x).val = ((qwB f.l1 f.l2 (gOf (gramW f.w)) u x : Nat) : F) := by
  have h := qbit_add p (enc4 f.yU u) (enc4 f.w x)
  rw [Submodule.coe_add, h, qUB_val f.toUB u hu, qWW p f.w x hx]
  have m := f.mixed u hu x hx
  unfold dC at m
  rw [m]
  unfold qwB qUBF
  rw [ZMod.natCast_mod]
  push_cast
  ring

theorem cntB_eq (p : ParentCore C U) : cntB f.l1 f.l2 (gOf (gramW f.w)) = 144 := by
  let g := gOf (gramW f.w)
  let fr : Frame C U := ⟨f.toUB.toUF, f.w, f.indepW⟩
  have bij : Function.Bijective (fun x : Fin 16 × Fin 16 => word fr x.1.val x.2.val) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨word_inj fr, by rw [cardC p]; simp⟩
  let e := Equiv.ofBijective _ bij
  have d144 : (Finset.univ.filter (fun x : Fin 16 × Fin 16 =>
      qwB f.l1 f.l2 g x.1.val x.2.val = 0)).card = 144 := by
    rw [← p.delta144]
    unfold Intrinsic.delta
    apply Finset.card_equiv e
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← qzero p]
    show _ ↔ qbit (enc4 f.yU x.1.val + enc4 f.w x.2.val).val = 0
    rw [qB_word f p _ _ x.1.isLt x.2.isLt]
    have := qwB_lt f.l1 f.l2 g x.1.val x.2.val
    constructor
    · intro h; rw [h]; rfl
    · intro h
      by_contra ne
      have h1 : qwB f.l1 f.l2 g x.1.val x.2.val = 1 := by omega
      rw [h1] at h; exact absurd h (by decide)
  rw [Finset.card_filter, Fintype.sum_prod_type] at d144
  unfold cntB
  rw [sum_range_list, ← Fin.sum_univ_eq_sum_range (fun u => count16 (fun x => qwB f.l1 f.l2 g u x == 0))]
  rw [← d144]
  apply Finset.sum_congr rfl
  intro u _
  rw [count16_eq, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  simp only [beq_iff_eq]

end


theorem typeB_std (p : ParentCore C U) (proj : Projective C) (hB : TypeB U) :
    Nonempty (Std C U (caseB0 1 58)) ∨ Nonempty (Std C U (caseB0 4 58)) ∨
    Nonempty (Std C U (caseB 1 73)) ∨ Nonempty (Std C U (caseB 4 73)) ∨
    Nonempty (Std C U (caseB 8 58)) := by
  obtain ⟨f⟩ := fb_exists p hB
  let fr : Frame C U := ⟨f.toUB.toUF, f.w, f.indepW⟩
  obtain ⟨ε, e0, e16, hε⟩ := outer_eps_fr p proj fr
  obtain ⟨i, hi, hl1, hl2⟩ := isStdL_cases f.l1 f.l2 f.stdL
  let g := gOf (gramW f.w)
  have c144 : cntB f.l1 f.l2 g = 144 := cntB_eq f p
  have ck := flB2_all i g hi (gOf_lt _)
  unfold chkB2 at ck
  rw [← hl1, ← hl2, c144] at ck
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
    List.all_eq_true, List.mem_range] at ck
  obtain ⟨hi2, hall⟩ := ck
  have ce := hall ε e16
  unfold chkB2e at ce
  have hε0 : (ε == 0) = false := by simpa using (show ε ≠ 0 by omega)
  rw [hε0, Bool.false_or] at ce
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ce
  obtain ⟨⟨⟨hokE, hxe⟩, hinj⟩, hq⟩ := ce
  unfold injG at hinj
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq] at hinj
  let v := tabB2.find ((i * 1024 + g) * 16 + ε)
  let G2 := gG (v % 65536)
  let cc := gC v
  let e := v / 16777216
  have hG2 : ∀ k, G2 k < 16 := fun k => Nat.mod_lt _ (by decide)
  have hcc : ∀ k, cc k < 16 := fun k => by
    have := Nat.mod_lt (v / 65536 / 4 ^ k.val) (show 0 < 4 by decide)
    show v / 65536 / 4 ^ k.val % 4 < 16
    omega
  let yQ : Fin 4 → C := fun k => enc4 f.w (G2 k) + enc4 f.yU (cc k)
  have encQ : ∀ z, enc4 yQ z = enc4 f.w (xs G2 z) + enc4 f.yU (xs cc z) := by
    intro z
    rw [show yQ = fun k => (fun k => enc4 f.w (G2 k)) k + (fun k => enc4 f.yU (cc k)) k from rfl,
      enc4_fam_add, enc4_comp, enc4_comp]
  have wordQ : ∀ u z, enc4 f.yU u + enc4 yQ z = enc4 f.yU (u ^^^ xs cc z) + enc4 f.w (xs G2 z) := by
    intro u z
    rw [encQ, enc4_xor]; abel
  have mk : ∀ K : Case, (∀ u < 16, ∀ z < 16, K.q u z = qTgt i u z) → K.e = e → K.m = mB →
      0 < K.e → K.e < 16 → (∀ u z, K.q u z < 2) → Nonempty (Std C U K) := by
    intro K hKq hKe hKm hpos hlt hq2
    refine ⟨{
      yU := f.yU
      inU := f.inU
      indepU := f.indepU
      yQ := yQ
      indep := ?_
      wq := ?_
      ePos := hpos
      eLt := hlt
      outerE := ?_
      mU := ?_ }⟩
    · intro u hu z hz h
      rw [wordQ] at h
      have hx := Nat.xor_lt_two_pow (n := 4) hu (xs_lt cc hcc z)
      obtain ⟨a, b⟩ := f.indepW _ hx _ (xs_lt G2 hG2 z) h
      have z0 : z = 0 := by
        rcases hinj z hz with h' | h'
        · exact h'
        · exact absurd b h'
      subst z0
      rw [xs_zero, Nat.xor_zero] at a
      exact ⟨a, rfl⟩
    · intro u hu z hz
      rw [wordQ]
      apply wt_mod4 _ _ (hq2 u z) (p.even _)
      rw [qB_word f p _ _ (Nat.xor_lt_two_pow (n := 4) hu (xs_lt cc hcc z)) (xs_lt G2 hG2 z)]
      rw [hl1, hl2, hq u hu z hz, hKq u hu z hz]
    · intro j hj
      rw [hKe, encQ, Submodule.coe_add, Pi.add_apply, hxe, hε j hj,
        zero_off_supp hj _ (enc4_mem f.yU f.inU _), add_zero]
    · intro l h0 h16
      rw [hKm]
      exact f.mU l h0 h16
  have qB0lt : ∀ u z, qB0 u z < 2 := fun u z => Nat.mod_lt _ (by decide)
  have qBlt : ∀ u z, qB u z < 2 := fun u z => Nat.mod_lt _ (by decide)
  unfold okE at hokE
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hokE
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · -- s = 0
    have hq0 : ∀ u z, qB0 u z = qTgt 0 u z := fun u z => by simp [qTgt]
    rcases hokE with (h1 | h4) | ⟨h, _⟩
    · left
      exact mk (caseB0 1 58) (fun u _ z _ => hq0 u z) h1.symm rfl (by decide) (by decide) qB0lt
    · right; left
      exact mk (caseB0 4 58) (fun u _ z _ => hq0 u z) h4.symm rfl (by decide) (by decide) qB0lt
    · exact absurd h (by decide)
  · -- s = 1
    have hq1 : ∀ u z, qB u z = qTgt 1 u z := fun u z => by simp [qTgt]
    rcases hokE with (h1 | h4) | ⟨_, h8⟩
    · right; right; left
      exact mk (caseB 1 73) (fun u _ z _ => hq1 u z) h1.symm rfl (by decide) (by decide) qBlt
    · right; right; right; left
      exact mk (caseB 4 73) (fun u _ z _ => hq1 u z) h4.symm rfl (by decide) (by decide) qBlt
    · right; right; right; right
      exact mk (caseB 8 58) (fun u _ z _ => hq1 u z) h8.symm rfl (by decide) (by decide) qBlt

end
end Binary73.TypeBC.Bridge
