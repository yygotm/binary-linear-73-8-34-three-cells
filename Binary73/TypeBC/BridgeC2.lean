import Binary73.TypeBC.BridgeC1
import Binary73.TypeBC.BridgeOuter
import Binary73.TypeBC.BridgeFin2
import Binary73.TypeBC.BridgeFin3C
import Binary73.TypeBC.BridgeFinQ










namespace Binary73.TypeBC.Bridge
open BinaryBasics Binary58 CodeArithmetic Binary73.TypeBC.Model
open Binary73.Trunk51 (qbit)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

variable {C : BinaryCode 73} {U : Submodule F C}



theorem enc4_pow (y : Fin 4 → C) (i : Fin 4) : enc4 y (2 ^ i.val) = y i := by
  unfold enc4
  rw [Finset.sum_eq_single i]
  · rw [if_pos (Nat.testBit_two_pow_self)]
  · intro k _ hk
    rw [Nat.testBit_two_pow_of_ne (fun h => hk (Fin.ext h.symm))]
    simp
  · simp

theorem dC_self (p : ParentCore C U) (x : C) : dC x x = 0 := by
  unfold dC dot
  rw [← overlap_mod, overlap_self]
  obtain ⟨k, hk⟩ := p.even x
  change ((hammingNorm x.val : Nat) : F) = 0
  rw [show hammingNorm x.val = 2 * k from hk, Nat.cast_mul]
  rw [show ((2 : Nat) : F) = 0 from rfl, zero_mul]

theorem dC_of_q (p : ParentCore C U) (a b : C) :
    dC a b = qbit (a + b).val + qbit a.val + qbit b.val := by
  have h := qbit_add p a b
  rw [Submodule.coe_add, h]
  unfold dC
  generalize qbit a.val = s
  generalize qbit b.val = t
  generalize dot a.val b.val = d
  revert s t d; decide

theorem xs_zero (s : Fin 4 → Nat) : xs s 0 = 0 := by simp [xs]


def qUF (u : Nat) : F := if u = 0 ∨ isStdC u = true then 0 else 1

theorem qU_val (c : UC C U) (u : Nat) (hu : u < 16) : qbit (enc4 c.yU u).val = qUF u := by
  by_cases h0 : u = 0
  · subst h0; rw [enc4_zero]; simp [qUF, qbit, wt]
  · unfold qbit
    rw [c.w36 u (by omega) hu]
    unfold qUF
    cases hb : isStdC u <;> simp [h0] <;> decide


def gT (i i' : Fin 4) : F := if i = i' then 0 else 1

theorem gU (p : ParentCore C U) (c : UC C U) (i i' : Fin 4) : dC (c.yU i) (c.yU i') = gT i i' := by
  by_cases h : i = i'
  · subst h; rw [dC_self p]; simp [gT]
  · rw [dC_of_q p, ← enc4_pow c.yU i, ← enc4_pow c.yU i', ← enc4_xor]
    rw [qU_val c _ (Nat.xor_lt_two_pow (n := 4) (Nat.pow_lt_pow_right (by decide) i.isLt)
        (Nat.pow_lt_pow_right (by decide) i'.isLt)),
      qU_val c _ (Nat.pow_lt_pow_right (by decide) i.isLt),
      qU_val c _ (Nat.pow_lt_pow_right (by decide) i'.isLt)]
    fin_cases i <;> fin_cases i' <;> simp_all [qUF, gT, isStdC] <;> decide


def sh (d : Fin 4 → F) : Fin 4 → F := fun i => d 0 + d 1 + d 2 + d 3 + d i

theorem sh_ok : ∀ (d : Fin 4 → F) (i : Fin 4),
    d i + ((if (pack4 (sh d)).testBit 0 then gT i 0 else 0) +
      (if (pack4 (sh d)).testBit 1 then gT i 1 else 0) +
      (if (pack4 (sh d)).testBit 2 then gT i 2 else 0) +
      (if (pack4 (sh d)).testBit 3 then gT i 3 else 0)) = 0 := by
  decide +kernel




structure FC (C : BinaryCode 73) (U : Submodule F C) extends UC C U where
  w : Fin 4 → C
  indepW : ∀ u < 16, ∀ z < 16, enc4 yU u + enc4 w z = 0 → u = 0 ∧ z = 0
  orth : ∀ i k, dC (yU i) (w k) = 0

theorem fc_exists (p : ParentCore C U) (hC : TypeC U) : Nonempty (FC C U) := by
  obtain ⟨c⟩ := uc_exists p hC
  obtain ⟨Q0, hc⟩ := Submodule.exists_isCompl U
  have hQ4 : Module.finrank F Q0 = 4 := by
    have h := Submodule.finrank_add_eq_of_isCompl hc
    rw [dimU p, show Module.finrank F C = 8 from p.rank8] at h
    omega
  obtain ⟨w0, hw0Q, hw0ind⟩ := basis4 hQ4
  have ind0 : ∀ u < 16, ∀ z < 16, enc4 c.yU u + enc4 w0 z = 0 → u = 0 ∧ z = 0 := by
    intro u hu z hz h
    have e : enc4 w0 z = enc4 c.yU u := by
      calc enc4 w0 z = enc4 c.yU u + (enc4 c.yU u + enc4 w0 z) := by
            rw [← add_assoc, add_self, zero_add]
        _ = enc4 c.yU u := by rw [h, add_zero]
    have mU : enc4 w0 z ∈ U := e ▸ enc4_mem c.yU c.inU u
    have mQ : enc4 w0 z ∈ Q0 := enc4_mem w0 hw0Q z
    have z0 : enc4 w0 z = 0 := (Submodule.disjoint_def.mp hc.disjoint) _ mU mQ
    have hz0 : z = 0 := hw0ind z hz z0
    subst hz0
    rw [enc4_zero, add_zero] at h
    exact ⟨c.indepU u hu h, rfl⟩

  let σ : Fin 4 → Nat := fun k => pack4 (sh (fun i => dC (c.yU i) (w0 k)))
  let w : Fin 4 → C := fun k => w0 k + enc4 c.yU (σ k)
  have hσ : ∀ k, σ k < 16 := fun k => pack4_lt _
  have encw : ∀ z, enc4 w z = enc4 w0 z + enc4 c.yU (xs σ z) := by
    intro z
    rw [show w = fun k => w0 k + (fun k => enc4 c.yU (σ k)) k from rfl, enc4_fam_add, enc4_comp]
  have orth : ∀ i k, dC (c.yU i) (w k) = 0 := by
    intro i k
    show dC (c.yU i) (w0 k + enc4 c.yU (σ k)) = 0
    rw [dC_add_right, dC_enc4_right]
    simp only [gU p c]
    exact sh_ok (fun i => dC (c.yU i) (w0 k)) i
  refine ⟨⟨c, w, ?_, orth⟩⟩
  intro u hu z hz h
  rw [encw] at h
  have h' : enc4 c.yU (u ^^^ xs σ z) + enc4 w0 z = 0 := by
    rw [enc4_xor]
    rw [← h]; abel
  have hx : u ^^^ xs σ z < 16 := Nat.xor_lt_two_pow (n := 4) hu (xs_lt σ hσ z)
  obtain ⟨a, b⟩ := ind0 _ hx z hz h'
  subst b
  rw [xs_zero, Nat.xor_zero] at a
  exact ⟨a, rfl⟩




def gramW (w : Fin 4 → C) : Fin 10 → F :=
  ![qbit (w 0).val, qbit (w 1).val, qbit (w 2).val, qbit (w 3).val,
    dC (w 0) (w 1), dC (w 0) (w 2), dC (w 0) (w 3),
    dC (w 1) (w 2), dC (w 1) (w 3), dC (w 2) (w 3)]

theorem qWW (p : ParentCore C U) (w : Fin 4 → C) (x : Nat) (hx : x < 16) :
    qbit (enc4 w x).val = ((formQ (gOf (gramW w)) x : Nat) : F) := by
  rw [← FE_eq (gramW w) ⟨x, hx⟩, qbit_enc4 p]
  rfl

section
variable (f : FC C U)

def frW : Frame C U := ⟨f.toUC.toUF, f.w, f.indepW⟩

def gram : Fin 10 → F := gramW f.w

theorem qW (p : ParentCore C U) (x : Nat) (hx : x < 16) :
    qbit (enc4 f.w x).val = ((formQ (gOf (gram f)) x : Nat) : F) := qWW p f.w x hx

theorem orth_enc (u z : Nat) : dC (enc4 f.yU u) (enc4 f.w z) = 0 := by
  have h1 : ∀ k, dC (enc4 f.yU u) (f.w k) = 0 := by
    intro k
    rw [dC_enc4_left]
    simp [f.orth]
  rw [dC_enc4_right]
  simp [h1]

theorem q_word (p : ParentCore C U) (u z : Nat) (hu : u < 16) (hz : z < 16) :
    qbit (enc4 f.yU u + enc4 f.w z).val = qUF u + ((formQ (gOf (gram f)) z : Nat) : F) := by
  have h := qbit_add p (enc4 f.yU u) (enc4 f.w z)
  rw [Submodule.coe_add, h, qU_val f.toUC u hu, qW f p z hz]
  have := orth_enc f u z
  unfold dC at this
  rw [this, add_zero]

theorem qUF_count : ∀ c : F,
    (Finset.univ.filter (fun u : Fin 16 => qUF u.val + c = 0)).card = if c = 0 then 6 else 10 := by
  decide

theorem formQ_lt (g x : Nat) : formQ g x < 2 := by unfold formQ; exact Nat.mod_lt _ (by decide)

theorem sum_range_list (g : Nat → Nat) : ∀ n, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i
  | 0 => rfl
  | n+1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_list g n,
      Finset.sum_range_succ]
    simp

theorem cnt144 (p : ParentCore C U) : cnt144C (gOf (gram f)) = 144 := by
  let fr := frW f
  have bij : Function.Bijective (fun x : Fin 16 × Fin 16 => word fr x.1.val x.2.val) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨word_inj fr, by rw [cardC p]; simp⟩
  let e := Equiv.ofBijective _ bij
  have d144 : (Finset.univ.filter (fun x : Fin 16 × Fin 16 =>
      qUF x.1.val + ((formQ (gOf (gram f)) x.2.val : Nat) : F) = 0)).card = 144 := by
    rw [← p.delta144]
    unfold Intrinsic.delta
    apply Finset.card_equiv e
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← qzero p]
    show _ ↔ qbit (enc4 f.yU x.1.val + enc4 f.w x.2.val).val = 0
    rw [q_word f p _ _ x.1.isLt x.2.isLt]
  have split : (Finset.univ.filter (fun x : Fin 16 × Fin 16 =>
      qUF x.1.val + ((formQ (gOf (gram f)) x.2.val : Nat) : F) = 0)).card =
      ∑ z : Fin 16, (if formQ (gOf (gram f)) z.val = 0 then 6 else 10) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.card_filter]
    show (Finset.univ.filter (fun u : Fin 16 =>
      qUF u.val + ((formQ (gOf (gram f)) z.val : Nat) : F) = 0)).card = _
    rw [qUF_count]
    have := formQ_lt (gOf (gram f)) z.val
    by_cases h : formQ (gOf (gram f)) z.val = 0
    · simp [h]
    · have h1 : formQ (gOf (gram f)) z.val = 1 := by omega
      simp [h1]
  unfold cnt144C
  rw [sum_range_list, ← Fin.sum_univ_eq_sum_range]
  simp only [beq_iff_eq]
  rw [← split, d144]

end



theorem outer_eps_fr (p : ParentCore C U) (proj : Projective C) (fr : Frame C U) :
    ∃ ε, 0 < ε ∧ ε < 16 ∧ ∀ j, j ∉ Intrinsic.support U → (enc4 fr.yQ ε).val j = 1 := by
  let O := Replay.maskOf (fun q => decide (∃ j, lab4 fr.yU j = 0 ∧ lab4 fr.yQ j = q)) (List.range 16)
  have hO : ∀ q < 16, O.testBit q = decide (∃ j, lab4 fr.yU j = 0 ∧ lab4 fr.yQ j = q) :=
    fun q hq => mask_bit _ q hq
  have inj := lab_inj fr p proj
  have hp : ∀ j, lab4 fr.yQ j < 16 := fun j => pack4_lt _
  have c8 : count16 (fun q => O.testBit q) = 8 := by
    rw [count16_congr _ _ hO]
    have h := fiber_count _ _ inj hp 0 (fun _ => true)
    simp only [and_true, Bool.and_true] at h
    rw [← h]
    exact ncnt_zero p fr.toUF
  have c4 : ∀ z, 0 < z → z < 16 → 4 ≤ count16 (fun q => O.testBit q && dotp q z == 1) := by
    intro z h0 hz
    have nU : enc4 fr.yQ z ∉ U := by
      intro hm
      obtain ⟨u, hu, he⟩ := spanU fr.toUF p _ hm
      have h0' : enc4 fr.yU u + enc4 fr.yQ z = 0 := by
        rw [← he, add_self]
      have := (fr.indep u hu z hz h0').2
      omega
    have b4 := outer_ge4 p _ nU
    unfold bo at b4
    rw [count16_congr _ (fun q => decide (∃ j, lab4 fr.yU j = 0 ∧ lab4 fr.yQ j = q) &&
      (dotp q z == 1)) (fun q hq => by rw [hO q hq])]
    rw [← fiber_count _ _ inj hp 0 (fun q => dotp q z == 1)]
    convert b4 using 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, beq_iff_eq]
    rw [not_supp_iff fr.toUF p j, enc4_val _ _ hz, natF_ne_zero, Nat.mod_eq_of_lt (dotp_lt _ _)]
  have chk := fl2_all O (mask_lt _)
  have hyp : (count16 (fun p => O.testBit p) == 8 &&
      lams.all (fun i => Nat.ble 4 (count16 (fun p => O.testBit p && dotp p (i+1) == 1)))) = true := by
    rw [c8]
    simp only [beq_self_eq_true, Bool.true_and, lams, List.all_eq_true, List.mem_range]
    intro i hi
    exact Nat.ble_eq_true_of_le (c4 (i+1) (by omega) (by omega))
  rw [chk2, hyp] at chk
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at chk
  obtain ⟨⟨e0, e16⟩, hall⟩ := chk
  refine ⟨fe O, e0, e16, ?_⟩
  intro j hj
  have l0 := (not_supp_iff fr.toUF p j).mp hj
  have bit : O.testBit (lab4 fr.yQ j) = true := by
    rw [hO _ (hp j)]; exact decide_eq_true ⟨j, l0, rfl⟩
  rw [hall _ (hp j)] at bit
  simp only [beq_iff_eq] at bit
  simp only [enc4_val _ _ e16, bit, Nat.cast_one]

theorem outer_eps (p : ParentCore C U) (proj : Projective C) (f : FC C U) :
    ∃ ε, 0 < ε ∧ ε < 16 ∧ ∀ j, j ∉ Intrinsic.support U → (enc4 f.w ε).val j = 1 :=
  outer_eps_fr p proj (frW f)



theorem qC_cast : ∀ u < 16, ∀ z < 16, ((qC u z : Nat) : F) = qUF u + ((qQs z : Nat) : F) := by
  decide

theorem wt_mod4 (w : Word 73) (n : Nat) (hn : n < 2) (he : 2 ∣ wt w) (hq : qbit w = (n : F)) :
    wt w % 4 = 2 * n := by
  unfold qbit at hq
  rw [ZMod.natCast_eq_natCast_iff'] at hq
  obtain ⟨k, hk⟩ := he
  rw [hk] at hq ⊢
  simp only [Nat.mul_div_cancel_left k (by decide : 0 < 2)] at hq
  have : n % 2 = n := Nat.mod_eq_of_lt hn
  omega

theorem typeC_std (p : ParentCore C U) (proj : Projective C) (hC : TypeC U) :
    Nonempty (Std C U (caseC 1 73)) ∨ Nonempty (Std C U (caseC 4 73)) := by
  obtain ⟨f⟩ := fc_exists p hC
  obtain ⟨ε, e0, e16, hε⟩ := outer_eps p proj f
  have chk := fl3C_all (gOf (gram f)) ε (gOf_lt _) e16
  have c144 := cnt144 f p
  unfold chk3C at chk
  have hε0 : (ε == 0) = false := by simpa using (show ε ≠ 0 by omega)
  rw [hε0, c144] at chk
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.all_eq_true, List.mem_range] at chk
  obtain ⟨⟨⟨he, hxe⟩, hform⟩, hinj⟩ := chk
  unfold injG at hinj
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq] at hinj
  set v := lookC (gOf (gram f) * 16 + ε) with hv
  set G := gG v with hGdef
  set e := gE v with hedef
  have hG : ∀ k, G k < 16 := fun k => Nat.mod_lt _ (by decide)
  let yQ : Fin 4 → C := fun k => enc4 f.w (G k)
  have encQ : ∀ z, enc4 yQ z = enc4 f.w (xs G z) := fun z => enc4_comp f.w G z
  have std : Std C U (caseC e 73) := {
    yU := f.yU
    inU := f.inU
    indepU := f.indepU
    yQ := yQ
    indep := by
      intro u hu z hz h
      rw [encQ] at h
      obtain ⟨a, b⟩ := f.indepW u hu _ (xs_lt G hG z) h
      refine ⟨a, ?_⟩
      rcases hinj z hz with h' | h'
      · exact h'
      · exact absurd b h'
    wq := by
      intro u hu z hz
      rw [encQ]
      apply wt_mod4 _ _ (Nat.mod_lt _ (by decide)) (p.even _)
      rw [q_word f p u _ hu (xs_lt G hG z), hform z hz]
      exact (qC_cast u hu z hz).symm
    ePos := by rcases he with h | h <;> simp [caseC, e, h]
    eLt := by rcases he with h | h <;> simp [caseC, e, h]
    outerE := by
      intro j hj
      show (enc4 yQ e).val j = 1
      rw [encQ, hxe]
      exact hε j hj
    mU := fun l h0 h16 => f.mU l h0 h16 }
  rcases he with h | h
  · left
    have : e = 1 := h
    rw [this] at std
    exact ⟨std⟩
  · right
    have : e = 4 := h
    rw [this] at std
    exact ⟨std⟩

end
end Binary73.TypeBC.Bridge
