import Binary73.TypeBC.BridgeB1
import Binary73.TypeBC.BridgeC2
import Binary73.TypeBC.BridgeFinB










namespace Binary73.TypeBC.Bridge
open BinaryBasics Binary58 CodeArithmetic Binary73.TypeBC.Model
open Binary73.Trunk51 (qbit)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

variable {C : BinaryCode 73} {U : Submodule F C}



def qUBF (u : Nat) : F := ((qUBn u : Nat) : F)

theorem qUB_val (c : UB C U) (u : Nat) (hu : u < 16) : qbit (enc4 c.yU u).val = qUBF u := by
  by_cases h0 : u = 0
  · subst h0; rw [enc4_zero]; simp [qUBF, qUBn, qbit, wt]
  · unfold qbit
    rw [c.w36 u (by omega) hu]
    unfold qUBF qUBn tB
    have h0' : (u == 0) = false := by simpa using h0
    cases hb : isStdB u
    · by_cases h4 : u = 4
      · subst h4; decide
      · simp [h4, h0']; decide
    · simp [h0']; decide


def gTB (i i' : Fin 4) : F := if (i = 2 ∧ i' = 3) ∨ (i = 3 ∧ i' = 2) then 1 else 0

theorem gUB (p : ParentCore C U) (c : UB C U) (i i' : Fin 4) : dC (c.yU i) (c.yU i') = gTB i i' := by
  by_cases h : i = i'
  · subst h; rw [dC_self p]; fin_cases i <;> simp [gTB]
  · rw [dC_of_q p, ← enc4_pow c.yU i, ← enc4_pow c.yU i', ← enc4_xor]
    rw [qUB_val c _ (Nat.xor_lt_two_pow (n := 4) (Nat.pow_lt_pow_right (by decide) i.isLt)
        (Nat.pow_lt_pow_right (by decide) i'.isLt)),
      qUB_val c _ (Nat.pow_lt_pow_right (by decide) i.isLt),
      qUB_val c _ (Nat.pow_lt_pow_right (by decide) i'.isLt)]
    fin_cases i <;> fin_cases i' <;> simp_all [qUBF, qUBn, gTB, isStdB] <;> decide


def shB (d : Fin 4 → F) : Fin 4 → F := fun i => if i = 2 then d 3 else if i = 3 then d 2 else 0

theorem shB_ok : ∀ (d : Fin 4 → F) (i : Fin 4), (i = 2 ∨ i = 3) →
    d i + ((if (pack4 (shB d)).testBit 0 then gTB i 0 else 0) +
      (if (pack4 (shB d)).testBit 1 then gTB i 1 else 0) +
      (if (pack4 (shB d)).testBit 2 then gTB i 2 else 0) +
      (if (pack4 (shB d)).testBit 3 then gTB i 3 else 0)) = 0 := by
  decide +kernel


theorem mixed_fin : ∀ (a b : Fin 4 → F) (u0 u1 : Bool) (x : Fin 16),
    ((if x.val.testBit 0 then (if u0 then a 0 else 0) + (if u1 then b 0 else 0) else 0) +
     (if x.val.testBit 1 then (if u0 then a 1 else 0) + (if u1 then b 1 else 0) else 0) +
     (if x.val.testBit 2 then (if u0 then a 2 else 0) + (if u1 then b 2 else 0) else 0) +
     (if x.val.testBit 3 then (if u0 then a 3 else 0) + (if u1 then b 3 else 0) else 0)) =
    (((if u0 then 1 else 0) * dotp (pack4 a) x.val + (if u1 then 1 else 0) * dotp (pack4 b) x.val :
      Nat) : F) := by
  decide +kernel

theorem pack4_cast (m : Fin 4 → Nat) : pack4 (fun k => ((m k : Nat) : F)) = packL (fun k => m k % 2) := by
  unfold pack4 packL
  rw [Fin.sum_univ_four]
  simp [ZMod.val_natCast]
  ring




structure FB (C : BinaryCode 73) (U : Submodule F C) extends UB C U where
  w : Fin 4 → C
  indepW : ∀ u < 16, ∀ z < 16, enc4 yU u + enc4 w z = 0 → u = 0 ∧ z = 0
  l1 : Nat
  l2 : Nat
  stdL : isStdL l1 l2 = true
  mixed : ∀ u < 16, ∀ x < 16,
    dC (enc4 yU u) (enc4 w x) = ((gb u 0 * dotp l1 x + gb u 1 * dotp l2 x : Nat) : F)

theorem gb_ite (u k : Nat) : gb u k = if u.testBit k then 1 else 0 := rfl


theorem mixed_of (c : UB C U) (w : Fin 4 → C) (o2 : ∀ k, dC (c.yU 2) (w k) = 0)
    (o3 : ∀ k, dC (c.yU 3) (w k) = 0) (u x : Nat) (hx : x < 16) :
    dC (enc4 c.yU u) (enc4 w x) =
      ((gb u 0 * dotp (pack4 (fun k => dC (c.yU 0) (w k))) x +
        gb u 1 * dotp (pack4 (fun k => dC (c.yU 1) (w k))) x : Nat) : F) := by
  have h1 : ∀ k, dC (enc4 c.yU u) (w k) =
      (if u.testBit 0 then dC (c.yU 0) (w k) else 0) + (if u.testBit 1 then dC (c.yU 1) (w k) else 0) := by
    intro k
    rw [dC_enc4_left, o2, o3]
    simp
  rw [dC_enc4_right]
  simp only [h1]
  have := mixed_fin (fun k => dC (c.yU 0) (w k)) (fun k => dC (c.yU 1) (w k)) (u.testBit 0)
    (u.testBit 1) ⟨x, hx⟩
  simp only at this
  rw [this, gb_ite, gb_ite]

theorem fb_exists (p : ParentCore C U) (hB : TypeB U) : Nonempty (FB C U) := by
  obtain ⟨c⟩ := ub_exists p hB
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

  let σ : Fin 4 → Nat := fun k => pack4 (shB (fun i => dC (c.yU i) (w0 k)))
  let w1 : Fin 4 → C := fun k => w0 k + enc4 c.yU (σ k)
  have hσ : ∀ k, σ k < 16 := fun k => pack4_lt _
  have encw : ∀ z, enc4 w1 z = enc4 w0 z + enc4 c.yU (xs σ z) := by
    intro z
    rw [show w1 = fun k => w0 k + (fun k => enc4 c.yU (σ k)) k from rfl, enc4_fam_add, enc4_comp]
  have orthW : ∀ i, (i = 2 ∨ i = 3) → ∀ k, dC (c.yU i) (w1 k) = 0 := by
    intro i hi k
    show dC (c.yU i) (w0 k + enc4 c.yU (σ k)) = 0
    rw [dC_add_right, dC_enc4_right]
    simp only [gUB p c]
    exact shB_ok (fun i => dC (c.yU i) (w0 k)) i hi
  have ind1 : ∀ u < 16, ∀ z < 16, enc4 c.yU u + enc4 w1 z = 0 → u = 0 ∧ z = 0 := by
    intro u hu z hz h
    rw [encw] at h
    have h' : enc4 c.yU (u ^^^ xs σ z) + enc4 w0 z = 0 := by
      rw [enc4_xor]; rw [← h]; abel
    have hx : u ^^^ xs σ z < 16 := Nat.xor_lt_two_pow (n := 4) hu (xs_lt σ hσ z)
    obtain ⟨a, b⟩ := ind0 _ hx z hz h'
    subst b
    rw [xs_zero, Nat.xor_zero] at a
    exact ⟨a, rfl⟩
  let l1 := pack4 (fun k => dC (c.yU 0) (w1 k))
  let l2 := pack4 (fun k => dC (c.yU 1) (w1 k))
  have mix1 : ∀ u < 16, ∀ x < 16, dC (enc4 c.yU u) (enc4 w1 x) =
      ((gb u 0 * dotp l1 x + gb u 1 * dotp l2 x : Nat) : F) :=
    fun u _ x hx => mixed_of c w1 (orthW 2 (Or.inl rfl)) (orthW 3 (Or.inr rfl)) u x hx

  have ck := flB1 l1 (pack4_lt _) l2 (pack4_lt _)
  let v := tabB1.find (l1 * 16 + l2)
  let A := sA v
  let G1 := gG (v / 16 % 65536)
  unfold chkB1 at ck
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at ck
  obtain ⟨⟨⟨⟨hstd, hinjG⟩, hinjA⟩, hprof⟩, hmix⟩ := ck
  unfold injG at hinjG hinjA
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq] at hinjG hinjA
  have hinjA' : ∀ u < 16, u = 0 ∨ ¬ xs A u = 0 := hinjA
  have hprof' : ∀ u < 16, isStdB (xs A u) = isStdB u ∧ (xs A u == 4) = (u == 4) := hprof
  clear hinjA hprof
  have hA : ∀ k, A k < 16 := by
    intro k; fin_cases k <;> simp [A, sA] <;> omega
  have hG1 : ∀ k, G1 k < 16 := fun k => Nat.mod_lt _ (by decide)
  let yU' : Fin 4 → C := fun k => enc4 c.yU (A k)
  let w' : Fin 4 → C := fun k => enc4 w1 (G1 k)
  have compU : ∀ u, enc4 yU' u = enc4 c.yU (xs A u) := fun u => enc4_comp c.yU A u
  have compW : ∀ x, enc4 w' x = enc4 w1 (xs G1 x) := fun x => enc4_comp w1 G1 x
  have xA : ∀ u, xs A u < 16 := xs_lt A hA
  have xG : ∀ x, xs G1 x < 16 := xs_lt G1 hG1

  have tBA : ∀ u < 16, tB (xs A u) = tB u := by
    intro u hu
    obtain ⟨h1, h2⟩ := hprof' u hu
    unfold tB
    rw [h1]
    by_cases h4 : u = 4
    · have hx : xs A u = 4 := beq_iff_eq.mp (by rw [h2]; simp [h4])
      rw [hx, h4]
    · have hx : xs A u ≠ 4 := by
        intro e; apply h4; exact beq_iff_eq.mp (by rw [← h2]; simp [e])
      simp only [hx, h4, if_false]
  have indU' : ∀ u < 16, enc4 yU' u = 0 → u = 0 := by
    intro u hu h
    rw [compU] at h
    have := c.indepU _ (xA u) h
    rcases hinjA' u hu with h' | h'
    · exact h'
    · exact absurd this h'
  have w36' : ∀ u, 0 < u → u < 16 → wt (enc4 yU' u).val = 34 + 2 * tB u := by
    intro u h0 h16
    rw [compU]
    have hx0 : 0 < xs A u := by rcases hinjA' u h16 with h' | h' <;> omega
    rw [c.w36 _ hx0 (xA u), tBA u h16]
  let g' : UF C U := ⟨yU', fun k => enc4_mem c.yU c.inU (A k), indU'⟩
  have mU' : ∀ l, 0 < l → l < 16 → ncnt yU' l = mB l := by
    intro l h0 h16
    have wl := walsh65 p g' tB (fun u h0 h16 => w36' u h0 h16) l h0 h16
    have m := mB_walsh l h0 h16
    show ncnt g'.yU l = mB l
    omega
  let c' : UB C U := ⟨g', w36', mU'⟩

  have mix' : ∀ u < 16, ∀ x < 16, dC (enc4 yU' u) (enc4 w' x) =
      ((gb u 0 * dotp (newL (v % 4) l1 l2 G1) x + gb u 1 * dotp (newL (v / 4 % 4) l1 l2 G1) x :
        Nat) : F) := by
    intro u hu x hx
    rw [compU, compW, mix1 _ (xA u) _ (xG x), ZMod.natCast_eq_natCast_iff']
    exact hmix u hu x hx
  refine ⟨⟨c', w', ?_, newL (v % 4) l1 l2 G1, newL (v / 4 % 4) l1 l2 G1, hstd, mix'⟩⟩
  intro u hu z hz h
  rw [compU, compW] at h
  obtain ⟨a, b⟩ := ind1 _ (xA u) _ (xG z) h
  refine ⟨?_, ?_⟩
  · rcases hinjA' u hu with h' | h'
    · exact h'
    · exact absurd a h'
  · rcases hinjG z hz with h' | h'
    · exact h'
    · exact absurd b h'

end
end Binary73.TypeBC.Bridge
