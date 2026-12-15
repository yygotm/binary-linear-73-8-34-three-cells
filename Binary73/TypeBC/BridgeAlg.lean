import Binary73.TypeBC.BridgeGen
import Binary73.TypeBC.BridgeFin









namespace Binary73.TypeBC.Bridge
open BinaryBasics Binary58 CodeArithmetic Binary73.TypeBC.Model
open Binary73.Trunk51 (qbit)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

variable {C : BinaryCode 73} {U : Submodule F C}



theorem enc4_four (y : Fin 4 → C) (x : Nat) : enc4 y x =
    (if x.testBit 0 then y 0 else 0) + (if x.testBit 1 then y 1 else 0) +
    (if x.testBit 2 then y 2 else 0) + (if x.testBit 3 then y 3 else 0) := by
  unfold enc4; rw [Fin.sum_univ_four]; rfl

theorem enc4_fam_add (w v : Fin 4 → C) (x : Nat) :
    enc4 (fun k => w k + v k) x = enc4 w x + enc4 v x := by
  unfold enc4
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem enc4_comp (y : Fin 4 → C) (s : Fin 4 → Nat) (x : Nat) :
    enc4 (fun k => enc4 y (s k)) x = enc4 y (xs s x) := by
  have t : ∀ (b : Bool) (k : Fin 4),
      (if b = true then enc4 y (s k) else 0) = enc4 y (if b = true then s k else 0) := by
    intro b k; cases b <;> simp [enc4_zero]
  rw [enc4_four (fun k => enc4 y (s k)) x]
  simp only [t]
  rw [xs, enc4_xor, enc4_xor, enc4_xor]

theorem xs_lt (s : Fin 4 → Nat) (h : ∀ k, s k < 16) (x : Nat) : xs s x < 16 := by
  unfold xs
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have a : ∀ b : Bool, ∀ k : Fin 4, (if b = true then s k else 0) < 16 := by
    intro b k; cases b <;> simp [h k]
  exact Nat.xor_lt_two_pow (n := 4) (Nat.xor_lt_two_pow (n := 4)
    (Nat.xor_lt_two_pow (n := 4) (a _ 0) (a _ 1)) (a _ 2)) (a _ 3)




def dC (x y : C) : F := dot x.val y.val

theorem dC_add_right (x y z : C) : dC x (y + z) = dC x y + dC x z := dot_add_right _ _ _
theorem dC_add_left (x y z : C) : dC (x + y) z = dC x z + dC y z := dot_add_left _ _ _
theorem dC_zero_right (x : C) : dC x 0 = 0 := by simp [dC, dot]
theorem dC_zero_left (x : C) : dC 0 x = 0 := by simp [dC, dot]
theorem dC_comm (x y : C) : dC x y = dC y x := by
  unfold dC dot; apply Finset.sum_congr rfl; intro i _; ring

theorem dC_ite_right (x y : C) (b : Bool) :
    dC x (if b = true then y else 0) = if b = true then dC x y else 0 := by
  cases b <;> simp [dC_zero_right]
theorem dC_ite_left (x y : C) (b : Bool) :
    dC (if b = true then x else 0) y = if b = true then dC x y else 0 := by
  cases b <;> simp [dC_zero_left]

theorem dC_enc4_right (x : C) (y : Fin 4 → C) (z : Nat) :
    dC x (enc4 y z) = (if z.testBit 0 then dC x (y 0) else 0) + (if z.testBit 1 then dC x (y 1) else 0) +
      (if z.testBit 2 then dC x (y 2) else 0) + (if z.testBit 3 then dC x (y 3) else 0) := by
  rw [enc4_four]; simp only [dC_add_right, dC_ite_right]

theorem dC_enc4_left (x : C) (y : Fin 4 → C) (z : Nat) :
    dC (enc4 y z) x = (if z.testBit 0 then dC (y 0) x else 0) + (if z.testBit 1 then dC (y 1) x else 0) +
      (if z.testBit 2 then dC (y 2) x else 0) + (if z.testBit 3 then dC (y 3) x else 0) := by
  rw [enc4_four]; simp only [dC_add_left, dC_ite_left]



theorem qbit_zero : qbit (0 : Word 73) = 0 := by simp [qbit, wt]

theorem qbit_ite (y : C) (b : Bool) :
    qbit (if b = true then y else 0 : C).val = if b = true then qbit y.val else 0 := by
  cases b <;> simp [qbit_zero]


theorem qbit_enc4 (p : ParentCore C U) (y : Fin 4 → C) (x : Nat) :
    qbit (enc4 y x).val =
      (if x.testBit 0 then qbit (y 0).val else 0) + (if x.testBit 1 then qbit (y 1).val else 0) +
      (if x.testBit 2 then qbit (y 2).val else 0) + (if x.testBit 3 then qbit (y 3).val else 0) +
      (if x.testBit 0 && x.testBit 1 then dC (y 0) (y 1) else 0) +
      (if x.testBit 0 && x.testBit 2 then dC (y 0) (y 2) else 0) +
      (if x.testBit 0 && x.testBit 3 then dC (y 0) (y 3) else 0) +
      (if x.testBit 1 && x.testBit 2 then dC (y 1) (y 2) else 0) +
      (if x.testBit 1 && x.testBit 3 then dC (y 1) (y 3) else 0) +
      (if x.testBit 2 && x.testBit 3 then dC (y 2) (y 3) else 0) := by
  rw [enc4_four]
  generalize hb0 : x.testBit 0 = b0
  generalize hb1 : x.testBit 1 = b1
  generalize hb2 : x.testBit 2 = b2
  generalize hb3 : x.testBit 3 = b3
  set v0 : C := if b0 = true then y 0 else 0 with hv0
  set v1 : C := if b1 = true then y 1 else 0 with hv1
  set v2 : C := if b2 = true then y 2 else 0 with hv2
  set v3 : C := if b3 = true then y 3 else 0 with hv3
  have e1 := qbit_add p (v0 + v1 + v2) v3
  have e2 := qbit_add p (v0 + v1) v2
  have e3 := qbit_add p v0 v1
  have d1 : dot (v0 + v1 + v2).val v3.val = dC v0 v3 + dC v1 v3 + dC v2 v3 := by
    change dC (v0 + v1 + v2) v3 = _; rw [dC_add_left, dC_add_left]
  have d2 : dot (v0 + v1).val v2.val = dC v0 v2 + dC v1 v2 := by
    change dC (v0 + v1) v2 = _; rw [dC_add_left]
  have d3 : dot v0.val v1.val = dC v0 v1 := rfl
  simp only [Submodule.coe_add] at e1 e2 e3 d1 d2
  rw [Submodule.coe_add, Submodule.coe_add, Submodule.coe_add, e1, e2, e3, d1, d2, d3]
  rw [hv0, hv1, hv2, hv3]
  simp only [qbit_ite, dC_ite_left, dC_ite_right]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp <;> ring




def ncnt (y : Fin 4 → C) (l : Nat) : Nat := (Finset.univ.filter fun j => lab4 y j = l).card

theorem wt_enc4 (y : Fin 4 → C) (u : Nat) (hu : u < 16) :
    wt (enc4 y u).val = ∑ l ∈ Finset.range 16, ncnt y l * dotp l u := by
  have h1 : wt (enc4 y u).val = (Finset.univ.filter (fun j => dotp (lab4 y j) u = 1)).card := by
    change hammingNorm _ = _
    unfold hammingNorm
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [enc4_val _ _ hu, natF_ne_zero, Nat.mod_eq_of_lt (dotp_lt _ _)]
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := lab4 y) (t := Finset.range 16)
    (fun j _ => Finset.mem_range.mpr (pack4_lt _))]
  apply Finset.sum_congr rfl
  intro l _
  unfold ncnt
  by_cases h : dotp l u = 1
  · rw [h, mul_one]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨h, rfl⟩
  · have h0 : dotp l u = 0 := by have := dotp_lt l u; omega
    rw [h0, mul_zero, Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    rintro h1 rfl; exact h h1

theorem walsh_id (n : Nat → Nat) (l : Nat) (hl : 0 < l) (hl' : l < 16) :
    ∑ u ∈ Finset.range 16, dotp l u * (∑ l' ∈ Finset.range 16, n l' * dotp l' u) =
      4 * (∑ l' ∈ Finset.range 15, n (l'+1)) + 4 * n l := by
  interval_cases l <;> simp [Finset.sum_range_succ, dotp, par4] <;> ring

theorem dsum8 (l : Nat) (hl : 0 < l) (hl' : l < 16) :
    ∑ u ∈ Finset.range 16, dotp l u = 8 := by
  interval_cases l <;> simp [Finset.sum_range_succ, dotp, par4]

theorem dotp_zero_right (l : Nat) : dotp l 0 = 0 := by simp [dotp, par4]

theorem ncnt_zero (p : ParentCore C U) (g : UF C U) : ncnt g.yU 0 = 8 := by
  unfold ncnt
  have e : Finset.univ.filter (fun j => lab4 g.yU j = 0) = (Intrinsic.support U)ᶜ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    exact (not_supp_iff g p j).symm
  rw [e, support_size p]

theorem ncnt_total (y : Fin 4 → C) : ∑ l ∈ Finset.range 16, ncnt y l = 73 := by
  unfold ncnt
  rw [← Finset.card_eq_sum_card_fiberwise (f := lab4 y) (s := Finset.univ) (t := Finset.range 16)
    (fun j _ => Finset.mem_range.mpr (pack4_lt _))]
  simp


theorem walsh65 (p : ParentCore C U) (g : UF C U) (t : Nat → Nat)
    (hW : ∀ u, 0 < u → u < 16 → wt (enc4 g.yU u).val = 34 + 2 * t u)
    (l : Nat) (hl : 0 < l) (hl' : l < 16) :
    2 * ncnt g.yU l = 6 + ∑ u ∈ Finset.range 16, dotp l u * t u := by
  have key := walsh_id (ncnt g.yU) l hl hl'
  have tot := ncnt_total g.yU
  rw [Finset.sum_range_succ', ncnt_zero p g] at tot
  have lhs : ∑ u ∈ Finset.range 16, dotp l u * (∑ l' ∈ Finset.range 16, ncnt g.yU l' * dotp l' u) =
      ∑ u ∈ Finset.range 16, (34 * dotp l u + 2 * (dotp l u * t u)) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_range] at hu
    rw [← wt_enc4 g.yU u hu]
    by_cases h0 : u = 0
    · subst h0; rw [dotp_zero_right]; ring
    · rw [hW u (by omega) hu]; ring
  rw [lhs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, dsum8 l hl hl'] at key
  omega

end
end Binary73.TypeBC.Bridge
