import Binary73.F3Inner95

namespace Binary73.F3T3
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open Coincident52 (rad nZero rad_weight_sum pol gauss mixed twice_mixed)
open Leaf62056 (tau tauTerm)
open F4T1 (Ix plus low Frame weightAt Box Holds least least_le shape one_shape
  translate_sum demand demand_le bonus radCost cost_le)
open F4T2 (phase cut cut_out phase_zero pol_section highW)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- Each site vanishing on L contributes 32. Use the largest permissible
    weight in each slot so that the correction is a lower bound. -/
def credit (box : Box) : ℤ :=
  ∑ x : Ix, if x.2.val < 4 then 73 - 2 * highW box x else 0

def flipIx (w : Ix) : Ix ≃ Ix where
  toFun x := plus x w
  invFun x := plus x w
  left_inv := by
    intro x
    apply Prod.ext
    · exact (by decide : ∀ i j : Fin 8, (i ^^^ j) ^^^ j = i) x.1 w.1
    · exact (by decide : ∀ i j : Label, (i ^^^ j) ^^^ j = i) x.2 w.2
  right_inv := by
    intro x
    apply Prod.ext
    · exact (by decide : ∀ i j : Fin 8, (i ^^^ j) ^^^ j = i) x.1 w.1
    · exact (by decide : ∀ i j : Label, (i ^^^ j) ^^^ j = i) x.2 w.2

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : F4Refine79.Rows} {box : Box}

theorem inner_moment (W : Frame pos ch rs) (j : Fin 73) :
    (∑ x : Ix, if x.2.val < 4 then sign ((W.word x).val j) else 0) =
      32 * (if j ∈ innerSites W then (1:ℤ) else 0) := by
  by_cases hj : Silent W j
  · have m : j ∈ innerSites W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    rw [if_pos m,mul_one]
    have n : (∑ x : Ix, if x.2.val < 4 then (1:ℤ) else 0) = 32 := by decide +kernel
    refine Eq.trans ?_ n
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x.2.val < 4
    · simp [hx,hj x hx,sign]
    · simp only [if_neg hx]
  have m : j ∉ innerSites W := fun h => hj (Finset.mem_filter.mp h).2
  rw [if_neg m,mul_zero]
  have witness : ∃ w : Ix, w.2.val < 4 ∧ (W.word w).val j ≠ 0 := by
    by_contra none
    apply hj
    intro w hw
    by_contra nz
    exact none ⟨w,hw,nz⟩
  obtain ⟨w,hw,nz⟩ := witness
  let g (x : Ix) : ℤ := if x.2.val < 4 then sign ((W.word x).val j) else 0
  have pair (x : Ix) : g (plus x w) = -g x := by
    have lowEq : (plus x w).2.val < 4 ↔ x.2.val < 4 :=
      (by decide +kernel : ∀ a b : Label, b.val < 4 →
        ((a ^^^ b).val < 4 ↔ a.val < 4)) x.2 w.2 hw
    have neg : sign ((W.word w).val j) = -1 := by simp [sign,nz]
    dsimp only [g]
    rw [W.add,Submodule.coe_add,Pi.add_apply,sign_add,neg,if_congr lowEq rfl rfl]
    split <;> ring
  have sum : (∑ x : Ix, g (plus x w)) = ∑ x : Ix, g x := Equiv.sum_comp (flipIx w) g
  simp only [pair,Finset.sum_neg_distrib] at sum
  change (∑ x : Ix, g x) = 0
  omega

theorem credit_le (W : Frame pos ch rs) (hb : Holds box rs) :
    credit box ≤ 32 * ((innerSites W).card : ℤ) := by
  have hi (i : Ix) : (wt (W.word i).val:ℤ) ≤ highW box i := by
    rcases i with ⟨u,a⟩
    have h : least ((box u).map fun line => -weightAt u line a) ≤
        -weightAt u (F4T1.linesOf rs u) a := least_le (List.mem_map.mpr ⟨_,hb u,rfl⟩)
    rw [W.readW]
    change _ ≤ -least ((box u).map fun line => -weightAt u line a)
    omega
  have eq : (∑ x : Ix, if x.2.val < 4 then 73 - 2 * (wt (W.word x).val : ℤ) else 0) =
      32 * ((innerSites W).card : ℤ) := by
    have one (x : Ix) : (if x.2.val < 4 then 73 - 2 * (wt (W.word x).val : ℤ) else 0) =
        ∑ j : Fin 73, if x.2.val < 4 then sign ((W.word x).val j) else 0 := by
      by_cases hx : x.2.val < 4
      · simp only [if_pos hx]
        exact (show (∑ j, sign ((W.word x).val j)) = 73 - 2 * (wt (W.word x).val : ℤ) from signed_univ _).symm
      · simp [hx]
    simp_rw [one]
    rw [Finset.sum_comm]
    simp_rw [inner_moment W]
    rw [← Finset.mul_sum,Finset.sum_ite_mem_eq (innerSites W) (fun _ => (1:ℤ))]
    simp
  refine le_trans ?_ eq.le
  unfold credit
  apply Finset.sum_le_sum
  intro i _
  have h := hi i
  by_cases hi' : i.2.val < 4
  · simp only [if_pos hi']; omega
  · simp [hi']

#check inner_moment
#check credit_le
#print axioms inner_moment
#print axioms credit_le

end
end Binary73.F3T3
