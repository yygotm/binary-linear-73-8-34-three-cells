import Binary73.F3Moments96

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open Coincident52 (rad nZero rad_weight_sum pol gauss mixed twice_mixed)
open Leaf62056 (tau tauTerm)
open F4T1 (Ix plus low Frame weightAt Box Holds least least_le shape one_shape
  lowW lowW_le demand demand_le bonus)
open F4T2 (phase cut cut_out phase_zero pol_section highW)
open F3T3 (Exterior Silent innerSites silent_inside zero_character inner_moment flipIx)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : F4Refine79.Rows} {box : Box}

theorem row_zero (W : Frame pos ch rs) {j : Fin 73}
    (inside : j ∈ Intrinsic.support U) (u : Fin 8) :
    (∑ a : Label, sign ((W.word (u,a)).val j)) = 0 := by
  have each (a : Label) : sign ((W.word (u,a)).val j) =
      sign ((W.word (u ^^^ 1,0)).val j) * sign ((W.word (1,a)).val j) := by
    have eq := W.add (u ^^^ 1,0) (1,a)
    rw [(by decide +kernel : ∀ i : Fin 8, ∀ b : Label,
      plus (i ^^^ 1,0) (1,b) = (i,b)) u a] at eq
    rw [eq,Submodule.coe_add,Pi.add_apply,sign_add]
  rw [Finset.sum_congr rfl (fun a _ => each a),← Finset.mul_sum,
    zero_character W inside,mul_zero]

/-- On an interior column the terms depending only on the row cancel.
    phase = 4·1_small - 2·1_wide + (1 - 2·1_{u<2}). -/
theorem phase_split (W : Frame pos ch rs) {j : Fin 73}
    (inside : j ∈ Intrinsic.support U) :
    (∑ x : Ix, phase x * sign ((W.word x).val j)) =
      4 * coeff W true j - 2 * coeff W false j := by
  let rest (u : Fin 8) : ℤ := if u.val < 2 then -1 else 1
  have tail0 : (∑ x : Ix, rest x.1 * sign ((W.word x).val j)) = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro u _
    change (∑ a : Label, rest u * sign ((W.word (u,a)).val j)) = 0
    rw [← Finset.mul_sum,row_zero W inside u,mul_zero]
  have point (x : Ix) : phase x * sign ((W.word x).val j) =
      4 * (if band true x then sign ((W.word x).val j) else 0) -
      2 * (if band false x then sign ((W.word x).val j) else 0) +
      rest x.1 * sign ((W.word x).val j) := by
    by_cases ha : x.2.val < 4 <;> by_cases hu : x.1.val < 2 <;>
      simp [phase,F4T2.positiveQ,rest,band,ha,hu] <;> (try split_ifs) <;> omega
  rw [Finset.sum_congr rfl (fun x _ => point x),Finset.sum_add_distrib,tail0,add_zero,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] <;> rfl

theorem inner_gauss (p : Parent C U) (W : Frame pos ch rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C)
    {j : Fin 73} (inside : j ∈ Intrinsic.support U) (hj : FixedSite W j) :
    gauss (column C j) = if DZero W j then -32 else 32 := by
  have hcut := hj (cut s) ((by decide +kernel : ∀ i : Fin 7, band true (cut i)) s)
  rw [section_gauss_at p W s hs hcut,phase_split W inside,small_coeff,wide_coeff,
    if_pos hj,if_congr (silent_iff W hj) rfl rfl]
  split <;> norm_num

theorem inner_sign (p : Parent C U) (W : Frame pos ch rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C)
    {j : Fin 73} (inside : j ∈ Intrinsic.support U) (hj : FixedSite W j) :
    Leaf62056.good C j ∧ mixed (column C j) = if Silent W j then -16 else 16 := by
  have result := inner_gauss p W s hs inside hj
  rw [if_congr (silent_iff W hj).symm rfl rfl] at result
  constructor
  · intro r hr
    by_contra nz
    have bad := Coincident52.outside_vanish p (column C j) r hr nz
    rw [result] at bad
    split at bad <;> norm_num at bad
  · have twice := twice_mixed p (column C j) (full_parent p pos.e pos.eight j)
    rw [result] at twice
    by_cases z : Silent W j <;> simp only [z,if_true,if_false] at twice ⊢ <;> omega

#check row_zero
#check phase_split
#check inner_gauss
#check inner_sign
#print axioms row_zero
#print axioms phase_split
#print axioms inner_gauss
#print axioms inner_sign

end
end Binary73.F3T2
