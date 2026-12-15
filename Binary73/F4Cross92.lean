import Binary73.F4Zero92

namespace Binary73.F4T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76 F4SharedCols77 F4TypeOptions78
open F4Refine79 F4OrdinaryPool80 F4ERows81 F4ERefine82 F4Outer83
open Coincident52 (rad nZero qrad card_rad rad_weight_sum dir dir_inj dir_xor)
open Leaf62056 (k pairPi pairTerm tau tauTerm pi_identity)
open scoped BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open F4Blocks84 F4Gate86 F4Scale86 F4Cache87 F4Reps87

open F4T1 (Ix plus low Frame weightAt Box Holds least least_le lowW lowW_le
  shape translate_sum joint_cut demand demand_le bonus radCost cost_le
  narrowBox not_violates violates peak
  Trace trace_of_extracted makeFrame boxFor leader_values guarded_all_at)
open F4T2 (cut mixed_pair spread spread_ge floorSum floor_le highW)


/-- Bound the contribution of the columns on which v takes the value one.
    The second term uses the SAME radical and the SAME v. -/
def shiftedSpread (box : Box) (x y : Ix) (s : Fin 7) : ℤ :=
  ∑ r ∈ shape s,
    (highW box (plus (plus (plus x y) (cut s)) r) - lowW box (plus (plus x y) r))

def crossFail (box : Box) (x y : Ix) (wx wy : ℤ) : Bool :=
  let lhs := 4*(demand box x wx + demand box y wy) +
    2*(floorSum box x + floorSum box y)
  (List.finRange 7).all fun s =>
    decide (320 + 8*(spread box s + shiftedSpread box x y s) +
      4*(bonus x s + bonus y s) < lhs)

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : Rows} {box : Box}

/-- When x and y disagree, their two signed differences cancel. -/
theorem joint_difference (p : Parent C U) (x y v : C) :
    2*(tau x - tau (x+v) + (tau y - tau (y+v))) ≤
      ((∑ r ∈ rad C, (wt (v+r).val:ℤ)) - ∑ r ∈ rad C, (wt r.val:ℤ)) +
      ((∑ r ∈ rad C, (wt (x+y+v+r).val:ℤ)) - ∑ r ∈ rad C, (wt (x+y+r).val:ℤ)) := by
  have each (j : Fin 73) :
      tauTerm x j - tauTerm (x+v) j + (tauTerm y j - tauTerm (y+v) j) ≤
      ((if Leaf62056.good C j then (1:ℤ) else 0) -
        (if Leaf62056.good C j then sign (v.val j) else 0)) +
      ((if Leaf62056.good C j then sign ((x+y).val j) else 0) -
        (if Leaf62056.good C j then sign ((x+y+v).val j) else 0)) := by
    simp only [tauTerm,Submodule.coe_add,Pi.add_apply,sign_add]
    unfold Leaf62056.sigma sign
    split_ifs <;> norm_num
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at h
  have n : (∑ j : Fin 73, if Leaf62056.good C j then (1:ℤ) else 0) = (nZero C:ℤ) := by
    simp [Leaf62056.good,nZero,Finset.sum_boole]
  rw [n] at h
  have t := translate_sum p v
  have a := translate_sum p (x+y)
  have b := translate_sum p (x+y+v)
  have w := rad_weight_sum p
  unfold tau
  omega

theorem shifted_ge (W : Frame pos ch rs) (hb : Holds box rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) (x y : Ix) :
    (∑ r ∈ rad C, (wt (W.word x + W.word y + W.word (cut s) + r).val:ℤ)) -
      (∑ r ∈ rad C, (wt (W.word x + W.word y + r).val:ℤ)) ≤
    shiftedSpread box x y s := by
  have hi (i : Ix) : (wt (W.word i).val:ℤ) ≤ highW box i := by
    rcases i with ⟨u,a⟩
    have h : least ((box u).map fun line => -weightAt u line a) ≤
        -weightAt u (F4T1.linesOf rs u) a := least_le (List.mem_map.mpr ⟨_,hb u,rfl⟩)
    rw [W.readW]
    change _ ≤ -least ((box u).map fun line => -weightAt u line a)
    omega
  rw [← hs,Finset.sum_image W.inj.injOn,Finset.sum_image W.inj.injOn,
    ← Finset.sum_sub_distrib,shiftedSpread]
  apply Finset.sum_le_sum
  intro r _
  have up := hi (plus (plus (plus x y) (cut s)) r)
  have lo := lowW_le W hb (plus (plus x y) r)
  simp only [W.add] at up lo
  exact sub_le_sub up lo

/-- Compare the two mixed identities only after fixing one root plane.
    The sign assigned to a physical coordinate cannot depend on the shift. -/
theorem no_cross (heavy : Heavy71) (p : Parent C U)
    (W : Frame pos ch rs) (hb : Holds box rs)
    (x y : Ix) (hx : x.1 ≠ 0) (hy : y.1 ≠ 0) :
    crossFail box x y (wt (W.word x).val) (wt (W.word y).val) ≠ true := by
  intro test
  obtain ⟨s,hs⟩ := F4T1.one_shape p W
  have dx := demand_le heavy p W hb s hs x hx
  have dy := demand_le heavy p W hb s hs y hy
  have mx := mixed_pair p W s hs x
  have my := mixed_pair p W s hs y
  have fx := floor_le W hb x
  have fy := floor_le W hb y
  have both := joint_difference p (W.word x) (W.word y) (W.word (cut s))
  have delta := spread_ge W hb s hs
  have extra := shifted_ge W hb s hs x y
  unfold crossFail at test
  have bad := of_decide_eq_true (List.all_eq_true.mp test s (List.mem_finRange s))
  omega

#check joint_difference
#check shifted_ge
#check no_cross
#print axioms joint_difference
#print axioms shifted_ge
#print axioms no_cross

end
end Binary73.F4T0
