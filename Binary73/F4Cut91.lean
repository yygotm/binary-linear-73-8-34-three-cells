import Binary73.F4Mixed91

namespace Binary73.F4T2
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
  boxOK issue reject_issued narrowBox readPartner not_violates
  Trace trace_of_extracted makeFrame boxFor leader_values list_pick89 guarded_all_at)

/-- Minimize the entire signed contribution of a row, preserving its
    sixteen entries together even when some coefficients are negative. -/
def signedLine (x : Ix) (u : Fin 8) (line : List ℕ) : ℤ :=
  (List.ofFn fun a : Label =>
    phase (plus (u,a) x) * (weightAt u line a - 34)).sum

def floorSum (box : Box) (x : Ix) : ℤ :=
  (List.ofFn fun u : Fin 8 => least ((box u).map (signedLine x u))).sum

def highW (box : Box) (x : Ix) : ℤ :=
  -least ((box x.1).map fun line => -weightAt x.1 line x.2)

def spread (box : Box) (s : Fin 7) : ℤ :=
  ∑ r ∈ shape s, (highW box (plus (cut s) r) - lowW box r)

def mixedFail (box : Box) (x : Ix) (wx : ℤ) (s : Fin 7) : Bool :=
  decide (160 + 8*spread box s + 4*bonus x s <
    4*demand box x wx + 2*floorSum box x)

/-- The inequality at one *fixed* radical. -/
def jointFail (box : Box) (x y : Ix) (wx wy : ℤ) (s : Fin 7) : Bool :=
  decide (1168 + bonus x s + bonus y s <
    demand box x wx + demand box y wy + (if y.1 = 1 then 128 else 0) +
    4*radCost box x y s)

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : Rows} {box : Box}

theorem floor_le (W : Frame pos ch rs) (hb : Holds box rs) (x : Ix) :
    floorSum box x ≤ ∑ i : Ix, phase (plus i x) * surplus (W.word i) := by
  rw [floorSum,List.sum_ofFn,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro u _
  have lo : least ((box u).map (signedLine x u)) ≤ signedLine x u (F4T1.linesOf rs u) :=
    least_le (List.mem_map.mpr ⟨_,hb u,rfl⟩)
  refine lo.trans (le_of_eq ?_)
  rw [signedLine,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro a _
  rw [surplus,W.readW]

theorem spread_ge (W : Frame pos ch rs) (hb : Holds box rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) :
    (∑ r ∈ rad C, (wt (W.word (cut s)+r).val:ℤ)) -
      (∑ r ∈ rad C, (wt r.val:ℤ)) ≤ spread box s := by
  have hi (i : Ix) : (wt (W.word i).val:ℤ) ≤ highW box i := by
    rcases i with ⟨u,a⟩
    have h : least ((box u).map fun line => -weightAt u line a) ≤
        -weightAt u (F4T1.linesOf rs u) a := least_le (List.mem_map.mpr ⟨_,hb u,rfl⟩)
    rw [W.readW]
    change _ ≤ -least ((box u).map fun line => -weightAt u line a)
    omega
  rw [← hs,Finset.sum_image W.inj.injOn,Finset.sum_image W.inj.injOn,
    ← Finset.sum_sub_distrib,spread]
  apply Finset.sum_le_sum
  intro r _
  have h := hi (plus (cut s) r)
  rw [W.add] at h
  exact sub_le_sub h (lowW_le W hb r)

theorem no_mixed (heavy : Heavy71) (p : Parent C U)
    (W : Frame pos ch rs) (hb : Holds box rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C)
    (x : Ix) (hx : x.1 ≠ 0) :
    mixedFail box x (wt (W.word x).val) s ≠ true := by
  intro test
  have bad := of_decide_eq_true (show decide (160 + 8*spread box s + 4*bonus x s <
    4*demand box x (wt (W.word x).val) + 2*floorSum box x) = true from test)
  have h1 := mixed_pair p W s hs x
  have h2 := tau_difference p (W.word x) (W.word (cut s))
  have h3 := demand_le heavy p W hb s hs x hx
  have h4 := floor_le W hb x
  have h5 := spread_ge W hb s hs
  omega

theorem no_joint (heavy : Heavy71) (p : Parent C U)
    (W : Frame pos ch rs) (hb : Holds box rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) (x y : Ix)
    (hx : x.1 = 1) (hy : y.1 ≠ 0) :
    jointFail box x y (wt (W.word x).val) (wt (W.word y).val) s ≠ true := by
  intro test
  have dx := demand_le heavy p W hb s hs x (by rw [hx]; decide)
  have dy := demand_le heavy p W hb s hs y hy
  have cost := cost_le W hb s hs x y
  have rwts := rad_weight_sum p
  have trans := translate_sum p (W.word x + W.word y)
  have joint := joint_cut p ch pos (W.word x) (W.word y) (decide (y.1 = 1)) (by
    intro eq
    obtain ⟨g,f⟩ := W.fcoset
    refine ⟨g x.2,g y.2,?_,?_⟩
    · exact (congrArg W.word (show x = (1,x.2) from Prod.ext hx rfl)).trans (f x.2)
    · exact (congrArg W.word (show y = (1,y.2) from Prod.ext (of_decide_eq_true eq) rfl)).trans (f y.2))
  unfold jointFail at test
  have bad := of_decide_eq_true test
  simp only [decide_eq_true_eq] at joint
  by_cases e : y.1 = 1
  · simp only [if_pos e] at joint bad
    omega
  · simp only [if_neg e] at joint bad
    omega


#check floor_le
#check spread_ge
#check no_mixed
#check no_joint
#print axioms floor_le
#print axioms spread_ge
#print axioms no_mixed
#print axioms no_joint

end
end Binary73.F4T2
