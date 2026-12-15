import Binary73.F3Tau96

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

/-- For signs of the form 73 - 2w the larger weight gives a lower bound. -/
def lower (box : Box) (b : Bool) (x : Ix) : ℤ :=
  ∑ i : Ix, if band b i then 73 - 2 * highW box (plus i x) else 0

def upper (box : Box) (b : Bool) (x : Ix) : ℤ :=
  ∑ i : Ix, if band b i then 73 - 2 * lowW box (plus i x) else 0

def radLow (box : Box) (s : Fin 7) : ℤ := ∑ i ∈ shape s, lowW box i

def fails (box : Box) (x : Ix) (wx : ℤ) (s : Fin 7) : Bool :=
  decide (1168 - 8 * radLow box s + 2 * bonus x s + fee x * 4 + 2 * upper box true x <
    2 * demand box x wx + 2 * lower box true (0,0) + lower box false x)

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : F4Refine79.Rows} {box : Box}

theorem moment_bounds (W : Frame pos ch rs) (hb : Holds box rs) (b : Bool) (x : Ix) :
    lower box b x ≤ moment W b x ∧ moment W b x ≤ upper box b x := by
  have hi (i : Ix) : (wt (W.word i).val:ℤ) ≤ highW box i := by
    rcases i with ⟨u,a⟩
    have h : least ((box u).map fun line => -weightAt u line a) ≤
        -weightAt u (F4T1.linesOf rs u) a := least_le (List.mem_map.mpr ⟨_,hb u,rfl⟩)
    rw [W.readW]
    change _ ≤ -least ((box u).map fun line => -weightAt u line a)
    omega
  unfold lower moment upper
  constructor
  · apply Finset.sum_le_sum
    intro i _
    by_cases h : band b i
    · simp only [if_pos h]
      have w := hi (plus i x)
      omega
    · simp [h]
  · apply Finset.sum_le_sum
    intro i _
    by_cases h : band b i
    · simp only [if_pos h]
      have w := lowW_le W hb (plus i x)
      omega
    · simp [h]

theorem no_fail (heavy : Heavy71) (p : Parent C U) (W : Frame pos ch rs)
    (ext : Exterior W) (hb : Holds box rs) (s : Fin 7)
    (hs : (shape s).image W.word = rad C) (x : Ix) (nx : x.1 ≠ 0) :
    fails box x (wt (W.word x).val) s ≠ true := by
  have need := demand_le heavy p W hb s hs x nx
  have tauMax := tau_bound p W ext s hs x
  have rk : radLow box s ≤ 2 * (73 - (nZero C:ℤ)) := by
    rw [← rad_weight_sum p,← hs,Finset.sum_image W.inj.injOn]
    exact Finset.sum_le_sum (fun i _ => lowW_le W hb i)
  have a := (moment_bounds W hb true (0,0)).1
  have b := (moment_bounds W hb true x).2
  have d := (moment_bounds W hb false x).1
  intro h
  unfold fails at h
  have bad := of_decide_eq_true h
  omega

#check moment_bounds
#check no_fail
#print axioms moment_bounds
#print axioms no_fail

end
end Binary73.F3T2
