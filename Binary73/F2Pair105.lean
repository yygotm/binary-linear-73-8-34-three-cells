import Binary73.F2Joint105
import Binary73.F2Pair103

namespace Binary73.F2E4
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open Coincident52 (rad nZero rad_weight_sum)
open Leaf62056 (tau tauTerm)
open F4T1 (Ix plus Frame Box Holds shape translate_sum demand demand_le bonus radCost cost_le)
open F3T3 (Exterior Silent silent_inside)
open F3T2 (FixedSite coeff small_coeff wide_coeff inside_of_fixed inner_sign
  moment moment_eq moment_bounds lower upper)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- Strict failure using the raw integer bound. No division or rounding. -/
def pairFails (box : Box) (ee : Bool) (a b : Label) (wa wb : ℤ) (s : Fin 7) : Bool :=
  decide (2336 + charge ee * 4 - 8 * radCost box (sideX ee a) (sideY ee b) s -
    2 * lower box true (0,0) - 2 * lower box true (plus (sideX ee a) (sideY ee b)) +
    2 * upper box true (sideX ee a) + 2 * upper box true (sideY ee b) -
    lower box false (sideX ee a) - lower box false (sideY ee b) +
    2 * (bonus (sideX ee a) s + bonus (sideY ee b) s) <
    2 * (demand box (sideX ee a) wa + demand box (sideY ee b) wb))

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : F4Refine79.Rows} {box : Box}

theorem no_pair_fail (heavy : Heavy71) (p : Parent C U) (W : Frame pos ch rs)
    (ext : Exterior W) (hb : Holds box rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) (ee : Bool) (a b : Label)
    (ha : ee = false → a ≠ 0) :
    pairFails box ee a b (wt (W.word (sideX ee a)).val) (wt (W.word (sideY ee b)).val) s ≠ true := by
  have xn : sideX ee a ≠ (0,0) := by
    cases ee with
    | false => exact fun h => ha rfl (congrArg Prod.snd h)
    | true => exact fun h => (show (2 : Fin 8) ≠ 0 by decide) (congrArg Prod.fst h)
  have yn : (sideY ee b).1 ≠ 0 := by
    cases ee with
    | false => exact (show (1 : Fin 8) ≠ 0 by decide)
    | true => exact (show (2 : Fin 8) ≠ 0 by decide)
  have dx := Binary73.F2E6.demand_nonzero heavy p W hb s hs (sideX ee a) xn
  have dy := demand_le heavy p W hb s hs (sideY ee b) yn
  have cost := cost_le W hb s hs (sideX ee a) (sideY ee b)
  have joint := pair_tau p W ext s hs ee a b
  simp only [W.add] at joint
  have o := (moment_bounds W hb true (0,0)).1
  have z := (moment_bounds W hb true (plus (sideX ee a) (sideY ee b))).1
  have x := (moment_bounds W hb true (sideX ee a)).2
  have y := (moment_bounds W hb true (sideY ee b)).2
  have lx := (moment_bounds W hb false (sideX ee a)).1
  have ly := (moment_bounds W hb false (sideY ee b)).1
  intro test
  unfold pairFails at test
  have bad := of_decide_eq_true test
  omega

#check pairFails
#check no_pair_fail
#print axioms pairFails
#print axioms no_pair_fail

end
end Binary73.F2E4
