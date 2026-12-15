import Binary73.F2Joint103

namespace Binary73.F2E6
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
def pairFails (box : Box) (a b : Label) (wa wb : ℤ) (s : Fin 7) : Bool :=
  decide (2336 - 8 * radCost box (0,a) (2,b) s -
    2 * lower box true (0,0) - 2 * lower box true (plus (0,a) (2,b)) +
    2 * upper box true (0,a) + 2 * upper box true (2,b) -
    lower box false (0,a) - lower box false (2,b) +
    2 * (bonus (0,a) s + bonus (2,b) s) <
    2 * (demand box (0,a) wa + demand box (2,b) wb))

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : F4Refine79.Rows} {box : Box}

open F4T1 (twiceLocal_le baseConst)
open Coincident52 (qrad)
open Leaf62056 (pi_identity)

theorem demand_nonzero (heavy : Heavy71) (p : Parent C U) (W : Frame pos ch rs)
    (hb : Holds box rs) (s : Fin 7) (hs : (shape s).image W.word = rad C)
    (x : Ix) (xn : x ≠ (0,0)) :
    demand box x (wt (W.word x).val) ≤ 8*tau (W.word x) + bonus x s := by
  have nz : W.word x ≠ 0 := fun h => xn (W.inj (h.trans W.zero.symm))
  have lo := twiceLocal_le W hb x nz
  have eq := pi_identity heavy p (full_parent p pos.e pos.eight) (W.word x) nz
  have mem : W.word x ∈ rad C ↔ x ∈ shape s := by
    rw [← hs]; simp [Finset.mem_image,W.inj.eq_iff]
  have q : qbit (W.word x).val = 0 ↔ (wt (W.word x).val : ℤ) % 4 = 0 := by
    rw [qzero p]; omega
  unfold demand baseConst bonus
  by_cases hr : W.word x ∈ rad C
  · rw [if_pos hr] at eq
    rw [if_pos (mem.mp hr),if_pos (q.mp (qrad p _ hr))]
    omega
  · rw [if_neg hr] at eq
    rw [if_neg (mt mem.mpr hr)]
    by_cases hq : qbit (W.word x).val = 0
    · rw [if_pos hq] at eq
      rw [if_pos (q.mp hq)]
      omega
    · rw [if_neg hq] at eq
      rw [if_neg (mt q.mpr hq)]
      omega

theorem no_pair_fail (heavy : Heavy71) (p : Parent C U) (W : Frame pos ch rs)
    (ext : Exterior W) (hb : Holds box rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) (a b : Label) (ha : a ≠ 0) :
    pairFails box a b (wt (W.word (0,a)).val) (wt (W.word (2,b)).val) s ≠ true := by
  have dx := demand_nonzero heavy p W hb s hs (0,a) (fun h => ha (congrArg Prod.snd h))
  have dy := demand_le heavy p W hb s hs (2,b) (show (2 : Fin 8) ≠ 0 by decide)
  have cost := cost_le W hb s hs (0,a) (2,b)
  have joint := pair_tau p W ext s hs a b
  simp only [W.add] at joint
  have o := (moment_bounds W hb true (0,0)).1
  have z := (moment_bounds W hb true (plus (0,a) (2,b))).1
  have x := (moment_bounds W hb true (0,a)).2
  have y := (moment_bounds W hb true (2,b)).2
  have lx := (moment_bounds W hb false (0,a)).1
  have ly := (moment_bounds W hb false (2,b)).1
  intro test
  unfold pairFails at test
  have bad := of_decide_eq_true test
  omega

#check demand_nonzero
#check pairFails
#check no_pair_fail
#print axioms demand_nonzero
#print axioms pairFails
#print axioms no_pair_fail

end
end Binary73.F2E6
