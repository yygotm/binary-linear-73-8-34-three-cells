import Binary73.F2Check102
import Binary73.F2Roots101
import Binary73.F2Pair102

namespace Binary73.F2E3
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open F2E2 (Key packed readKey boxFor)
open F4T1 (Ix bonus demand radCost plus)
open F3T2 (upper lower radLow fee)
open F3T4 (narrowBox narrow_holds seven seven_exact rewrap)
open F3T5 (domainBits)
open F4T1 (Box Frame Holds weightAt one_shape)
open F3T3 (Exterior)
open F3T2 (fails no_fail)

theorem actual_holds {x : Rows} {picks : Picks} {r s h w : Fin 8} {a b c : Fin 256}
    (data : Joint r s h w a b c x picks) :
    Holds (boxFor (readKey a b c x)) (rewrap x) := by
  have pool (t : Fin 7) (ht : t ∈ ordinaryZ) : x t ∈ poolsFor (maskAt a b c) t := by
    rw [pool_at _ t ht]
    exact data.ordinaryRows t ht
  have hb := narrow_holds (rs := x) (mask := maskAt a b c) (r := picks) data.columns pool
  simp only [boxFor,readKey,packed,seven_exact]
  exact hb

/-- On an actual frame this is an upper bound on the unused integer
    allowance in the single-word comparison, without a floor. -/
def slack (box : Box) (x : Ix) (wx : ℤ) (s : Fin 7) : ℤ :=
  (1168 - 8 * radLow box s + 2 * bonus x s + fee x * 4 + 2 * upper box true x) -
    (2 * demand box x wx + 2 * lower box true (0,0) + lower box false x)

/-- In exact coordinates this is 32 times the Hamming separation on
    the unknown sites. The boxed version is used only via the inequality. -/
def separation (box : Box) (a b : Label) (s : Fin 7) : ℤ :=
  8 * radCost box (1,a) (2,b) s - 16 * radLow box s -
    2 * lower box true (0,0) + 2 * lower box true (plus (1,a) (2,b))

theorem budget_triangle {box : Box} {a b : Label} {wx wy : ℤ} {s : Fin 7}
    (safe : pairFails box a b wx wy s ≠ true) :
    separation box a b s ≤ slack box (1,a) wx s + slack box (2,b) wy s := by
  have fees : fee (1,a) = -32 ∧ fee (2,b) = 32 :=
    (by decide : ∀ x y : Label, fee (1,x) = -32 ∧ fee (2,y) = 32) a b
  unfold pairFails at safe
  unfold separation slack
  rw [fees.1,fees.2]
  by_contra h
  apply safe
  apply decide_eq_true
  omega

def collision (box : Box) (a b : Label) (wx wy : ℤ) (s : Fin 7) : Bool :=
  decide (slack box (1,a) wx s = 0 ∧ slack box (2,b) wy s = 0 ∧
    0 < separation box a b s)

theorem zero_collision {box : Box} {a b : Label} {wx wy : ℤ} {s : Fin 7}
    (safe : pairFails box a b wx wy s ≠ true) :
    collision box a b wx wy s ≠ true := by
  intro bad
  unfold collision at bad
  obtain ⟨hx,hy,hd⟩ := of_decide_eq_true bad
  have bound := budget_triangle safe
  rw [hx,hy,add_zero] at bound
  exact (not_lt_of_ge bound) hd

inductive Route where
  | fromE (a : Label)
  | fromF
  | collision

/-- Read both words from the same two rows. The last branch also verifies
    the two exact single-word equalities before the joint inequality. -/
def test (q : Key) (s : Fin 7) : Route → Bool
  | .fromE a => fails (boxFor q) (2,a) (weightAt 2 q.2.1.2.2 a) s
  | .fromF => fails (boxFor q) (1,0) (weightAt 1 q.1.2.2 0) s
  | .collision =>
    let box := boxFor q
    let wx := weightAt 1 q.1.2.2 0
    let wy := weightAt 2 q.2.1.2.2 1
    F2E3.collision box 0 1 wx wy s

def Pass (q : Key) : Prop :=
  boxFor q 4 = [] ∨ ∀ s : Fin 7, ∃ route : Route, test q s route = true

theorem retained {x : Rows} {picks : Picks} {r s h w : Fin 8} {a b c : Fin 256}
    (data : Joint r s h w a b c x picks) (ok : Checked r s h w) :
    readKey a b c x ∈ survivors ∧ Holds (boxFor (readKey a b c x)) (rewrap x) :=
  ⟨listed data ok, actual_holds data⟩

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}

theorem reject_frame (heavy : Heavy71) (p : Parent C U)
    {x : Rows} {a b c : Fin 256} (W : Frame pos ch (rewrap x)) (ext : Exterior W)
    (hb : Holds (boxFor (readKey a b c x)) (rewrap x))
    (cert : Pass (readKey a b c x)) : False := by
  rcases cert with empty|roots
  · have mem := hb 4
    rw [empty] at mem
    simp at mem
  obtain ⟨s,hs⟩ := one_shape p W
  obtain ⟨route,bad⟩ := roots s
  cases route with
  | fromE i =>
    have safe := no_fail heavy p W ext hb s hs (2,i) (show (2 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe bad
  | fromF =>
    have safe := no_fail heavy p W ext hb s hs (1,0) (show (1 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe bad
  | collision =>
    have safe := no_pair_fail heavy p W ext hb s hs 0 1
    rw [W.readW,W.readW] at safe
    exact zero_collision safe bad

#check actual_holds
#check slack
#check separation
#check budget_triangle
#check zero_collision
#check test
#check retained
#check reject_frame
#print axioms actual_holds
#print axioms slack
#print axioms separation
#print axioms budget_triangle
#print axioms zero_collision
#print axioms test
#print axioms retained
#print axioms reject_frame

end
end Binary73.F2E3
