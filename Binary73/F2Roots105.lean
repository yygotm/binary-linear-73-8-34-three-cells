import Binary73.F2Pin105
import Binary73.F2Pair105
import Binary73.F2Pair102

namespace Binary73.F2E4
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

open F2E6 (choices pinned)
open F2E2 (Key packed readKey boxFor)
open F3T4 (rewrap)
open F4T1 (Box Frame Holds weightAt one_shape uLine)
open F3T3 (Exterior)
open F3T2 (fails no_fail)

inductive Route where
  | fromE (a : Label)
  | fromF (a : Label)
  | ue (a b : Label)
  | uf (b : Label)
  | ee (a b : Label)
  | fe (a b : Label)

/-- Use the same root and the same rows in both comparisons.
    The U word is nonzero. The f offset is part of the certificate. -/
def test (q : Key) (box : Box) (s : Fin 7) : Route → Bool
  | .fromE a => fails box (2,a) (weightAt 2 q.2.1.2.2 a) s
  | .fromF a => fails box (1,a) (weightAt 1 q.1.2.2 a) s
  | .fe a b => Binary73.F2E3.pairFails box a b (weightAt 1 q.1.2.2 a) (weightAt 2 q.2.1.2.2 b) s
  | .ue a b => if a = 0 then false else
      Binary73.F2E6.pairFails box a b (weightAt 0 uLine a) (weightAt 2 q.2.1.2.2 b) s
  | .uf b => pairFails box false 1 b (weightAt 0 uLine 1) (weightAt 1 q.1.2.2 b) s
  | .ee a b => pairFails box true a b (weightAt 2 q.2.1.2.2 a) (weightAt 2 q.2.1.2.2 b) s

def Certified (q : Key) (box : Box) : Prop :=
  ∀ s : Fin 7, ∃ route : Route, test q box s route = true

def Pass (q : Key) : Prop :=
  boxFor q 4 = [] ∨ Certified q (boxFor q) ∨ ∀ ns ∈ choices q, Certified q (pinned q ns)

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}

theorem impossible (heavy : Heavy71) (p : Parent C U)
    {x : Rows} {a b c : Fin 256} {box : Box} (W : Frame pos ch (rewrap x)) (ext : Exterior W)
    (hb : Holds box (rewrap x)) (cert : Certified (readKey a b c x) box) : False := by
  obtain ⟨s,hs⟩ := one_shape p W
  obtain ⟨route,bad⟩ := cert s
  cases route with
  | fromE i =>
    have safe := no_fail heavy p W ext hb s hs (2,i) (show (2 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe bad
  | fromF i =>
    have safe := no_fail heavy p W ext hb s hs (1,i) (show (1 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe bad
  | fe i j =>
    have safe := Binary73.F2E3.no_pair_fail heavy p W ext hb s hs i j
    rw [W.readW,W.readW] at safe
    exact safe bad
  | ue i j =>
    by_cases hn : i = 0
    · simp [test,hn] at bad
    · simp only [test,if_neg hn] at bad
      have safe := Binary73.F2E6.no_pair_fail heavy p W ext hb s hs i j hn
      rw [W.readW,W.readW] at safe
      exact safe bad
  | uf j =>
    have safe := no_pair_fail heavy p W ext hb s hs false 1 j
      (fun _ => (show (1 : Label) ≠ 0 by decide))
    change pairFails box false 1 j (wt (W.word (0,1)).val) (wt (W.word (1,j)).val) s ≠ true at safe
    rw [W.readW,W.readW] at safe
    exact safe bad
  | ee i j =>
    have safe := no_pair_fail heavy p W ext hb s hs true i j (by intro h; cases h)
    change pairFails box true i j (wt (W.word (2,i)).val) (wt (W.word (2,j)).val) s ≠ true at safe
    rw [W.readW,W.readW] at safe
    exact safe bad


theorem reject_frame (heavy : Heavy71) (p : Parent C U)
    {x : Rows} {a b c : Fin 256} (W : Frame pos ch (rewrap x)) (ext : Exterior W)
    (hb : Holds (boxFor (readKey a b c x)) (rewrap x))
    (hpin : ∃ ns ∈ choices (readKey a b c x), Holds (pinned (readKey a b c x) ns) (rewrap x))
    (cert : Pass (readKey a b c x)) : False := by
  rcases cert with empty|roots|branches
  · have mem := hb 4
    rw [empty] at mem
    simp at mem
  · exact impossible heavy p W ext hb roots
  · obtain ⟨ns,mem,hb'⟩ := hpin
    exact impossible heavy p W ext hb' (branches ns mem)

#check test
#check impossible
#check reject_frame
#print axioms test
#print axioms impossible
#print axioms reject_frame

end
end Binary73.F2E4
