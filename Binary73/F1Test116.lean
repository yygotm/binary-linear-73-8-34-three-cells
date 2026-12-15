import BinaryBasics.Basic
import CodeArithmetic.Weight
import Binary73.F1Pair116
import Binary73.F2Rows101
import Binary73.F2Check101
import Binary73.F2Pair103
import Binary73.F2Pin103
import Binary73.F2Roots101
import Binary73.F3Cut96
import Binary73.F3Inner95
import Binary73.F3Frame94
import Binary73.F3Refine93
import Binary73.F4Frame89
import Binary73.F4Rad89
import Binary73.F4Bounds89
import Binary73.Types
import Binary73.Position51
import Binary73.Parent51
import Binary73.Chart51

namespace Binary73.F1E5
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- Route 0 uses e, 1 uses f, 2 uses U[1] and e. The offset is in this chart. -/
def test (q : Binary73.F2E2.Key) (box : Binary73.F4T1.Box) (s : Fin 7) (r : Fin 3 × Fin 16) : Bool :=
  if r.1 = 0 then Binary73.F3T2.fails box (2,r.2) (Binary73.F4T1.weightAt 2 q.2.1.2.2 r.2) s
  else if r.1 = 1 then Binary73.F3T2.fails box (1,r.2) (Binary73.F4T1.weightAt 1 q.1.2.2 r.2) s
  else Binary73.F2E6.pairFails box 1 r.2 (Binary73.F4T1.weightAt 0 Binary73.F4T1.uLine 1) (Binary73.F4T1.weightAt 2 q.2.1.2.2 r.2) s

def Certified (q : Binary73.F2E2.Key) (box : Binary73.F4T1.Box) : Prop :=
  ∀ s : Fin 7, ∃ route : Fin 3 × Fin 16, test q box s route = true

def Pass (q : Binary73.F2E2.Key) : Prop :=
  Binary73.F2E2.boxFor q 4 = [] ∨ Certified q (Binary73.F2E2.boxFor q) ∨ ∀ ns ∈ Binary73.F2E6.choices q, Certified q (Binary73.F2E6.pinned q ns)

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C} {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem impossible (heavy : Binary73.Heavy71) (p : Binary73.Trunk51.Parent C U)
    {x : Binary73.F3Refine93.Rows} {a b c : Fin 256} {box : Binary73.F4T1.Box} (W : Binary73.F4T1.Frame pos ch (Binary73.F3T4.rewrap x)) (ext : Binary73.F3T3.Exterior W)
    (hb : Binary73.F4T1.Holds box (Binary73.F3T4.rewrap x)) (cert : Certified (Binary73.F2E2.readKey a b c x) box) : False := by
  obtain ⟨s,hs⟩ := Binary73.F4T1.one_shape p W
  obtain ⟨route,bad⟩ := cert s
  unfold test at bad
  split_ifs at bad
  · have safe := Binary73.F3T2.no_fail heavy p W ext hb s hs (2,route.2) (show (2 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe bad
  · have safe := Binary73.F3T2.no_fail heavy p W ext hb s hs (1,route.2) (show (1 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe bad
  · exact pair_sound heavy p W ext hb s hs 1 route.2 (show (1 : Fin 16) ≠ 0 by decide) bad

theorem reject_frame (heavy : Binary73.Heavy71) (p : Binary73.Trunk51.Parent C U)
    {x : Binary73.F3Refine93.Rows} {a b c : Fin 256} (W : Binary73.F4T1.Frame pos ch (Binary73.F3T4.rewrap x)) (ext : Binary73.F3T3.Exterior W)
    (hb : Binary73.F4T1.Holds (Binary73.F2E2.boxFor (Binary73.F2E2.readKey a b c x)) (Binary73.F3T4.rewrap x))
    (hpin : ∃ ns ∈ Binary73.F2E6.choices (Binary73.F2E2.readKey a b c x), Binary73.F4T1.Holds (Binary73.F2E6.pinned (Binary73.F2E2.readKey a b c x) ns) (Binary73.F3T4.rewrap x))
    (cert : Pass (Binary73.F2E2.readKey a b c x)) : False := by
  rcases cert with empty|roots|branches
  · have mem := hb 4
    rw [empty] at mem
    simp at mem
  · exact impossible heavy p W ext hb roots
  · obtain ⟨ns,mem,hb'⟩ := hpin
    exact impossible heavy p W ext hb' (branches ns mem)

end

#check Binary73.F1E5.test
#check Binary73.F1E5.Certified
#check Binary73.F1E5.Pass
#check Binary73.F1E5.impossible
#check Binary73.F1E5.reject_frame

#print axioms Binary73.F1E5.test
#print axioms Binary73.F1E5.Certified
#print axioms Binary73.F1E5.Pass
#print axioms Binary73.F1E5.impossible
#print axioms Binary73.F1E5.reject_frame

end Binary73.F1E5
