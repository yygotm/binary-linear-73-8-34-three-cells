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
import Binary58.Geometry
import Binary73.E8Profile121
import Binary73.E8Pair121

namespace Binary73.E8T0
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

abbrev Route := Fin 3 × Fin 16 × Fin 16

/-- One test per fixed box and radical. Directions 0,1,2 are U,f+U,e+U. -/
def test (q : Binary73.F2E2.Key) (box : Binary73.F4T1.Box) (s : Fin 7) (r : Route) : Bool :=
  if r.1 = 0 then Binary73.F3T2.fails box (2,r.2.2) (Binary73.F4T1.weightAt 2 q.2.1.2.2 r.2.2) s
  else if r.1 = 1 then decide (r.2.1 ≠ 0) && Binary73.F2E6.pairFails box r.2.1 r.2.2
    (Binary73.F4T1.weightAt 0 Binary73.F4T1.uLine r.2.1) (Binary73.F4T1.weightAt 2 q.2.1.2.2 r.2.2) s
  else Binary73.E8T0.eeFails box r.2.1 r.2.2
    (Binary73.F4T1.weightAt 2 q.2.1.2.2 r.2.1) (Binary73.F4T1.weightAt 2 q.2.1.2.2 r.2.2) s

def Certified (q : Binary73.F2E2.Key) (box : Binary73.F4T1.Box) : Prop :=
  ∀ s : Fin 7, ∃ route : Route, test q box s route = true

def Pass (q : Binary73.F2E2.Key) : Prop :=
  (∃ u : Fin 8, Binary73.F2E2.boxFor q u = []) ∨
    (∃ lines : Binary73.E8T0.Lines, (∀ u, Binary73.F2E2.boxFor q u = [lines u]) ∧ Binary73.E8T0.profileOK lines = true) ∧
      Certified q (Binary73.F2E2.boxFor q)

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
  · have safe := Binary73.F3T2.no_fail heavy p W ext hb s hs (2,route.2.2) (show (2 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe bad
  · obtain ⟨nz,hpair⟩ := Bool.and_eq_true_iff.mp bad
    exact Binary73.F1E5.pair_sound heavy p W ext hb s hs route.2.1 route.2.2 (of_decide_eq_true nz) hpair
  · have safe := Binary73.E8T0.no_ee_fail heavy p W ext hb s hs route.2.1 route.2.2
    rw [W.readW,W.readW] at safe
    exact safe bad

theorem profile_of_frame {x : Binary73.F3Refine93.Rows} {a b c : Fin 256}
    (hb : Binary73.F4T1.Holds (Binary73.F2E2.boxFor (Binary73.F2E2.readKey a b c x)) (Binary73.F3T4.rewrap x))
    (cert : Binary73.E8T0.Pass (Binary73.F2E2.readKey a b c x)) :
    Binary73.E8T0.profileOK (Binary73.F4T1.linesOf (Binary73.F3T4.rewrap x)) = true := by
  rcases cert with ⟨u,empty⟩|⟨⟨lines,rows,ok⟩,_⟩
  · have mem := hb u
    rw [empty] at mem
    simp at mem
  · have eq : Binary73.F4T1.linesOf (Binary73.F3T4.rewrap x) = lines := by
      funext u
      have mem := hb u
      rw [rows u] at mem
      exact List.mem_singleton.mp mem
    rw [eq]
    exact ok

theorem reject_frame (heavy : Binary73.Heavy71) (p : Binary73.Trunk51.Parent C U)
    {x : Binary73.F3Refine93.Rows} {a b c : Fin 256} (W : Binary73.F4T1.Frame pos ch (Binary73.F3T4.rewrap x)) (ext : Binary73.F3T3.Exterior W)
    (hb : Binary73.F4T1.Holds (Binary73.F2E2.boxFor (Binary73.F2E2.readKey a b c x)) (Binary73.F3T4.rewrap x))
    (cert : Pass (Binary73.F2E2.readKey a b c x)) : False := by
  rcases cert with ⟨u,empty⟩|⟨_,roots⟩
  · have mem := hb u
    rw [empty] at mem
    simp at mem
  · exact impossible heavy p W ext hb roots


end

#check Binary73.E8T0.Route
#check Binary73.E8T0.test
#check Binary73.E8T0.Certified
#check Binary73.E8T0.Pass
#check Binary73.E8T0.impossible
#check Binary73.E8T0.profile_of_frame
#check Binary73.E8T0.reject_frame

#print axioms Binary73.E8T0.Route
#print axioms Binary73.E8T0.test
#print axioms Binary73.E8T0.Certified
#print axioms Binary73.E8T0.Pass
#print axioms Binary73.E8T0.impossible
#print axioms Binary73.E8T0.profile_of_frame
#print axioms Binary73.E8T0.reject_frame

end Binary73.E8T0
