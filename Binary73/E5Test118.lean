import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Position51
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F3Cut96
import Binary73.F3Frame94
import Binary73.F3Refine93
import Binary73.F3Inner95
import Binary73.F4Frame89
import Binary73.F4Rad89
import Binary73.F4Bounds89

namespace Binary73.E5T3
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- One e offset per key, uniform over every radical shape. -/
def Direct (q : Binary73.F2E2.Key) (i : Fin 16) : Prop :=
  ∀ s : Fin 7, Binary73.F3T2.fails (Binary73.F2E2.boxFor q) (2,i) 58 s = true

def Split (q : Binary73.F2E2.Key) (i : Fin 16) : Prop :=
  ∀ s : Fin 7, (Binary73.F2E6.choices q).all (fun ns =>
    Binary73.F3T2.fails (Binary73.F2E6.pinned q ns) (2,i) 58 s) = true

def Pass (q : Binary73.F2E2.Key) : Prop :=
  ∃ i : Fin 16, Binary73.F4T1.weightAt 2 q.2.1.2.2 i = 58 ∧ (Direct q i ∨ Split q i)

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem reject_frame (heavy : Binary73.Heavy71) (p : Binary73.Trunk51.Parent C U)
    {x : Binary73.F3Refine93.Rows} {a b c : Fin 256}
    (W : Binary73.F4T1.Frame pos ch (Binary73.F3T4.rewrap x))
    (ext : Binary73.F3T3.Exterior W)
    (hb : Binary73.F4T1.Holds (Binary73.F2E2.boxFor (Binary73.F2E2.readKey a b c x))
      (Binary73.F3T4.rewrap x))
    (hp : ∃ ns ∈ Binary73.F2E6.choices (Binary73.F2E2.readKey a b c x),
      Binary73.F4T1.Holds (Binary73.F2E6.pinned (Binary73.F2E2.readKey a b c x) ns)
        (Binary73.F3T4.rewrap x))
    (cert : Pass (Binary73.F2E2.readKey a b c x)) : False := by
  obtain ⟨i,hi,proof⟩ := cert
  obtain ⟨s,hs⟩ := Binary73.F4T1.one_shape p W
  have eq : (Binary58.wt (W.word (2,i)).val : ℤ) = 58 := by
    rw [W.readW]
    exact hi
  rcases proof with direct|splitOK
  · have safe := Binary73.F3T2.no_fail heavy p W ext hb s hs (2,i)
      (show (2 : Fin 8) ≠ 0 by decide)
    rw [eq] at safe
    exact safe (direct s)
  · obtain ⟨ns,mem,held⟩ := hp
    have safe := Binary73.F3T2.no_fail heavy p W ext held s hs (2,i)
      (show (2 : Fin 8) ≠ 0 by decide)
    rw [eq] at safe
    exact safe (List.all_eq_true.mp (splitOK s) ns mem)

end

#check Binary73.E5T3.Direct
#check Binary73.E5T3.Split
#check Binary73.E5T3.Pass
#check Binary73.E5T3.reject_frame

#print axioms Binary73.E5T3.Direct
#print axioms Binary73.E5T3.Split
#print axioms Binary73.E5T3.Pass
#print axioms Binary73.E5T3.reject_frame

end Binary73.E5T3
