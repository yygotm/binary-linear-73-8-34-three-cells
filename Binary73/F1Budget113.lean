import Binary58.Geometry
import BinaryBasics.Basic
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Position51
import Binary73.PairMoment51
import Binary73.Gauss52
import Binary73.Profile52
import Binary73.Global62056
import Binary73.Pair62056
import Binary73.F4Frame89
import Binary73.F4Bounds89
import Binary73.F3Frame94
import Binary73.F3Refine93
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1Check113

namespace Binary73.F1E7
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- The local sum counts both orders, even for the U part of the section. -/
def testE (q : Binary73.F2E2.Key) : Bool :=
  decide (Binary73.F4T1.weightAt 2 q.2.1.2.2 0 = 58 ∧
    Binary73.F4T1.twiceLocal (Binary73.F2E2.boxFor q) (2,0) = 26)

theorem local0 : testE key0 = true := by decide +kernel
theorem local1 : testE key1 = true := by decide +kernel
theorem local2 : testE key2 = true := by decide +kernel
theorem local3 : testE key3 = true := by decide +kernel
theorem local4 : testE key4 = true := by decide +kernel
theorem local5 : testE key5 = true := by decide +kernel
theorem local6 : testE key6 = true := by decide +kernel
theorem local7 : testE key7 = true := by decide +kernel

theorem all_e (q : Binary73.F2E2.Key) (hq : q ∈ survivors) :
    Binary73.F4T1.weightAt 2 q.2.1.2.2 0 = 58 ∧
    Binary73.F4T1.twiceLocal (Binary73.F2E2.boxFor q) (2,0) = 26 := by
  have ok : testE q = true := by
    simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact local0
    · exact local1
    · exact local2
    · exact local3
    · exact local4
    · exact local5
    · exact local6
    · exact local7
  unfold testE at ok
  exact of_decide_eq_true ok

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C} {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

/-- A word of weight 58 is outside the radical and has qbit different from zero. -/
theorem budget58 (heavy : Binary73.Heavy71) (p : Binary73.Trunk51.Parent C U)
    (pos : Binary73.Trunk51.Position C U) (v : C) (vn : v ≠ 0)
    (hw : (Binary58.wt v.val : ℤ) = 58) : Binary73.Leaf62056.pairPi v ≤ 2 := by
  have hq : Binary73.Trunk51.qbit v.val ≠ 0 := by
    intro h
    have div := (Binary73.Trunk51.qzero p v).mp h
    omega
  have nr : v ∉ Binary73.Coincident52.rad C :=
    fun h => hq (Binary73.Coincident52.qrad p v h)
  have eq := Binary73.Leaf62056.pi_identity heavy p
    (Binary73.Trunk51.full_parent p pos.e pos.eight) v vn
  rw [if_neg nr, if_neg hq, hw] at eq
  have ht := (abs_le.mp (Binary73.Leaf62056.tau_bound v)).2
  have hn := Binary73.Coincident52.budget19 p
  omega

/-- Use the word read at (2,0) in this frame for both estimates. -/
theorem reject_frame (heavy : Binary73.Heavy71) (p : Binary73.Trunk51.Parent C U)
    {x : Binary73.F3Refine93.Rows} {a b c : Fin 256}
    (W : Binary73.F4T1.Frame pos ch (Binary73.F3T4.rewrap x))
    (inside : Binary73.F2E2.readKey a b c x ∈ survivors)
    (holds : Binary73.F4T1.Holds (Binary73.F2E2.boxFor (Binary73.F2E2.readKey a b c x))
      (Binary73.F3T4.rewrap x)) : False := by
  obtain ⟨hw,hlocal⟩ := all_e _ inside
  have nz : W.word (2,0) ≠ 0 := by
    intro h
    have bad : (2 : Fin 8) = 0 := congrArg Prod.fst (W.inj (h.trans W.zero.symm))
    exact (by decide : (2 : Fin 8) ≠ 0) bad
  have weight : (Binary58.wt (W.word (2,0)).val : ℤ) = 58 := by
    rw [W.readW]
    exact hw
  have lower := Binary73.F4T1.twiceLocal_le W holds (2,0) nz
  rw [hlocal] at lower
  have upper := budget58 heavy p pos _ nz weight
  omega

end

#check Binary73.F1E7.testE
#check Binary73.F1E7.local0
#check Binary73.F1E7.local1
#check Binary73.F1E7.local2
#check Binary73.F1E7.local3
#check Binary73.F1E7.local4
#check Binary73.F1E7.local5
#check Binary73.F1E7.local6
#check Binary73.F1E7.local7
#check Binary73.F1E7.all_e
#check Binary73.F1E7.budget58
#check Binary73.F1E7.reject_frame

#print axioms Binary73.F1E7.testE
#print axioms Binary73.F1E7.local0
#print axioms Binary73.F1E7.local1
#print axioms Binary73.F1E7.local2
#print axioms Binary73.F1E7.local3
#print axioms Binary73.F1E7.local4
#print axioms Binary73.F1E7.local5
#print axioms Binary73.F1E7.local6
#print axioms Binary73.F1E7.local7
#print axioms Binary73.F1E7.all_e
#print axioms Binary73.F1E7.budget58
#print axioms Binary73.F1E7.reject_frame

end Binary73.F1E7
