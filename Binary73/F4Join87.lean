import Binary73.F4Initial87A
import Binary73.F4Initial87B
import Binary73.F4Initial87C
import Binary73.F4Initial87D

namespace Binary73.F4Join87
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Blocks84 F4Gate86 F4Scale86 F4Seeds86 F4Reps87

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def initialPairs : List (Fin 140 × Fin 32) := [(3,26),(9,5),(24,26),(27,29)]
def initialDs : List (Fin 32) := [0,1,2,3]

theorem audit :
    initialPairs.Nodup ∧ initialDs.Nodup ∧
    (∀ p ∈ initialPairs, p.1 ∈ reps ∧ p.1 ∉ oldRows) ∧
    initialPairs.length * initialDs.length = 16 ∧
    reps.length * 32 * 32 - oldRows.length - initialPairs.length * initialDs.length = 38891 := by
  decide +kernel

theorem initial_clear (p : Fin 140 × Fin 32) (hp : p ∈ initialPairs)
    (d : Fin 32) (hd : d ∈ initialDs) : Clear ⟨p.1,p.2,d⟩ := by
  simp only [initialPairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact F4Initial87A.four d hd
  · exact F4Initial87B.four d hd
  · exact F4Initial87C.four d hd
  · exact F4Initial87D.four d hd

/-- A strip is a single representative and B, with old and `initial` sites
    removed. Other strips are not tested here. -/
def pendingD (r : Fin 140) (b : Fin 32) : List (Fin 32) :=
  (List.finRange 32).filter fun d =>
    decide (¬ (r ∈ oldRows ∧ (b,d) = oldBC r) ∧
            ¬ ((r,b) ∈ initialPairs ∧ d ∈ initialDs))

def strip (r : Fin 140) (b : Fin 32) : List Address := tile r [b] (pendingD r b)

def AfterInitial : Prop := ∀ r ∈ reps, ∀ b : Fin 32, BlockClear (strip r b)

theorem remaining_of_strips (done : AfterInitial) : Remaining := by
  intro r hr b d fresh
  by_cases h : (r,b) ∈ initialPairs ∧ d ∈ initialDs
  · exact initial_clear (r,b) h.1 d h.2
  · have keep : d ∈ pendingD r b := by
      unfold pendingD
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true
        ⟨fun old => fresh old.1 old.2,h⟩⟩
    exact done r hr b ⟨r,b,d⟩
      (in_tile ⟨r,b,d⟩ (bs := [b]) (ds := pendingD r b) List.mem_cons_self keep)

theorem remaining_of_checks
    (checked : ∀ r ∈ reps, ∀ b : Fin 32, batchOK (strip r b) = true) : Remaining :=
  remaining_of_strips (fun r hr b => batch_sound (checked r hr b))

variable {C : BinaryCode 73} {U : Submodule F C}

theorem conditional_result (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) (done : AfterInitial) :
    ¬ AtLeaf pos 4 1 3 ∧ ¬ AtLeaf pos 4 0 4 :=
  excludes_if_remaining heavy cell pos (remaining_of_strips done)

#check audit
#check initial_clear
#check remaining_of_strips
#check remaining_of_checks
#check conditional_result
#print axioms audit
#print axioms initial_clear
#print axioms remaining_of_strips
#print axioms remaining_of_checks
#print axioms conditional_result

end Binary73.F4Join87
