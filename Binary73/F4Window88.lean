import Binary73.F4Heavy88

namespace Binary73.F4Window88
open F4Blocks84 F4Reps87 F4Join87 F4Heavy88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

/-- The representative is fixed. Every b belongs to exactly one window. -/
def windowOf (b : Fin 32) : Fin 8 := ⟨b.val / 4, by omega⟩

theorem bs_spec : ∀ (b : Fin 32) (j : Fin 8), b ∈ bs j ↔ windowOf b = j := by
  decide +kernel

theorem bs_sizes : ∀ j : Fin 8, (bs j).Nodup ∧ (bs j).length = 4 := by
  decide +kernel

def widths (r : Fin 140) : List ℕ :=
  (List.finRange 8).map fun j => (window r j).length

def RowDone (r : Fin 140) : Prop := ∀ j : Fin 8, BlockClear (window r j)

theorem row_of_eight {r : Fin 140}
    (h0 : BlockClear (window r 0))
    (h1 : BlockClear (window r 1))
    (h2 : BlockClear (window r 2))
    (h3 : BlockClear (window r 3))
    (h4 : BlockClear (window r 4))
    (h5 : BlockClear (window r 5))
    (h6 : BlockClear (window r 6))
    (h7 : BlockClear (window r 7)) : RowDone r := by
  intro j
  have all8 : ∀ k : Fin 8, k ∈ ([0,1,2,3,4,5,6,7] : List (Fin 8)) := by decide
  have hj := all8 j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem strip_of_row {r : Fin 140} (done : RowDone r) (b : Fin 32) :
    BlockClear (strip r b) := by
  intro a ha
  apply done (windowOf b) a
  unfold window
  exact List.mem_flatMap.mpr ⟨b,(bs_spec b (windowOf b)).mpr rfl,ha⟩

/-- Window with no e-side calls. -/
theorem light_ok : batchOK (window 8 2) = true := by
  decide +kernel

theorem light_clear : BlockClear (window 8 2) := batch_sound light_ok

#check bs_spec
#check bs_sizes
#check row_of_eight
#check strip_of_row
#check light_ok
#check light_clear
#print axioms bs_spec
#print axioms bs_sizes
#print axioms row_of_eight
#print axioms strip_of_row
#print axioms light_ok
#print axioms light_clear

end Binary73.F4Window88
