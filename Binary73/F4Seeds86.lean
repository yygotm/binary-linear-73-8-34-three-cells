import Binary73.F4Scale86
import Binary73.F4Initial84
import Binary73.F4Batch85A
import Binary73.F4Batch85B
import Binary73.F4Batch85C
import Binary73.F4Batch85D

namespace Binary73.F4Seeds86
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Blocks84 F4Gate86 F4Scale86

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- Only the five already checked addresses. Indices, not mask values. -/
def oldRows : List (Fin 140) := [0,1,2,134,139]

def oldBC (r : Fin 140) : Fin 32 × Fin 32 :=
  if r = 0 then (29,0) else if r = 1 then (1,1) else if r = 2 then (3,3)
  else if r = 134 then (0,2) else (30,30)

theorem old_clear {r : Fin 140} (hr : r ∈ oldRows) :
    Clear ⟨r,(oldBC r).1,(oldBC r).2⟩ := by
  simp only [oldRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact F4Initial84.part_clear F4Initial84.site F4Initial84.site_mem
  · exact F4Batch85A.part_clear F4Batch85A.site F4Batch85A.site_mem
  · exact F4Batch85B.part_clear F4Batch85B.site F4Batch85B.site_mem
  · exact F4Batch85C.part_clear F4Batch85C.site F4Batch85C.site_mem
  · exact F4Batch85D.part_clear F4Batch85D.site F4Batch85D.site_mem

/-- One old mask pair per row whose representative is an old row. -/
def seeded (g : Fin 140 → Gate) : List (Fin 140) :=
  (passing g).filter fun r => decide (leader r ∈ oldRows)

theorem seeded_clear {r : Fin 140} (hr : r ∈ seeded actual) :
    Clear ⟨r,(oldBC (leader r)).1,(oldBC (leader r)).2⟩ := by
  unfold seeded at hr
  obtain ⟨hp,hs⟩ := List.mem_filter.mp hr
  have eq := (represent r ((passing_iff r).mp hp)).2
  have hm : leader r ∈ oldRows := of_decide_eq_true hs
  exact (clear_same eq (oldBC (leader r)).1 (oldBC (leader r)).2).mpr (old_clear hm)

theorem old_separate :
    oldRows.Nodup ∧ oldRows.length = 5 ∧
    (∀ r : Fin 140, r ∈ oldRows →
      r ∈ reps ∧ leader r = r ∧ r ∈ seeded actual ∧ r ∉ missing actual) ∧
    (∀ r : Fin 140, r ∈ seeded actual → r ∉ missing actual) := by
  rw [actual_table]
  decide +kernel

theorem seeded_exact : seeded actual =
    [0,1,2,4,5,6,12,13,14,118,119,122,123,126,127,130,131,134,135,138,139] := by
  rw [actual_table]
  decide +kernel

/-- The missing rows contribute all pairs. Each seeded row contributes just
    one pair. The last count concerns representative obligations only. -/
theorem totals :
    (seeded actual).Nodup ∧ (seeded actual).length = 21 ∧
    (seeded actual).length - oldRows.length = 16 ∧
    (missing actual).length * 32 * 32 + (seeded actual).length = 45077 ∧
    (passing actual).length * 32 * 32 - (seeded actual).length = 98283 ∧
    reps.length * 32 * 32 - oldRows.length = 38907 := by
  rw [actual_table]
  decide +kernel

/-- Explicit remaining premise. No assumption on any rejected row or any
    previously proved position. -/
def Remaining : Prop :=
  ∀ r ∈ reps, ∀ b d : Fin 32, (r ∈ oldRows → (b,d) ≠ oldBC r) → Clear ⟨r,b,d⟩

theorem cover_of_remaining (done : Remaining) : Covered := by
  apply cover_reps
  intro r hr b d
  by_cases h : r ∈ oldRows ∧ (b,d) = oldBC r
  · have first : b = (oldBC r).1 := congrArg Prod.fst h.2
    have second : d = (oldBC r).2 := congrArg Prod.snd h.2
    rw [first, second]
    exact old_clear h.1
  · exact done r hr b d (fun old eq => h ⟨old,eq⟩)

variable {C : BinaryCode 73} {U : Submodule F C}

/-- Conditional form, assuming the 38907 representative cases (`Remaining`). They are proved in F4Close88 (`remaining`). -/
theorem excludes_if_remaining (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) (done : Remaining) :
    ¬ AtLeaf pos 4 1 3 ∧ ¬ AtLeaf pos 4 0 4 :=
  excludes_of_cover heavy cell pos (cover_of_remaining done)

#check old_clear
#check seeded_clear
#check old_separate
#check seeded_exact
#check totals
#check cover_of_remaining
#check excludes_if_remaining
#print axioms old_clear
#print axioms seeded_clear
#print axioms old_separate
#print axioms seeded_exact
#print axioms totals
#print axioms cover_of_remaining
#print axioms excludes_if_remaining

end Binary73.F4Seeds86
