import BinaryBasics.Basic
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Position51
import Binary73.Coverage51
import Binary73.Finish53
import Binary73.Coincident51
import Binary73.E1Row108
import Binary73.E2Row109
import Binary73.E3Row110
import Binary73.E4Row112
import Binary73.E5Close118
import Binary73.E6Close119
import Binary73.E7Close120
import Binary73.E8Close121
import Binary73.F1Close113
import Binary73.F1Close114
import Binary73.F1Close115
import Binary73.F1Close116
import Binary73.F1Close117
import Binary73.F1E2Row111
import Binary73.F1Row106
import Binary73.F1Row107
import Binary73.F2Close100
import Binary73.F2Close101
import Binary73.F2Close102
import Binary73.F2Close103
import Binary73.F2Close104
import Binary73.F2Close105
import Binary73.F2Hand99
import Binary73.F3Close93
import Binary73.F3Close94
import Binary73.F3Close95
import Binary73.F3Close96
import Binary73.F3Close97
import Binary73.F3Close98
import Binary73.F4Close88
import Binary73.F4Close89
import Binary73.F4Close91
import Binary73.F4Close92
import Binary73.F6Excl58
import Binary73.Leaf62056
import Binary73.Leaf80054

namespace Binary73.TypeACell
set_option maxHeartbeats 2000000

/-- The key stores (F,T). The number of E sites is determined by the total eight. -/
def keys : List (Fin 9 × Fin 9) :=
  [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (4,0), (4,1), (4,2), (4,3), (4,4), (6,0), (6,1), (6,2), (8,0)]

theorem key_mem (k : Fin 9 × Fin 9) (hk : k ∈ Binary73.Trunk51.allowed) :
    k ∈ Binary73.TypeACell.keys := by
  have all : ∀ j : Fin 9 × Fin 9,
      (Bool.not (decide (j ∈ Binary73.Trunk51.allowed)) || decide (j ∈ Binary73.TypeACell.keys)) = true := by
    decide +kernel
  have test := all k
  rw [decide_eq_true hk] at test
  exact of_decide_eq_true test

theorem close_leaf {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) (k : Fin 9 × Fin 9)
    (hk : k ∈ Binary73.Trunk51.allowed)
    (leaf : Binary73.Trunk51.AtLeaf pos k.1.val (8 - k.1.val - k.2.val) k.2.val) :
    False := by
  have h := Binary73.TypeACell.key_mem k hk
  simp only [Binary73.TypeACell.keys, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Binary73.E8T0.excludes_leaf080 heavy cell pos leaf
  · exact Binary73.E7T1.excludes_leaf071 heavy cell pos leaf
  · exact Binary73.E6T2.excludes_leaf062 heavy cell pos leaf
  · exact Binary73.E5T3.excludes_leaf053 heavy cell pos leaf
  · exact Binary73.E4T4.excludes_leaf044 heavy cell pos leaf
  · exact Binary73.E3T5.excludes_leaf035 heavy cell pos leaf
  · exact Binary73.E2T6.excludes_leaf026 heavy cell pos leaf
  · exact Binary73.E1T7.excludes_leaf017 cell pos leaf
  · exact Binary73.Trunk51.leaf008_impossible cell pos leaf
  · exact Binary73.F1E7.excludes_leaf170 heavy cell pos leaf
  · exact Binary73.F1E6.excludes_leaf161 heavy cell pos leaf
  · exact Binary73.F1E5.excludes_leaf152 heavy cell pos leaf
  · exact Binary73.F1E4.excludes_leaf143 heavy cell pos leaf
  · exact Binary73.F1E3.excludes_leaf134 heavy cell pos leaf
  · exact Binary73.F1E2.excludes_leaf125 heavy cell pos leaf
  · exact Binary73.F1E1.excludes_leaf116 heavy cell pos leaf
  · exact Binary73.F1T7.excludes_leaf107 heavy cell pos leaf
  · exact Binary73.F2E6.excludes_leaf260 heavy cell pos leaf
  · exact Binary73.F2E5.excludes_leaf251 heavy cell pos leaf
  · exact Binary73.F2E4.excludes_leaf242 heavy cell pos leaf
  · exact Binary73.F2E3.excludes_leaf233 heavy cell pos leaf
  · exact Binary73.F2E2.excludes_leaf224 heavy cell pos leaf
  · exact Binary73.F2E1.excludes_leaf215 heavy cell pos leaf
  · exact Binary73.F2Hand99.excludes_leaf206 heavy cell pos leaf
  · exact Binary73.F3T0.excludes_leaf350 heavy cell pos leaf
  · exact Binary73.F3T1.excludes_leaf341 heavy cell pos leaf
  · exact Binary73.F3T2.excludes_leaf332 heavy cell pos leaf
  · exact Binary73.F3T3.excludes_leaf323 heavy cell pos leaf
  · exact Binary73.F3T4.excludes_leaf314 heavy cell pos leaf
  · exact Binary73.F3T5.excludes_leaf305 heavy cell pos leaf
  · exact Binary73.F4T0.excludes_leaf440 heavy cell pos leaf
  · exact Binary73.F4T1.excludes_leaf431 heavy cell pos leaf
  · exact Binary73.F4T2.excludes_leaf422 heavy cell pos leaf
  · exact Binary73.F4Close88.excludes_leaf413 heavy cell pos leaf
  · exact Binary73.F4Close88.excludes_leaf404 heavy cell pos leaf
  · exact Binary73.Leaf62056.excludes_leaf620 heavy cell pos leaf
  · exact Binary73.F6Excl58.excludes_leaf611 heavy cell pos leaf
  · exact Binary73.F6Excl58.excludes_leaf602 heavy cell pos leaf
  · exact Binary73.Leaf80054.excludes_leaf800 heavy cell pos leaf

/-- The type A case, with the heavy-word input explicit. -/
theorem excludes_first_cell {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    (heavy : Binary73.Heavy71) (parent : Binary73.Trunk51.Parent C U) : False := by
  obtain ⟨pos, k, sOne, hk, leaf⟩ := Binary73.Coincident52.parent_coverage heavy C U parent
  have cell : Binary73.Intrinsic.Cell C U 34 :=
    Binary73.Trunk51.cell_iff.mpr ⟨parent, sOne⟩
  exact Binary73.TypeACell.close_leaf heavy cell pos k hk leaf

end Binary73.TypeACell

#check Binary73.TypeACell.keys
#check Binary73.TypeACell.key_mem
#check Binary73.TypeACell.close_leaf
#check Binary73.TypeACell.excludes_first_cell
#check Binary73.Trunk51.leaf008_impossible
#check Binary73.Coincident52.parent_coverage
#check Binary73.Trunk51.cell_iff

#print axioms Binary73.TypeACell.keys
#print axioms Binary73.TypeACell.key_mem
#print axioms Binary73.TypeACell.close_leaf
#print axioms Binary73.TypeACell.excludes_first_cell
#print axioms Binary73.Trunk51.leaf008_impossible
#print axioms Binary73.Coincident52.parent_coverage
#print axioms Binary73.Trunk51.cell_iff
