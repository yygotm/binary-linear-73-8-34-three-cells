import Binary73.F3Trace98
import Binary73.F3Band98A
import Binary73.F3Band98B
import Binary73.F3Band98C
import Binary73.F3Band98D
import Binary73.F3Band98E

namespace Binary73.F3T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Std93 F3Bridge93 F3Rows93 F3TypeOptions93
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem checked : All350 := by
  intro r
  have hr := List.mem_finRange r
  have eq : List.finRange 20 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] := by decide
  rw [eq] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19

open scoped Classical
noncomputable section

theorem coverage350 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) (leaf : AtLeaf pos 3 5 0) :
    ∃ (ch : Chart C U) (fam : Family pos ch) (pts : Fin 8 → Word 4) (P : Placement pts)
      (v h o : Label) (M : Word 4 ≃ₗ[F] Word 4) (idx : Fin 8 ≃ Fin 8)
      (bD : Word 3 ≃ₗ[F] D U pos.Q) (ρ γ σ : D U pos.Q →ₗ[F] Word 4)
      (c : OptionRows fam P v h o M idx bD ρ γ σ),
      Bridge pos ch P v h o M ∧ Matches pos ch P v h o M ∧ Retained c := by
  obtain ⟨ch,fam,_,ne,nt,pts,_,_,_,P,_,_,_,rows⟩ := options_of_leaf heavy cell pos leaf
  obtain ⟨v,_,_,_,_,_,_,_,_,_,h,_,o,_,_,_,_,_,M,br,mt,idx,bD,ρ,γ,σ,c⟩ := rows
  exact ⟨ch,fam,pts,P,v,h,o,M,idx,bD,ρ,γ,σ,c,br,mt,retain checked c mt ne nt⟩

#check checked
#check coverage350
#print axioms checked
#print axioms coverage350

end
end Binary73.F3T0
