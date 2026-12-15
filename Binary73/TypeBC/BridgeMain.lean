import Binary73.TypeBC.BridgeCMain
import Binary73.TypeBC.BridgeB3
import Binary73.TypeBC.CoreProj
import Binary73.TypeBC.Data.B1.Final
import Binary73.TypeBC.Data.B2.Final
import Binary73.TypeBC.Small.B0a.Final
import Binary73.TypeBC.Small.B0b.Final
import Binary73.TypeBC.Small.B3.Final










namespace Binary73.TypeBC.Bridge
open BinaryBasics Binary58 CodeArithmetic Binary73.TypeBC.Model

variable {C : BinaryCode 73} {U : Submodule F C}

theorem excludes_typeB (p : ParentCore C U) (proj : Projective C) (hB : TypeB U) : False := by
  have cap : ∀ x : C, wt x.val ≤ 58 := fun x => weight_cap_proj proj p x
  rcases typeB_std p proj hB with hs | hs | hs | hs | hs
  · obtain ⟨s⟩ := hs
    exact Small.B0a.none _ (valid_of_std s p proj cap)
  · obtain ⟨s⟩ := hs
    exact Small.B0b.none _ (valid_of_std s p proj cap)
  · obtain ⟨s⟩ := hs
    exact Data.B1.none _ (valid_of_std s p proj wt_le73)
  · obtain ⟨s⟩ := hs
    exact Data.B2.none _ (valid_of_std s p proj wt_le73)
  · obtain ⟨s⟩ := hs
    exact Small.B3.none _ (valid_of_std s p proj cap)


theorem excludes_BC_cells (parent : ParentCore C U) (proj : Projective C)
    (kind : TypeB U ∨ TypeC U) : False := by
  rcases kind with hB | hC
  · exact excludes_typeB parent proj hB
  · exact excludes_typeC parent proj hC

end Binary73.TypeBC.Bridge
