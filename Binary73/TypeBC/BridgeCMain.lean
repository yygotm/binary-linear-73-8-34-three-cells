import Binary73.TypeBC.BridgeC2
import Binary73.TypeBC.Data.C1.Final
import Binary73.TypeBC.Data.C2.Final








namespace Binary73.TypeBC.Bridge
open BinaryBasics Binary58 CodeArithmetic Binary73.TypeBC.Model

variable {C : BinaryCode 73} {U : Submodule F C}

theorem wt_le73 (x : C) : wt x.val ≤ 73 := by
  change hammingNorm x.val ≤ 73
  simpa using
    (show hammingNorm x.val ≤ Fintype.card (Fin 73) from hammingNorm_le_card_fintype)

theorem excludes_typeC (p : ParentCore C U) (proj : Projective C) (hC : TypeC U) : False := by
  rcases typeC_std p proj hC with hs | hs
  · obtain ⟨s⟩ := hs
    exact Data.C1.none _ (valid_of_std s p proj wt_le73)
  · obtain ⟨s⟩ := hs
    exact Data.C2.none _ (valid_of_std s p proj wt_le73)

end Binary73.TypeBC.Bridge
