import Binary73.RawEightT49
namespace Binary73
open BinaryBasics Binary58 CodeArithmetic

/-- A chart for the eight T fibres. The first four generators span the specified U.
    The 73 positions retain their physical order and the phase multisets retain multiplicity. -/
structure EightTFrame (C : BinaryCode 73) (U : Submodule F C) where
  rows : Word 7 →ₗ[F] C
  independent : Function.Injective rows
  firstFour : Submodule.span F (Set.range (fun i : Fin 4 => rows (bits (2^i.val)))) = U
  vInK : rows (bits 1) ∈ Intrinsic.radical U
  eInD : ∀ k : Intrinsic.radical U, dot (rows (bits 32)).val k.val.val = 0
  oddTypes : EightT.AllT rows

theorem no_cell_with_eightTFrame {C : BinaryCode 73} {U : Submodule F C}
    (cell : Intrinsic.Cell C U 34) : ¬ Nonempty (EightTFrame C U) := by
  rintro ⟨h⟩
  exact EightT.no_parent_allT h.rows h.independent h.vInK h.eInD h.oddTypes cell.distance

#check Binary73.no_cell_with_eightTFrame
#print axioms Binary73.no_cell_with_eightTFrame
end Binary73
