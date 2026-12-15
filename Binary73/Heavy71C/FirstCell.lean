import Binary73.TypeACell
import Binary73.Heavy71C.Main







namespace Binary73.Heavy71C

theorem first_cell_unconditional {C : BinaryBasics.BinaryCode 73}
    {U : Submodule CodeArithmetic.F C} (parent : Binary73.Trunk51.Parent C U) : False :=
  Binary73.TypeACell.excludes_first_cell heavy71_proved parent

end Binary73.Heavy71C

#check @Binary73.Heavy71C.first_cell_unconditional
#print axioms Binary73.Heavy71C.first_cell_unconditional
#print axioms Binary73.Heavy71C.heavy71_proved
