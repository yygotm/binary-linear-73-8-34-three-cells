import Binary73.F3Cover94
import Binary73.F3Roots94

namespace Binary73.F3T4
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

theorem excludes_leaf314 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 3 1 4 := by
  intro leaf
  obtain ⟨ch,fam,pts,P,v,h,o,M,idx,bD,ρ,γ,σ,c,br,_,keep⟩ :=
    coverage314 heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  exact reject_frame heavy p c keep (makeFrame p br c)

#check excludes_leaf314
#print axioms excludes_leaf314

end Binary73.F3T4
