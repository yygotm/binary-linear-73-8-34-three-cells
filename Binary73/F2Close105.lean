import Binary73.F2Join123_105
import Binary73.F2Join124_105
import Binary73.F2Join125_105
import Binary73.F2Join213_105
import Binary73.F2Join214_105
import Binary73.F2Join215_105
import Binary73.F2Join246_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51

theorem checked (r s w : Fin 8) (shape : Binary73.F2E2.Shape r s w) :
    ∃ keys : List Binary73.F2E2.Key, Checked keys r s w ∧ ∀ q ∈ keys, Pass q := by
  rcases shape with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨keys123,clear123,rootsFor123⟩
  · exact ⟨keys124,clear124,rootsFor124⟩
  · exact ⟨keys125,clear125,rootsFor125⟩
  · exact ⟨keys213,clear213,rootsFor213⟩
  · exact ⟨keys214,clear214,rootsFor214⟩
  · exact ⟨keys215,clear215,rootsFor215⟩
  · exact ⟨keys246,clear246,rootsFor246⟩

theorem excludes_leaf242 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    ¬ AtLeaf pos 2 4 2 := by
  intro leaf
  obtain ⟨ch,fam,r,s,w,G,idx,b,σ,picks,shape,st,_,_,bf,be,sk,data⟩ :=
    coverage242 heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  have frameData : Binary73.F2E2.Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  obtain ⟨keys,ok,allRoots⟩ := checked r s w shape
  have keep := retained data ok
  exact reject_frame heavy p (Binary73.F2E2.makeFrame p frameData)
    (Binary73.F2E2.actual_exterior p frameData) keep.2.1 keep.2.2 (allRoots _ keep.1)

#check checked
#check excludes_leaf242
#print axioms checked
#print axioms excludes_leaf242

end Binary73.F2E4
