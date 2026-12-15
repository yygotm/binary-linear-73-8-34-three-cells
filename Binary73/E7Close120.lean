import BinaryBasics.Basic
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Chart51
import Binary73.F1Tables113
import Binary73.F2Check101
import Binary73.F2Frame101
import Binary73.E5Shared118
import Binary73.E7Rows120
import Binary73.E7Check120
import Binary73.E7Join120
import Binary73.E7One120
import Binary73.E7KeysA120
import Binary73.E7KeysB120
import Binary73.E7KeysC120
import Binary73.E7KeysD120
import Binary73.E7RootA120
import Binary73.E7RootB120
import Binary73.E7RootC120
import Binary73.E7RootD120
import Binary73.E7RootE120
import Binary73.E7RootF120
import Binary73.E7RootG120
import Binary73.E7RootH120
import Binary73.E7RootI120
import Binary73.E7RootJ120
import Binary73.E7RootK120
import Binary73.E7RootL120
import Binary73.E7RootM120
import Binary73.E7RootN120
import Binary73.E7RootO120
import Binary73.E7RootP120
import Binary73.E7RootQ120
import Binary73.E7RootR120
import Binary73.E7RootS120
import Binary73.E7RootT120

namespace Binary73.E7T1
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem checked : Checked := by
  refine assemble_bands ?_
  intro bs mem
  simp only [Binary73.F1E7.bands,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact band0
  · exact band1
  · exact band2
  · exact band3
  · exact band4
  · exact band5
  · exact band6
  · exact band7

theorem all_roots (q : Binary73.F2E2.Key) (hq : q ∈ survivors) : ∃ i, Binary73.E7T1.One q i := by
  unfold survivors at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [stores,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0 q member
  · exact pass1 q member
  · exact pass2 q member
  · exact pass3 q member
  · exact pass4 q member
  · exact pass5 q member
  · exact pass6 q member
  · exact pass7 q member
  · exact pass8 q member
  · exact pass9 q member
  · exact pass10 q member
  · exact pass11 q member
  · exact pass12 q member
  · exact pass13 q member
  · exact pass14 q member
  · exact pass15 q member
  · exact pass16 q member
  · exact pass17 q member
  · exact pass18 q member
  · exact pass19 q member

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem excludes_leaf071 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) : ¬ Binary73.Trunk51.AtLeaf pos 0 7 1 := by
  intro leaf
  obtain ⟨ch,fam,G,idx,b,σ,picks,st,_,_,bf,be,sk,data⟩ :=
    Binary73.E7T1.coverage071 heavy cell pos leaf
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  have frameData : Binary73.F2E2.Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  exact Binary73.E7T1.reject_frame heavy p (Binary73.F2E2.makeFrame p frameData)
    (Binary73.F2E2.actual_exterior p frameData)
    (Binary73.E5T3.actual_holds data)
    (Binary73.E7T1.all_roots _ (Binary73.E7T1.listed data Binary73.E7T1.checked))

end

#check Binary73.E7T1.checked
#check Binary73.E7T1.all_roots
#check Binary73.E7T1.excludes_leaf071

#print axioms Binary73.E7T1.checked
#print axioms Binary73.E7T1.all_roots
#print axioms Binary73.E7T1.excludes_leaf071

end Binary73.E7T1
