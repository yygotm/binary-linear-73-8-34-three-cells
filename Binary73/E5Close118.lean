import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Chart51
import Binary73.E5Book118
import Binary73.E5Chart118
import Binary73.E5Rows118
import Binary73.E5Shared118
import Binary73.E5Check118
import Binary73.E5Test118
import Binary73.F1Tables113
import Binary73.F2Check101
import Binary73.F2Frame101
import Binary73.E5KeysA118
import Binary73.E5KeysB118
import Binary73.E5KeysC118
import Binary73.E5KeysD118
import Binary73.E5ScanA118
import Binary73.E5ScanB118
import Binary73.E5ScanC118
import Binary73.E5ScanD118
import Binary73.E5ScanE118
import Binary73.E5ScanF118
import Binary73.E5ScanG118
import Binary73.E5ScanH118
import Binary73.E5RootA118
import Binary73.E5RootB118
import Binary73.E5RootC118
import Binary73.E5RootD118
import Binary73.E5RootE118
import Binary73.E5RootF118
import Binary73.E5RootG118
import Binary73.E5RootH118
import Binary73.E5RootI118
import Binary73.E5RootJ118
import Binary73.E5RootK118
import Binary73.E5RootL118
import Binary73.E5RootM118
import Binary73.E5RootN118
import Binary73.E5RootO118
import Binary73.E5RootP118
import Binary73.E5RootQ118
import Binary73.E5RootR118
import Binary73.E5RootS118
import Binary73.E5RootT118

namespace Binary73.E5T3
set_option maxHeartbeats 23000000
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

theorem all_roots (q : Binary73.F2E2.Key) (hq : q ∈ survivors) : Binary73.E5T3.Pass q := by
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

theorem excludes_leaf053 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) : ¬ Binary73.Trunk51.AtLeaf pos 0 5 3 := by
  intro leaf
  obtain ⟨ch,fam,s,h,w,G,idx,b,σ,picks,shape,st,_,_,bf,be,sk,data⟩ :=
    Binary73.E5T3.coverage053 heavy cell pos leaf
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  have frameData : Binary73.F2E2.Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  exact Binary73.E5T3.reject_frame heavy p (Binary73.F2E2.makeFrame p frameData)
    (Binary73.F2E2.actual_exterior p frameData)
    (Binary73.E5T3.actual_holds data) (Binary73.E5T3.actual_split data)
    (Binary73.E5T3.all_roots _ (Binary73.E5T3.listed shape data Binary73.E5T3.checked))

end

#check Binary73.E5T3.checked
#check Binary73.E5T3.all_roots
#check Binary73.E5T3.excludes_leaf053

#print axioms Binary73.E5T3.checked
#print axioms Binary73.E5T3.all_roots
#print axioms Binary73.E5T3.excludes_leaf053

end Binary73.E5T3
