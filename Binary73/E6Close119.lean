import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Chart51
import Binary73.E6Rows119
import Binary73.E5Shared118
import Binary73.E6Check119
import Binary73.E6Test119
import Binary73.E6Join119
import Binary73.F1Tables113
import Binary73.F2Check101
import Binary73.F2Frame101
import Binary73.E6KeysA119
import Binary73.E6KeysB119
import Binary73.E6KeysC119
import Binary73.E6KeysD119
import Binary73.E6KeysE119
import Binary73.E6KeysF119
import Binary73.E6KeysG119
import Binary73.E6RootA119
import Binary73.E6RootB119
import Binary73.E6RootC119
import Binary73.E6RootD119
import Binary73.E6RootE119
import Binary73.E6RootF119
import Binary73.E6RootG119
import Binary73.E6RootH119
import Binary73.E6RootI119
import Binary73.E6RootJ119
import Binary73.E6RootK119
import Binary73.E6RootL119
import Binary73.E6RootM119
import Binary73.E6RootN119
import Binary73.E6RootO119
import Binary73.E6RootP119
import Binary73.E6RootQ119
import Binary73.E6RootR119
import Binary73.E6RootS119
import Binary73.E6RootT119
import Binary73.E6RootU119
import Binary73.E6RootV119
import Binary73.E6RootW119
import Binary73.E6RootX119
import Binary73.E6RootY119
import Binary73.E6RootZ119
import Binary73.E6RootAA119
import Binary73.E6RootAB119
import Binary73.E6RootAC119
import Binary73.E6RootAD119
import Binary73.E6RootAE119
import Binary73.E6RootAF119
import Binary73.E6RootAG119
import Binary73.E6RootAH119
import Binary73.E6RootAI119
import Binary73.E6RootAJ119
import Binary73.E6RootAK119
import Binary73.E6RootAL119
import Binary73.E6RootAM119
import Binary73.E6RootAN119
import Binary73.E6RootAO119
import Binary73.E6RootAP119
import Binary73.E6RootAQ119

namespace Binary73.E6T2
set_option maxHeartbeats 30000000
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

theorem all_roots (q : Binary73.F2E2.Key) (hq : q ∈ survivors) : Binary73.E6T2.Pass q := by
  unfold survivors at hq
  obtain ⟨chunk,mem,member⟩ := List.mem_flatten.mp hq
  simp only [stores,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact pass20 q member
  · exact pass21 q member
  · exact pass22 q member
  · exact pass23 q member
  · exact pass24 q member
  · exact pass25 q member
  · exact pass26 q member
  · exact pass27 q member
  · exact pass28 q member
  · exact pass29 q member
  · exact pass30 q member
  · exact pass31 q member
  · exact pass32 q member
  · exact pass33 q member
  · exact pass34 q member
  · exact pass35 q member
  · exact pass36 q member
  · exact pass37 q member
  · exact pass38 q member
  · exact pass39 q member
  · exact pass40 q member
  · exact pass41 q member
  · exact pass42 q member

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem excludes_leaf062 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) : ¬ Binary73.Trunk51.AtLeaf pos 0 6 2 := by
  intro leaf
  obtain ⟨ch,fam,s,G,idx,b,σ,picks,shape,st,_,_,bf,be,sk,data⟩ :=
    Binary73.E6T2.coverage062 heavy cell pos leaf
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  have frameData : Binary73.F2E2.Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  exact Binary73.E6T2.reject_frame heavy p (Binary73.F2E2.makeFrame p frameData)
    (Binary73.F2E2.actual_exterior p frameData)
    (Binary73.E5T3.actual_holds data) (Binary73.E5T3.actual_split data)
    (Binary73.E6T2.all_roots _ (Binary73.E6T2.listed shape data Binary73.E6T2.checked))

end

#check Binary73.E6T2.checked
#check Binary73.E6T2.all_roots
#check Binary73.E6T2.excludes_leaf062

#print axioms Binary73.E6T2.checked
#print axioms Binary73.E6T2.all_roots
#print axioms Binary73.E6T2.excludes_leaf062

end Binary73.E6T2
