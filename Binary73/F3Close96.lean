import Binary73.F3Cover96
import Binary73.F3Proof96A
import Binary73.F3Proof96B
import Binary73.F3Proof96C
import Binary73.F3Proof96D
import Binary73.F3Proof96E
import Binary73.F3Proof96F
import Binary73.F3Proof96G
import Binary73.F3Proof96H
import Binary73.F3Proof96I

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3T4 (Entry realEntry makeFrame)
open F3T3 (actual_exterior)
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem all_roots (q : Entry) (h : q ∈ survivors) (s : Fin 7) :
    ∃ w : Option Label, testRoot q s w = true := by
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pick_0 s,roots_0 s⟩
  · exact ⟨pick_1 s,roots_1 s⟩
  · exact ⟨pick_2 s,roots_2 s⟩
  · exact ⟨pick_3 s,roots_3 s⟩
  · exact ⟨pick_4 s,roots_4 s⟩
  · exact ⟨pick_5 s,roots_5 s⟩
  · exact ⟨pick_6 s,roots_6 s⟩
  · exact ⟨pick_7 s,roots_7 s⟩
  · exact ⟨pick_8 s,roots_8 s⟩
  · exact ⟨pick_9 s,roots_9 s⟩
  · exact ⟨pick_10 s,roots_10 s⟩
  · exact ⟨pick_11 s,roots_11 s⟩
  · exact ⟨pick_12 s,roots_12 s⟩
  · exact ⟨pick_13 s,roots_13 s⟩
  · exact ⟨pick_14 s,roots_14 s⟩
  · exact ⟨pick_15 s,roots_15 s⟩
  · exact ⟨pick_16 s,roots_16 s⟩
  · exact ⟨pick_17 s,roots_17 s⟩
  · exact ⟨pick_18 s,roots_18 s⟩
  · exact ⟨pick_19 s,roots_19 s⟩
  · exact ⟨pick_20 s,roots_20 s⟩
  · exact ⟨pick_21 s,roots_21 s⟩
  · exact ⟨pick_22 s,roots_22 s⟩
  · exact ⟨pick_23 s,roots_23 s⟩
  · exact ⟨pick_24 s,roots_24 s⟩
  · exact ⟨pick_25 s,roots_25 s⟩
  · exact ⟨pick_26 s,roots_26 s⟩
  · exact ⟨pick_27 s,roots_27 s⟩
  · exact ⟨pick_28 s,roots_28 s⟩
  · exact ⟨pick_29 s,roots_29 s⟩
  · exact ⟨pick_30 s,roots_30 s⟩
  · exact ⟨pick_31 s,roots_31 s⟩
  · exact ⟨pick_32 s,roots_32 s⟩
  · exact ⟨pick_33 s,roots_33 s⟩
  · exact ⟨pick_34 s,roots_34 s⟩
  · exact ⟨pick_35 s,roots_35 s⟩
  · exact ⟨pick_36 s,roots_36 s⟩
  · exact ⟨pick_37 s,roots_37 s⟩
  · exact ⟨pick_38 s,roots_38 s⟩
  · exact ⟨pick_39 s,roots_39 s⟩
  · exact ⟨pick_40 s,roots_40 s⟩
  · exact ⟨pick_41 s,roots_41 s⟩
  · exact ⟨pick_42 s,roots_42 s⟩
  · exact ⟨pick_43 s,roots_43 s⟩
  · exact ⟨pick_44 s,roots_44 s⟩
  · exact ⟨pick_45 s,roots_45 s⟩
  · exact ⟨pick_46 s,roots_46 s⟩
  · exact ⟨pick_47 s,roots_47 s⟩
  · exact ⟨pick_48 s,roots_48 s⟩
  · exact ⟨pick_49 s,roots_49 s⟩
  · exact ⟨pick_50 s,roots_50 s⟩
  · exact ⟨pick_51 s,roots_51 s⟩
  · exact ⟨pick_52 s,roots_52 s⟩
  · exact ⟨pick_53 s,roots_53 s⟩

theorem excludes_leaf332 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 3 3 2 := by
  intro leaf
  obtain ⟨ch,fam,pts,P,v,h,o,M,idx,bD,ρ,γ,σ,c,br,_,keep⟩ :=
    coverage332 heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  exact reject_frame heavy p c keep (makeFrame p br c) (actual_exterior p br c)
    (all_roots (realEntry c) keep.listed)


#check all_roots
#check excludes_leaf332
#print axioms all_roots
#print axioms excludes_leaf332

end Binary73.F3T2
