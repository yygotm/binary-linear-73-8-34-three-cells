import Binary73.F3Cover98
import Binary73.F3Proof98A
import Binary73.F3Proof98B
import Binary73.F3Proof98C
import Binary73.F3Proof98D
import Binary73.F3Proof98E

namespace Binary73.F3T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3T4 (Entry realEntry makeFrame)
open F3T3 (actual_exterior)
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem all_roots (q : Entry) (h : q ∈ survivors) (s : Fin 7) :
    ∃ w : Option Label, testRoot q s w = true := by
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem excludes_leaf350 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 3 5 0 := by
  intro leaf
  obtain ⟨ch,fam,pts,P,v,h,o,M,idx,bD,ρ,γ,σ,c,br,_,keep⟩ :=
    coverage350 heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  exact reject_frame heavy p c keep (makeFrame p br c) (actual_exterior p br c)
    (all_roots (realEntry c) keep.listed)


#check all_roots
#check excludes_leaf350
#print axioms all_roots
#print axioms excludes_leaf350

end Binary73.F3T0
