import Binary73.F3Cover95
import Binary73.F3Proof95A
import Binary73.F3Proof95B
import Binary73.F3Proof95C
import Binary73.F3Proof95D
import Binary73.F3Proof95E

namespace Binary73.F3T3
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3T4 (Entry realEntry makeFrame)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

theorem all_roots (q : Entry) (h : q ∈ survivors) (s : Fin 7) : testRoot q s = true := by
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact roots_0 s
  · exact roots_1 s
  · exact roots_2 s
  · exact roots_3 s
  · exact roots_4 s
  · exact roots_5 s
  · exact roots_6 s
  · exact roots_7 s
  · exact roots_8 s
  · exact roots_9 s
  · exact roots_10 s
  · exact roots_11 s
  · exact roots_12 s
  · exact roots_13 s
  · exact roots_14 s
  · exact roots_15 s
  · exact roots_16 s
  · exact roots_17 s
  · exact roots_18 s
  · exact roots_19 s
  · exact roots_20 s
  · exact roots_21 s
  · exact roots_22 s
  · exact roots_23 s
  · exact roots_24 s
  · exact roots_25 s
  · exact roots_26 s
  · exact roots_27 s
  · exact roots_28 s
  · exact roots_29 s

theorem excludes_leaf323 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 3 2 3 := by
  intro leaf
  obtain ⟨ch,fam,pts,P,v,h,o,M,idx,bD,ρ,γ,σ,c,br,_,keep⟩ :=
    coverage323 heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  exact reject_frame heavy p c keep (makeFrame p br c) (actual_exterior p br c)
    (all_roots (realEntry c) keep.listed)

#check all_roots
#check excludes_leaf323
#print axioms all_roots
#print axioms excludes_leaf323

end Binary73.F3T3
