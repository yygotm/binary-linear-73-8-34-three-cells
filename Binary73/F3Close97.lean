import Binary73.F3Cover97
import Binary73.F3Proof97A
import Binary73.F3Proof97B
import Binary73.F3Proof97C
import Binary73.F3Proof97D
import Binary73.F3Proof97E
import Binary73.F3Proof97F

namespace Binary73.F3T1
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3T4 (Entry realEntry makeFrame)
open F3T3 (actual_exterior)
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem all_roots (q : Entry) (h : q ∈ survivors) :
    ∃ a : Label, Certificate q a := by
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3,roots_0⟩
  · exact ⟨0,roots_1⟩
  · exact ⟨3,roots_2⟩
  · exact ⟨0,roots_3⟩
  · exact ⟨7,roots_4⟩
  · exact ⟨7,roots_5⟩
  · exact ⟨7,roots_6⟩
  · exact ⟨7,roots_7⟩
  · exact ⟨3,roots_8⟩
  · exact ⟨3,roots_9⟩
  · exact ⟨3,roots_10⟩
  · exact ⟨3,roots_11⟩
  · exact ⟨11,roots_12⟩
  · exact ⟨11,roots_13⟩
  · exact ⟨11,roots_14⟩
  · exact ⟨11,roots_15⟩
  · exact ⟨3,roots_16⟩
  · exact ⟨3,roots_17⟩
  · exact ⟨3,roots_18⟩
  · exact ⟨3,roots_19⟩
  · exact ⟨14,roots_20⟩
  · exact ⟨14,roots_21⟩
  · exact ⟨14,roots_22⟩
  · exact ⟨14,roots_23⟩
  · exact ⟨2,roots_24⟩
  · exact ⟨2,roots_25⟩
  · exact ⟨2,roots_26⟩
  · exact ⟨2,roots_27⟩
  · exact ⟨6,roots_28⟩
  · exact ⟨6,roots_29⟩
  · exact ⟨6,roots_30⟩
  · exact ⟨6,roots_31⟩
  · exact ⟨7,roots_32⟩
  · exact ⟨7,roots_33⟩
  · exact ⟨7,roots_34⟩
  · exact ⟨7,roots_35⟩

theorem excludes_leaf341 {C : BinaryCode 73} {U : Submodule F C}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 3 4 1 := by
  intro leaf
  obtain ⟨ch,fam,pts,P,v,h,o,M,idx,bD,ρ,γ,σ,c,br,_,keep⟩ :=
    coverage341 heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  exact reject_frame heavy p c keep (makeFrame p br c) (actual_exterior p br c)
    (all_roots (realEntry c) keep.listed)


#check all_roots
#check excludes_leaf341
#print axioms all_roots
#print axioms excludes_leaf341

end Binary73.F3T1
