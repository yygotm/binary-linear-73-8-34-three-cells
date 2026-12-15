import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Chart50
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.PairMoment51
import Binary73.F2Chart100
import Binary73.F2Gauge100
import Binary73.F2Rows100
import Binary73.F2Cover100
import Binary73.F2Rows101
import Binary73.F2Frame101
import Binary73.F2Rows102
import Binary73.F2Chart103
import Binary73.F3Phase93
import Binary73.F3Point93
import Binary73.F3Transport93
import Binary73.F3Diff93
import Binary73.F3Columns93
import Binary73.F3Refine93
import Binary73.F4Bridge68
import Binary73.Profile52
import Binary73.F4Frame89
import Binary73.E5Chart118
import Binary73.E5Rows118
import Binary73.E6Chart119

namespace Binary73.E6T2
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C} {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}
theorem coverage062 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) (leaf : Binary73.Trunk51.AtLeaf pos 0 6 2) :
    ∃ (ch : Binary73.Trunk51.Chart C U) (fam : Binary73.Trunk51.Family pos ch) (s : Fin 8)
      (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8)
      (b : BinaryBasics.Word 3 ≃ₗ[CodeArithmetic.F] Binary73.Leaf50.D U pos.Q) (σ : Binary73.Leaf50.D U pos.Q →ₗ[CodeArithmetic.F] BinaryBasics.Word 4) (picks : Binary73.F3Refine93.Picks),
      Binary73.F2E6.Shape s ∧ Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      (∀ t, fam.tag (idx t) = Binary73.E5T3.pattern 0 s s t) ∧
      b (Binary73.bits 1) = Binary73.F3Point93.fDir pos ∧ b (Binary73.bits 2) = Binary73.F3Point93.eDir pos ∧ (∀ z, σ z ∈ Binary73.F4Bridge68.oldK ch) ∧
      Binary73.E5T3.Joint 0 s s (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos)) (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos))
        (Binary73.F3Diff93.rowMask fam idx σ (b (Binary73.bits 4))) (Binary73.F2E1.realRows (pos := pos) ch G b σ) picks := by
  obtain ⟨ch,fam,noneF,_,two⟩ := leaf
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨s,G,idx,shape,st,dual,tags⟩ := Binary73.E6T2.charts p fam noneF two
  obtain ⟨_,b,bf,be⟩ := Binary73.F3Transport93.direction_basis cell pos
  obtain ⟨σ,sk,ma,mb,mc⟩ := Binary73.F2E1.gauge_three p fam st bf be dual
  obtain ⟨picks,hp⟩ := Binary73.F2E1.picks_exist heavy cell pos st b σ
  obtain ⟨hf,he⟩ := Binary73.E5T3.distinguished p fam st dual sk tags ma mb
  have data : Binary73.F2E2.Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  let W := Binary73.F2E2.makeFrame p data
  have cap : Binary73.F2E3.passes (Binary73.F2E2.packed (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos))
      (Binary73.F2E1.realRows (pos := pos) ch G b σ 1)) = true := by
    apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    have hwt : (Binary58.wt (W.word (2,i)).val : ℤ) ≤ 58 := by
      exact_mod_cast Binary73.Coincident52.weight_cap heavy p (Binary73.Trunk51.full_parent p pos.e pos.eight) (W.word (2,i))
    rw [W.readW] at hwt
    exact hwt
  refine ⟨ch,fam,s,G,idx,b,σ,picks,shape,st,dual,tags,bf,be,sk,⟨?_,?_,mc,
    Binary73.F2E1.five_pools p fam st dual sk bf be,hp⟩⟩
  · change (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos), List.ofFn (Binary73.F3Columns93.physicalCount ch G σ (b (Binary73.bits 1))), List.ofFn (Binary73.F3Transport93.readNat ch G σ (b (Binary73.bits 1)))) ∈ Binary73.E5T3.fList
    rw [bf]
    exact hf
  · refine List.mem_filter.mpr ⟨?_,cap⟩
    change (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos), List.ofFn (Binary73.F3Columns93.physicalCount ch G σ (b (Binary73.bits 2))), List.ofFn (Binary73.F3Transport93.readNat ch G σ (b (Binary73.bits 2)))) ∈ Binary73.F2E2.signatures 20 (-1) (Binary73.E5T3.signsE 0 s s)
    rw [be]
    exact he

end

#check Binary73.E6T2.coverage062

#print axioms Binary73.E6T2.coverage062

end Binary73.E6T2
