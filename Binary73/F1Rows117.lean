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
import Binary73.F1Book117
import Binary73.F1Pair116
import Binary73.F1Rows116
import Binary73.F1Row107
import Binary73.F2Chart100
import Binary73.F2Gauge100
import Binary73.F2Rows100
import Binary73.F2Cover100
import Binary73.F2Rows101
import Binary73.F2Frame101
import Binary73.F1Chart116
import Binary73.Partition51
import Binary73.Rows51
import Binary73.F2Spectral100
import Binary73.F3OrdinaryPool93
import Binary73.F3Outer93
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

namespace Binary73.F1E6
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

/-- All indices are physical sites, even for repeated labels. -/
theorem budget_conflict (sites : Finset (Fin 73)) (x y z : Fin 73 → Bool) (tx ty : ℤ)
    (hx : (∑ j ∈ sites, if x j = z j then (0:ℤ) else 1) ≤ tx)
    (hy : (∑ j ∈ sites, if y j = z j then (0:ℤ) else 1) ≤ ty)
    (bad : tx + ty < ∑ j ∈ sites, if x j = y j then (0:ℤ) else 1) : False :=
  (not_lt_of_ge (Binary73.F1E5.shared_budget sites x y z tx ty hx hy)) bad

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C} {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem charts (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch)
    (one : Binary73.Trunk51.tally fam.tag .F = 1) (oneT : Binary73.Trunk51.tally fam.tag .T = 1) :
    ∃ (s : Fin 8) (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8),
      Binary73.F2E6.Shape s ∧ Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = Binary73.F1E5.pattern s s t := by
  obtain ⟨i,hF⟩ := Binary73.F1E1.sole fam.tag .F one
  obtain ⟨j,hT⟩ := Binary73.F1E1.sole fam.tag .T oneT
  have ij : i ≠ j := by
    intro eq
    have bad := ((hF i).mpr rfl).symm.trans ((hT i).mpr eq)
    cases bad
  let c := Binary73.F1E6.recipe i j
  have ok : Binary73.F1E6.Law i j c := Binary73.F1E6.book_checked i j ij
  obtain ⟨law,pf,pt⟩ := ok
  have shape : Binary73.F2E6.Shape c.1 := law.1
  obtain ⟨G,st,readG⟩ := Binary73.F2E6.realize p ch law
  obtain ⟨idx,dual⟩ := Binary73.F3Phase93.odd_equiv G st.fixes
  have hi : idx 0 = i := Binary73.F2E1.recover_index (n := c.2) dual readG pf
  have hj : idx c.1 = j := Binary73.F2E1.recover_index (n := c.2) dual readG pt
  refine ⟨c.1,G,idx,shape,st,dual,?_⟩
  intro t
  have ef : fam.tag (idx t) = .F ↔ t = 0 ∨ t = (0 : Fin 8) := by
    rw [hF, ← hi, idx.injective.eq_iff, or_self]
  have et : fam.tag (idx t) = .T ↔ t = c.1 ∨ t = c.1 := by
    rw [hT, ← hj, idx.injective.eq_iff, or_self]
  unfold Binary73.F1E5.pattern
  split_ifs with a b
  · exact ef.mpr a
  · exact et.mpr b
  · cases eq : fam.tag (idx t) with
    | F => exact (a (ef.mp eq)).elim
    | T => exact (b (et.mp eq)).elim
    | E => rfl

theorem coverage161 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) (leaf : Binary73.Trunk51.AtLeaf pos 1 6 1) :
    ∃ (ch : Binary73.Trunk51.Chart C U) (fam : Binary73.Trunk51.Family pos ch) (s : Fin 8)
      (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8)
      (b : BinaryBasics.Word 3 ≃ₗ[CodeArithmetic.F] Binary73.Leaf50.D U pos.Q) (σ : Binary73.Leaf50.D U pos.Q →ₗ[CodeArithmetic.F] BinaryBasics.Word 4) (picks : Binary73.F3Refine93.Picks),
      Binary73.F2E6.Shape s ∧ Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      (∀ t, fam.tag (idx t) = Binary73.F1E5.pattern s s t) ∧
      b (Binary73.bits 1) = Binary73.F3Point93.fDir pos ∧ b (Binary73.bits 2) = Binary73.F3Point93.eDir pos ∧ (∀ z, σ z ∈ Binary73.F4Bridge68.oldK ch) ∧
      Binary73.F1E5.Joint s s (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos)) (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos))
        (Binary73.F3Diff93.rowMask fam idx σ (b (Binary73.bits 4))) (Binary73.F2E1.realRows (pos := pos) ch G b σ) picks := by
  obtain ⟨ch,fam,one,_,oneT⟩ := leaf
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨s,G,idx,shape,st,dual,tags⟩ := Binary73.F1E6.charts p fam one oneT
  obtain ⟨_,b,bf,be⟩ := Binary73.F3Transport93.direction_basis cell pos
  obtain ⟨σ,sk,ma,mb,mc⟩ := Binary73.F2E1.gauge_three p fam st bf be dual
  obtain ⟨picks,hp⟩ := Binary73.F2E1.picks_exist heavy cell pos st b σ
  obtain ⟨hf,he⟩ := Binary73.F1E5.distinguished p fam st dual sk tags ma mb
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
  · change (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos), List.ofFn (Binary73.F3Columns93.physicalCount ch G σ (b (Binary73.bits 1))), List.ofFn (Binary73.F3Transport93.readNat ch G σ (b (Binary73.bits 1)))) ∈ Binary73.F2E2.fList 0
    rw [bf]
    exact hf
  · refine List.mem_filter.mpr ⟨?_,cap⟩
    change (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos), List.ofFn (Binary73.F3Columns93.physicalCount ch G σ (b (Binary73.bits 2))), List.ofFn (Binary73.F3Transport93.readNat ch G σ (b (Binary73.bits 2)))) ∈ Binary73.F2E2.signatures 20 (-1) (Binary73.F1E5.signsE s s)
    rw [be]
    exact he

end

#check Binary73.F1E6.budget_conflict
#check Binary73.F1E6.charts
#check Binary73.F1E6.coverage161

#print axioms Binary73.F1E6.budget_conflict
#print axioms Binary73.F1E6.charts
#print axioms Binary73.F1E6.coverage161

end Binary73.F1E6
