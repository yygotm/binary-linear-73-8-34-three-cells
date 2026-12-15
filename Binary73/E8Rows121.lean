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
import Binary73.E5Rows118
import Binary73.E8Row121

namespace Binary73.E8T0
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

def signsE (b : Fin 256) (t : Fin 8) : ℤ := (-3) * Binary73.F3Diff93.maskSigns b t

theorem factors : Binary73.F3Point93.fFactor .E = 1 ∧ Binary73.F3Point93.eFactor .E = -3 := ⟨rfl,rfl⟩

def eList := (Binary73.F2E2.signatures 20 (-1) (Binary73.E8T0.signsE)).filter Binary73.F2E3.passes

structure Joint (a b c : Fin 256) (x : Binary73.F3Refine93.Rows) (pickCol : Binary73.F3Refine93.Picks) : Prop where
  first : Binary73.F2E2.packed a (x 0) ∈ Binary73.E5T3.fList
  second : Binary73.F2E2.packed b (x 1) ∈ Binary73.E8T0.eList
  third : c ∈ Binary73.F3Outer93.masksBC
  ordinaryRows : ∀ t ∈ Binary73.F3Refine93.ordinaryZ, x t ∈ Binary73.F3OrdinaryPool93.ordinaryPool (Binary73.F3Outer93.maskAt a b c t)
  columns : ∀ t, Binary73.F3Refine93.Agrees pickCol t (x t)

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C} {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}
variable {fam : Binary73.Trunk51.Family pos ch} {idx : Fin 8 ≃ Fin 8} {G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4}
variable {bD : BinaryBasics.Word 3 ≃ₗ[CodeArithmetic.F] Binary73.Leaf50.D U pos.Q} {σ : Binary73.Leaf50.D U pos.Q →ₗ[CodeArithmetic.F] BinaryBasics.Word 4}


theorem distinguished (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch) (st : Binary73.F2E1.Stable ch G)
    (dual : ∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) (inK : ∀ z, σ z ∈ Binary73.F4Bridge68.oldK ch)
    (tags : ∀ t, fam.tag (idx t) = .E)
    (ma : Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos) ∈ Binary73.F3Outer93.masksBC)
    (mb : Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos) ∈ Binary73.F3Outer93.masksBC) :
    (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos), List.ofFn (Binary73.F3Columns93.physicalCount ch G σ (Binary73.F3Point93.fDir pos)), List.ofFn (Binary73.F3Transport93.readNat ch G σ (Binary73.F3Point93.fDir pos))) ∈ Binary73.E5T3.fList ∧
    (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos), List.ofFn (Binary73.F3Columns93.physicalCount ch G σ (Binary73.F3Point93.eDir pos)), List.ofFn (Binary73.F3Transport93.readNat ch G σ (Binary73.F3Point93.eDir pos))) ∈ Binary73.F2E2.signatures 20 (-1) (Binary73.E8T0.signsE) := by
  have nz : pos.e ≠ 0 := by
    intro eq
    have h := pos.eight
    rw [eq] at h
    simp [Binary73.Trunk51.outer] at h
  have sf : Binary73.F3Diff93.signal fam idx σ (Binary73.F3Point93.fDir pos) = Binary73.E5T3.signsF (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos)) := by
    funext t
    rw [Binary73.F3Diff93.signal,Binary73.F3Transport93.factor,if_pos (show (Binary73.F3Point93.fDir pos).val = pos.f from rfl),tags t,
      (Binary73.E8T0.factors).1,Binary73.E5T3.signsF,Binary73.F3Diff93.maskSigns,Binary73.F3OrdinaryPool93.decode_row_bit]
  have se : Binary73.F3Diff93.signal fam idx σ (Binary73.F3Point93.eDir pos) = Binary73.E8T0.signsE (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos)) := by
    funext t
    rw [Binary73.F3Diff93.signal,Binary73.F3Transport93.factor,if_neg (show (Binary73.F3Point93.eDir pos).val ≠ pos.f from pos.ne),
      if_pos (show (Binary73.F3Point93.eDir pos).val = pos.e from rfl),tags t,(Binary73.E8T0.factors).2,
      signsE,Binary73.F3Diff93.maskSigns,Binary73.F3OrdinaryPool93.decode_row_bit]
  have a := Binary73.F2E1.observed p fam dual σ (Binary73.F3Point93.fDir pos) pos.fn
  have b := Binary73.F2E1.observed p fam dual σ (Binary73.F3Point93.eDir pos) nz
  rw [sf] at a
  rw [se] at b
  have fm : (∑ j, (Binary73.F3Transport93.readNat ch G σ (Binary73.F3Point93.fDir pos) j : ℤ)) = 8 := by
    have h := Binary73.F3Transport93.read_total p fam G σ (Binary73.F3Point93.fDir pos) pos.fn
    rw [Binary73.F3Transport93.targetMass,if_pos (show (Binary73.F3Point93.fDir pos).val = pos.f from rfl)] at h
    exact h
  have em : (∑ j, (Binary73.F3Transport93.readNat ch G σ (Binary73.F3Point93.eDir pos) j : ℤ)) = 20 := by
    have h := Binary73.F3Transport93.read_total p fam G σ (Binary73.F3Point93.eDir pos) nz
    rw [Binary73.F3Transport93.targetMass,if_neg (show (Binary73.F3Point93.eDir pos).val ≠ pos.f from pos.ne),
      if_pos (show (Binary73.F3Point93.eDir pos).val = pos.e from rfl)] at h
    exact h
  have fc := Binary73.F2E1.stable_physical_counts (pos := pos) p st inK (Binary73.F3Point93.fDir pos) pos.fn
  have ec := Binary73.F2E1.stable_physical_counts (pos := pos) p st inK (Binary73.F3Point93.eDir pos) nz
  rw [Binary73.F3Columns93.alphaSign,if_pos (show (Binary73.F3Point93.fDir pos).val = pos.f from rfl)] at fc
  rw [Binary73.F3Columns93.alphaSign,if_neg (show (Binary73.F3Point93.eDir pos).val ≠ pos.f from pos.ne)] at ec
  exact ⟨Binary73.F2E2.signatures_mem (S := Binary73.E5T3.signsF) ma (by exact_mod_cast fm) a fc,
    Binary73.F2E2.signatures_mem (S := Binary73.E8T0.signsE) mb (by exact_mod_cast em) b ec⟩

theorem cover_at (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) (ch : Binary73.Trunk51.Chart C U) (fam : Binary73.Trunk51.Family pos ch)
    (eight : Binary73.Trunk51.tally fam.tag .E = 8) :
    ∃ (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8)
      (b : BinaryBasics.Word 3 ≃ₗ[CodeArithmetic.F] Binary73.Leaf50.D U pos.Q) (σ : Binary73.Leaf50.D U pos.Q →ₗ[CodeArithmetic.F] BinaryBasics.Word 4) (picks : Binary73.F3Refine93.Picks),
      Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      (∀ t, fam.tag (idx t) = .E) ∧
      b (Binary73.bits 1) = Binary73.F3Point93.fDir pos ∧ b (Binary73.bits 2) = Binary73.F3Point93.eDir pos ∧ (∀ z, σ z ∈ Binary73.F4Bridge68.oldK ch) ∧
      Binary73.E8T0.Joint (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos)) (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos))
        (Binary73.F3Diff93.rowMask fam idx σ (b (Binary73.bits 4))) (Binary73.F2E1.realRows (pos := pos) ch G b σ) picks := by
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  let G := (AffineEquiv.refl CodeArithmetic.F (BinaryBasics.Word 4))
  have st : Binary73.F2E1.Stable ch G := by
    refine ⟨rfl,?_⟩
    intro x hx
    exact hx
  obtain ⟨idx,dual⟩ := Binary73.F3Phase93.odd_equiv G st.fixes
  have tags (t : Fin 8) : fam.tag (idx t) = .E := Binary73.E8T0.all_E fam eight (idx t)
  obtain ⟨_,b,bf,be⟩ := Binary73.F3Transport93.direction_basis cell pos
  obtain ⟨σ,sk,ma,mb,mc⟩ := Binary73.F2E1.gauge_three p fam st bf be dual
  obtain ⟨picks,hp⟩ := Binary73.F2E1.picks_exist heavy cell pos st b σ
  obtain ⟨hf,he⟩ := Binary73.E8T0.distinguished p fam st dual sk tags ma mb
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
  refine ⟨G,idx,b,σ,picks,st,dual,tags,bf,be,sk,⟨?_,?_,mc,
    Binary73.F2E1.five_pools p fam st dual sk bf be,hp⟩⟩
  · change (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos), List.ofFn (Binary73.F3Columns93.physicalCount ch G σ (b (Binary73.bits 1))), List.ofFn (Binary73.F3Transport93.readNat ch G σ (b (Binary73.bits 1)))) ∈ Binary73.E5T3.fList
    rw [bf]
    exact hf
  · refine List.mem_filter.mpr ⟨?_,cap⟩
    change (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos), List.ofFn (Binary73.F3Columns93.physicalCount ch G σ (b (Binary73.bits 2))), List.ofFn (Binary73.F3Transport93.readNat ch G σ (b (Binary73.bits 2)))) ∈ Binary73.F2E2.signatures 20 (-1) (Binary73.E8T0.signsE)
    rw [be]
    exact he

theorem coverage080 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) (leaf : Binary73.Trunk51.AtLeaf pos 0 8 0) :
    ∃ (ch : Binary73.Trunk51.Chart C U) (fam : Binary73.Trunk51.Family pos ch)
      (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8)
      (b : BinaryBasics.Word 3 ≃ₗ[CodeArithmetic.F] Binary73.Leaf50.D U pos.Q) (σ : Binary73.Leaf50.D U pos.Q →ₗ[CodeArithmetic.F] BinaryBasics.Word 4) (picks : Binary73.F3Refine93.Picks),
      Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      (∀ t, fam.tag (idx t) = .E) ∧
      b (Binary73.bits 1) = Binary73.F3Point93.fDir pos ∧ b (Binary73.bits 2) = Binary73.F3Point93.eDir pos ∧ (∀ z, σ z ∈ Binary73.F4Bridge68.oldK ch) ∧
      Binary73.E8T0.Joint (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos)) (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos))
        (Binary73.F3Diff93.rowMask fam idx σ (b (Binary73.bits 4))) (Binary73.F2E1.realRows (pos := pos) ch G b σ) picks := by
  obtain ⟨ch,fam,_,eight,_⟩ := leaf
  exact ⟨ch,fam,Binary73.E8T0.cover_at heavy cell pos ch fam eight⟩

end

#check Binary73.E8T0.signsE
#check Binary73.E8T0.factors
#check Binary73.E8T0.eList
#check Binary73.E8T0.Joint
#check Binary73.E8T0.distinguished
#check Binary73.E8T0.cover_at
#check Binary73.E8T0.coverage080

#print axioms Binary73.E8T0.signsE
#print axioms Binary73.E8T0.factors
#print axioms Binary73.E8T0.eList
#print axioms Binary73.E8T0.Joint
#print axioms Binary73.E8T0.distinguished
#print axioms Binary73.E8T0.cover_at
#print axioms Binary73.E8T0.coverage080

end Binary73.E8T0
