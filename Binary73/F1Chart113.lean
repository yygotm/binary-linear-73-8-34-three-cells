import BinaryBasics.Basic
import CodeArithmetic.Weight
import CodeArithmetic.Walsh
import Binary73.Chart50
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Rows51
import Binary73.Cuts51
import Binary73.F1Row107
import Binary73.F2Chart100
import Binary73.F2Gauge100
import Binary73.F2Spectral100
import Binary73.F2Rows100
import Binary73.F2Cover100
import Binary73.F2Rows101
import Binary73.F2Chart103
import Binary73.F2Rows103
import Binary73.F3Phase93
import Binary73.F3Point93
import Binary73.F3Transport93
import Binary73.F3Diff93
import Binary73.F3Columns93
import Binary73.F3EPairs93
import Binary73.F3Refine93
import Binary73.F4Bridge68

namespace Binary73.F1E7
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- The high three bits stay fixed. Toggle the low bit by the old F form
on the high bits. The auxiliary pull at index 1 only certifies the shear. -/
def shear (i : Fin 8) : ℕ :=
  (([0xfedcba9876543210,0xefdcab9867542310,0xefcdba9867453210,0xfecdab9876452310,
     0xefcdab8976543210,0xfecdba8967542310,0xfedcab8967453210,0xefdcba8976452310]
    : List ℕ)[i.val]?).getD 0

private def andD {p q : Prop} (dp : Decidable p) (dq : Decidable q) :
    Decidable (p ∧ q) := by
  letI : Decidable p := dp
  letI : Decidable q := dq
  infer_instance

private def lawD (i j : Fin 8) (c : Binary73.F2E6.Recipe) : Decidable (Binary73.F2E6.Law i j c) := by
  unfold Binary73.F2E6.Law
  refine andD ?_ (andD ?_ (andD ?_ (andD ?_ (andD ?_ (andD ?_ ?_)))))
  all_goals infer_instance

private def entryOK (i : Fin 8) : Bool :=
  @decide _ (lawD i (i ^^^ 1) (1,shear i)) && decide (Binary73.F2E1.Pull (shear i) i 0)

theorem shear_ok (i : Fin 8) :
    Binary73.F2E6.Law i (i ^^^ 1) (1,shear i) ∧ Binary73.F2E1.Pull (shear i) i 0 := by
  have h := (by decide +kernel : ∀ j : Fin 8, entryOK j = true) i
  unfold entryOK at h
  obtain ⟨hl,hp⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨@of_decide_eq_true _ (lawD i (i ^^^ 1) (1,shear i)) hl, of_decide_eq_true hp⟩

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C} {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

/-- At r = 0 the two tests t = 0 or t = r coincide. No Shape premise is used. -/
theorem charts (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch)
    (one : Binary73.Trunk51.tally fam.tag .F = 1) (noneT : Binary73.Trunk51.tally fam.tag .T = 0) :
    ∃ (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8),
      Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = Binary73.F2E6.pattern 0 t := by
  obtain ⟨i,hF⟩ := Binary73.F1E1.sole fam.tag .F one
  obtain ⟨ok,pull⟩ := shear_ok i
  obtain ⟨G,st,readG⟩ := Binary73.F2E6.realize p ch ok
  obtain ⟨idx,dual⟩ := Binary73.F3Phase93.odd_equiv G st.fixes
  have hi : idx 0 = i :=
    Binary73.F2E1.recover_index (n := shear i) dual readG pull
  refine ⟨G,idx,st,dual,?_⟩
  intro t
  have ef : fam.tag (idx t) = .F ↔ t = 0 ∨ t = (0 : Fin 8) := by
    rw [hF, ← hi, idx.injective.eq_iff, or_self]
  unfold Binary73.F2E6.pattern
  split_ifs with a
  · exact ef.mpr a
  · cases eq : fam.tag (idx t) with
    | F => exact (a (ef.mp eq)).elim
    | E => rfl
    | T =>
      have mem : idx t ∈ Finset.univ.filter (fun i => fam.tag i = .T) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (idx t),eq⟩
      unfold Binary73.Trunk51.tally at noneT
      rw [Finset.card_eq_zero.mp noneT] at mem
      exact (Finset.notMem_empty _ mem).elim

/-- The short three-direction test, with a single point functional for each t. -/
theorem odd_product (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch)
    (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8)
    (σ : Binary73.Leaf50.D U pos.Q →ₗ[CodeArithmetic.F] BinaryBasics.Word 4) (t : Fin 8)
    (dual : Binary73.F3Phase93.DualMatch G t (idx t))
    (tag : fam.tag (idx t) = Binary73.F2E6.pattern 0 t) :
    6 * Binary73.Trunk51.hat (Binary73.F3Transport93.readRow ch G σ (Binary73.F3Point93.eDir pos + Binary73.F3Point93.fDir pos)) (Binary73.Trunk51.oddLabel t) =
      Binary73.Trunk51.hat (Binary73.F3Transport93.readRow ch G σ (Binary73.F3Point93.fDir pos)) (Binary73.Trunk51.oddLabel t) *
      Binary73.Trunk51.hat (Binary73.F3Transport93.readRow ch G σ (Binary73.F3Point93.eDir pos)) (Binary73.Trunk51.oddLabel t) := by
  have en : pos.e ≠ 0 := by
    intro eq
    have h := pos.eight
    rw [eq] at h
    simp [Binary73.Trunk51.outer] at h
  have nz : pos.e + pos.f ≠ 0 := fun eq => pos.ne (Subtype.ext (Subtype.ext
    ((CodeArithmetic.add_eq_zero_iff_eq _ _).mp (congrArg (fun x : pos.Q => x.val.val) eq))))
  have ne : pos.e + pos.f ≠ pos.e := fun eq =>
    pos.fn (add_left_cancel (eq.trans (add_zero pos.e).symm))
  have nf : pos.e + pos.f ≠ pos.f := fun eq =>
    en (add_right_cancel (eq.trans (zero_add pos.f).symm))
  have tab := Binary73.F3Point93.sign_table p fam (idx t)
  have gf : Binary73.F3Transport93.factor pos (fam.tag (idx t)) (Binary73.F3Point93.eDir pos + Binary73.F3Point93.fDir pos) = 1 := by
    unfold Binary73.F3Transport93.factor
    rw [if_neg (show (Binary73.F3Point93.eDir pos + Binary73.F3Point93.fDir pos).val ≠ pos.f from nf),
      if_neg (show (Binary73.F3Point93.eDir pos + Binary73.F3Point93.fDir pos).val ≠ pos.e from ne)]
  have ff : Binary73.F3Transport93.factor pos (fam.tag (idx t)) (Binary73.F3Point93.fDir pos) = Binary73.F3Point93.fFactor (Binary73.F2E6.pattern 0 t) := by
    rw [Binary73.F3Transport93.factor, if_pos (show (Binary73.F3Point93.fDir pos).val = pos.f from rfl), tag]
  have ef : Binary73.F3Transport93.factor pos (fam.tag (idx t)) (Binary73.F3Point93.eDir pos) = Binary73.F3Point93.eFactor (Binary73.F2E6.pattern 0 t) := by
    rw [Binary73.F3Transport93.factor, if_neg (show (Binary73.F3Point93.eDir pos).val ≠ pos.f from pos.ne),
      if_pos (show (Binary73.F3Point93.eDir pos).val = pos.e from rfl), tag]
  rw [Binary73.F3Transport93.read_odd p fam G idx σ (Binary73.F3Point93.eDir pos + Binary73.F3Point93.fDir pos) nz t dual tab,
    Binary73.F3Transport93.read_odd p fam G idx σ (Binary73.F3Point93.fDir pos) pos.fn t dual tab,
    Binary73.F3Transport93.read_odd p fam G idx σ (Binary73.F3Point93.eDir pos) en t dual tab,
    gf, ff, ef, (Binary73.F2E6.factors 0 t).1, (Binary73.F2E6.factors 0 t).2, map_add, CodeArithmetic.sign_add]
  split_ifs <;> ring

/-- Joint coverage uses the same family, section and seven column indices. -/
theorem coverage170 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) (leaf : Binary73.Trunk51.AtLeaf pos 1 7 0) :
    ∃ (ch : Binary73.Trunk51.Chart C U) (fam : Binary73.Trunk51.Family pos ch)
      (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8)
      (b : BinaryBasics.Word 3 ≃ₗ[CodeArithmetic.F] Binary73.Leaf50.D U pos.Q) (σ : Binary73.Leaf50.D U pos.Q →ₗ[CodeArithmetic.F] BinaryBasics.Word 4) (picks : Binary73.F3Refine93.Picks),
      Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      (∀ t, fam.tag (idx t) = Binary73.F2E6.pattern 0 t) ∧
      b (Binary73.bits 1) = Binary73.F3Point93.fDir pos ∧ b (Binary73.bits 2) = Binary73.F3Point93.eDir pos ∧ (∀ z, σ z ∈ Binary73.F4Bridge68.oldK ch) ∧
      Binary73.F2E6.Joint 0 (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos)) (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos))
        (Binary73.F3Diff93.rowMask fam idx σ (b (Binary73.bits 4))) (Binary73.F2E1.realRows (pos := pos) ch G b σ) picks := by
  obtain ⟨ch,fam,one,_,noneT⟩ := leaf
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨G,idx,st,dual,tags⟩ := charts p fam one noneT
  obtain ⟨_,b,bf,be⟩ := Binary73.F3Transport93.direction_basis cell pos
  obtain ⟨σ,sk,ma,mb,mc⟩ := Binary73.F2E1.gauge_three p fam st bf be dual
  obtain ⟨picks,hp⟩ := Binary73.F2E1.picks_exist heavy cell pos st b σ
  obtain ⟨hf,he⟩ := Binary73.F2E6.distinguished p fam st dual sk tags ma
  refine ⟨ch,fam,G,idx,b,σ,picks,st,dual,tags,bf,be,sk,⟨?_,mb,?_,?_,mc,
    Binary73.F2E1.five_pools p fam st dual sk bf be,hp⟩⟩
  · change (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos), List.ofFn (Binary73.F3Columns93.physicalCount ch G σ (b (Binary73.bits 1))), List.ofFn (Binary73.F3Transport93.readNat ch G σ (b (Binary73.bits 1)))) ∈ Binary73.F2E2.fList 0
    rw [bf]
    exact hf
  · intro i
    exact (Binary73.F2E1.stable_count_bounds (pos := pos) p st σ (b (Binary73.bits 2)) i).2
  · change Binary73.F3EPairs93.decode (Binary73.F3Columns93.physicalCount ch G σ (b (Binary73.bits 2)))
        (Binary73.F2E6.signsE 0 (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos))) =
        some (List.ofFn (Binary73.F3Transport93.readNat ch G σ (b (Binary73.bits 2))))
    rw [be]
    exact he

end

#check Binary73.F1E7.shear
#check Binary73.F1E7.shear_ok
#check Binary73.F1E7.charts
#check Binary73.F1E7.odd_product
#check Binary73.F1E7.coverage170

#print axioms Binary73.F1E7.shear
#print axioms Binary73.F1E7.shear_ok
#print axioms Binary73.F1E7.charts
#print axioms Binary73.F1E7.odd_product
#print axioms Binary73.F1E7.coverage170

end Binary73.F1E7
