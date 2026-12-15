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
import Binary73.F1Book114
import Binary73.F1Row107
import Binary73.F2Chart100
import Binary73.F2Gauge100
import Binary73.F2Rows100
import Binary73.F2Cover100
import Binary73.F2Rows101
import Binary73.F2Frame101
import Binary73.F2Chart102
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

namespace Binary73.F1E3
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C} {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem charts (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch)
    (one : Binary73.Trunk51.tally fam.tag .F = 1) (three : Binary73.Trunk51.tally fam.tag .E = 3) :
    ∃ (s h w : Fin 8) (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8),
      (s,h,w) ∈ triples ∧ Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = Binary73.F2E3.pattern 0 s h w t := by
  obtain ⟨i,hF⟩ := Binary73.F1E1.sole fam.tag .F one
  obtain ⟨k,l,d,kl,ld,hE⟩ := Binary73.F2E3.ordered_three fam.tag three
  have dis (x : Fin 8) (hx : x = k ∨ x = l ∨ x = d) : x ≠ i := by
    intro eq
    have bad := ((hF x).mpr eq).symm.trans ((hE x).mpr hx)
    cases bad
  let c := recipe i k l d
  have ok : Law i k l d c := book_checked i k l d kl ld
    (dis k (.inl rfl)) (dis l (.inr (.inl rfl))) (dis d (.inr (.inr rfl)))
  obtain ⟨shape,law,pull,he⟩ := ok
  obtain ⟨G,st,readG⟩ := Binary73.F2E6.realize p ch law
  obtain ⟨idx,dual⟩ := Binary73.F3Phase93.odd_equiv G st.fixes
  have hi : idx 0 = i := Binary73.F2E1.recover_index (n := c.2.2) dual readG pull
  refine ⟨c.1.1,c.1.2.1,c.1.2.2,G,idx,shape,st,dual,?_⟩
  intro t
  have ef : fam.tag (idx t) = .F ↔ t = 0 ∨ t = (0 : Fin 8) := by
    rw [hF, ← hi, idx.injective.eq_iff, or_self]
  have ee : fam.tag (idx t) = .E ↔ t = c.1.1 ∨ t = c.1.2.1 ∨ t = c.1.2.2 := by
    rw [hE]
    unfold Moves at he
    rcases he with ⟨hk,hl,hd⟩|⟨hk,hd,hl⟩|⟨hl,hk,hd⟩|⟨hl,hd,hk⟩|⟨hd,hk,hl⟩|⟨hd,hl,hk⟩
    all_goals
      rw [← Binary73.F2E1.recover_index (n := c.2.2) dual readG hk,
        ← Binary73.F2E1.recover_index (n := c.2.2) dual readG hl,
        ← Binary73.F2E1.recover_index (n := c.2.2) dual readG hd,
        idx.injective.eq_iff,idx.injective.eq_iff,idx.injective.eq_iff] <;>
          simp only [or_assoc, or_left_comm, or_comm]
  unfold Binary73.F2E3.pattern
  split_ifs with a b
  · exact ef.mpr a
  · exact ee.mpr b
  · cases eq : fam.tag (idx t) with
    | F => exact (a (ef.mp eq)).elim
    | E => exact (b (ee.mp eq)).elim
    | T => rfl

theorem coverage134 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) (leaf : Binary73.Trunk51.AtLeaf pos 1 3 4) :
    ∃ (ch : Binary73.Trunk51.Chart C U) (fam : Binary73.Trunk51.Family pos ch) (s h w : Fin 8)
      (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8)
      (b : BinaryBasics.Word 3 ≃ₗ[CodeArithmetic.F] Binary73.Leaf50.D U pos.Q) (σ : Binary73.Leaf50.D U pos.Q →ₗ[CodeArithmetic.F] BinaryBasics.Word 4) (picks : Binary73.F3Refine93.Picks),
      (s,h,w) ∈ triples ∧ Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      (∀ t, fam.tag (idx t) = Binary73.F2E3.pattern 0 s h w t) ∧
      b (Binary73.bits 1) = Binary73.F3Point93.fDir pos ∧ b (Binary73.bits 2) = Binary73.F3Point93.eDir pos ∧ (∀ z, σ z ∈ Binary73.F4Bridge68.oldK ch) ∧
      Binary73.F2E3.Joint 0 s h w (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos)) (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos))
        (Binary73.F3Diff93.rowMask fam idx σ (b (Binary73.bits 4))) (Binary73.F2E1.realRows (pos := pos) ch G b σ) picks := by
  obtain ⟨ch,fam,one,three,_⟩ := leaf
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨s,h,w,G,idx,shape,st,dual,tags⟩ := charts p fam one three
  obtain ⟨_,b,bf,be⟩ := Binary73.F3Transport93.direction_basis cell pos
  obtain ⟨σ,sk,ma,mb,mc⟩ := Binary73.F2E1.gauge_three p fam st bf be dual
  obtain ⟨picks,hp⟩ := Binary73.F2E1.picks_exist heavy cell pos st b σ
  obtain ⟨hf,he⟩ := Binary73.F2E3.distinguished p fam st dual sk tags ma mb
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
  refine ⟨ch,fam,s,h,w,G,idx,b,σ,picks,shape,st,dual,tags,bf,be,sk,⟨?_,?_,mc,
    Binary73.F2E1.five_pools p fam st dual sk bf be,hp⟩⟩
  · change (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.fDir pos), List.ofFn (Binary73.F3Columns93.physicalCount ch G σ (b (Binary73.bits 1))), List.ofFn (Binary73.F3Transport93.readNat ch G σ (b (Binary73.bits 1)))) ∈ Binary73.F2E2.fList 0
    rw [bf]
    exact hf
  · refine List.mem_filter.mpr ⟨?_,cap⟩
    change (Binary73.F3Diff93.rowMask fam idx σ (Binary73.F3Point93.eDir pos), List.ofFn (Binary73.F3Columns93.physicalCount ch G σ (b (Binary73.bits 2))), List.ofFn (Binary73.F3Transport93.readNat ch G σ (b (Binary73.bits 2)))) ∈ Binary73.F2E2.signatures 20 (-1) (Binary73.F2E3.signsE 0 s h w)
    rw [be]
    exact he

end

#check Binary73.F1E3.charts
#check Binary73.F1E3.coverage134

#print axioms Binary73.F1E3.charts
#print axioms Binary73.F1E3.coverage134

end Binary73.F1E3
