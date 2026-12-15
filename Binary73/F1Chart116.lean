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
import Binary73.F1Book116
import Binary73.F2Chart101
import Binary73.F1Row107
import Binary73.F2Chart100
import Binary73.F2Gauge100
import Binary73.F2Rows100
import Binary73.F2Cover100
import Binary73.F2Rows101
import Binary73.F2Frame101
import Binary73.Partition51
import Binary73.Rows51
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

namespace Binary73.F1E5
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- The two positions now denote T. The remaining nonzero positions are E. -/
def pattern (s h t : Fin 8) : Binary73.Trunk51.Kind :=
  if t = 0 ∨ t = (0 : Fin 8) then .F else if t = s ∨ t = h then .T else .E

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C} {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem charts (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch)
    (one : Binary73.Trunk51.tally fam.tag .F = 1) (two : Binary73.Trunk51.tally fam.tag .T = 2) :
    ∃ (s h : Fin 8) (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8),
      (s,h) ∈ Binary73.F1E5.pairs ∧ Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = pattern s h t := by
  obtain ⟨i,hF⟩ := Binary73.F1E1.sole fam.tag .F one
  obtain ⟨k,l,kl,hT⟩ := Binary73.F2E2.ordered_pair fam.tag .T two
  have dis (x : Fin 8) (hx : x = k ∨ x = l) : x ≠ i := by
    intro eq
    have bad := ((hF x).mpr eq).symm.trans ((hT x).mpr hx)
    cases bad
  let c := Binary73.F1E5.recipe i k l
  have ok : Binary73.F1E5.Law i k l c := Binary73.F1E5.book_checked i k l kl
    (dis k (.inl rfl)) (dis l (.inr rfl))
  obtain ⟨shape,law,pull,he⟩ := ok
  obtain ⟨G,st,readG⟩ := Binary73.F2E6.realize p ch law
  obtain ⟨idx,dual⟩ := Binary73.F3Phase93.odd_equiv G st.fixes
  have hi : idx 0 = i := Binary73.F2E1.recover_index (n := c.2.2) dual readG pull
  refine ⟨c.1.1,c.1.2,G,idx,shape,st,dual,?_⟩
  intro t
  have ef : fam.tag (idx t) = .F ↔ t = 0 ∨ t = (0 : Fin 8) := by
    rw [hF, ← hi, idx.injective.eq_iff, or_self]
  have et : fam.tag (idx t) = .T ↔ t = c.1.1 ∨ t = c.1.2 := by
    rw [hT]
    unfold Binary73.F1E5.Moves at he
    rcases he with ⟨hk,hl⟩|⟨hl,hk⟩
    all_goals
      rw [← Binary73.F2E1.recover_index (n := c.2.2) dual readG hk,
        ← Binary73.F2E1.recover_index (n := c.2.2) dual readG hl,
        idx.injective.eq_iff,idx.injective.eq_iff] <;>
          simp only [or_assoc, or_left_comm, or_comm]
  unfold pattern
  split_ifs with a b
  · exact ef.mpr a
  · exact et.mpr b
  · cases eq : fam.tag (idx t) with
    | F => exact (a (ef.mp eq)).elim
    | T => exact (b (et.mp eq)).elim
    | E => rfl

end

#check Binary73.F1E5.pattern
#check Binary73.F1E5.charts

#print axioms Binary73.F1E5.pattern
#print axioms Binary73.F1E5.charts

end Binary73.F1E5
