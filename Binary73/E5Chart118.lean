import BinaryBasics.Basic
import CodeArithmetic.Weight
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.PairMoment51
import Binary73.F1Book114
import Binary73.F1Chart115
import Binary73.E5Book118
import Binary73.F2Chart100
import Binary73.Partition51
import Binary73.F2Chart103
import Binary73.F3Phase93

namespace Binary73.E5T3
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def pattern (s h w t : Fin 8) : Binary73.Trunk51.Kind :=
  if t = s ∨ t = h ∨ t = w then .T else .E

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C} {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem charts (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch)
    (noneF : Binary73.Trunk51.tally fam.tag .F = 0) (three : Binary73.Trunk51.tally fam.tag .T = 3) :
    ∃ (s h w : Fin 8) (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8),
      (s,h,w) ∈ Binary73.E5T3.triples ∧ Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = pattern s h w t := by
  obtain ⟨k,l,d,kl,ld,hT⟩ := Binary73.F1E4.ordered_T fam.tag three
  let c := Binary73.E5T3.recipe k l d
  have ok : Binary73.E5T3.Law k l d c := Binary73.E5T3.book_checked k l d kl ld
  obtain ⟨shape,law,he⟩ := ok
  obtain ⟨G,st,readG⟩ := Binary73.F2E6.realize p ch law
  obtain ⟨idx,dual⟩ := Binary73.F3Phase93.odd_equiv G st.fixes
  refine ⟨c.1.1,c.1.2.1,c.1.2.2,G,idx,shape,st,dual,?_⟩
  intro t
  have et : fam.tag (idx t) = .T ↔ t = c.1.1 ∨ t = c.1.2.1 ∨ t = c.1.2.2 := by
    rw [hT]
    unfold Binary73.F1E3.Moves at he
    rcases he with ⟨hk,hl,hd⟩|⟨hk,hd,hl⟩|⟨hl,hk,hd⟩|⟨hl,hd,hk⟩|⟨hd,hk,hl⟩|⟨hd,hl,hk⟩
    all_goals
      rw [← Binary73.F2E1.recover_index (n := c.2.2.2) dual readG hk,
        ← Binary73.F2E1.recover_index (n := c.2.2.2) dual readG hl,
        ← Binary73.F2E1.recover_index (n := c.2.2.2) dual readG hd,
        idx.injective.eq_iff,idx.injective.eq_iff,idx.injective.eq_iff] <;>
          simp only [or_assoc, or_left_comm, or_comm]
  unfold pattern
  split_ifs with ht
  · exact et.mpr ht
  · cases eq : fam.tag (idx t) with
    | T => exact (ht (et.mp eq)).elim
    | E => rfl
    | F =>
      unfold Binary73.Trunk51.tally at noneF
      have mem : idx t ∈ Finset.univ.filter (fun z => fam.tag z = .F) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
      rw [Finset.card_eq_zero.mp noneF] at mem
      exact (Finset.notMem_empty _ mem).elim

end

#check Binary73.E5T3.pattern
#check Binary73.E5T3.charts

#print axioms Binary73.E5T3.pattern
#print axioms Binary73.E5T3.charts

end Binary73.E5T3
