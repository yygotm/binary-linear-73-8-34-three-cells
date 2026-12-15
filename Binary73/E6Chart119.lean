import BinaryBasics.Basic
import CodeArithmetic.Weight
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Partition51
import Binary73.PairMoment51
import Binary73.F2Chart100
import Binary73.F2Chart101
import Binary73.F2Chart103
import Binary73.F3Point93
import Binary73.F3Phase93
import Binary73.E5Chart118
import Binary73.E5Rows118

namespace Binary73.E6T2
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- The third argument is repeated only inside the disjunction of E5T3.pattern. -/
theorem two_sites (s t : Fin 8) :
    Binary73.E5T3.pattern 0 s s t =
      (if t = 0 ∨ t = s then Binary73.Trunk51.Kind.T else .E) := by
  simp only [Binary73.E5T3.pattern,or_self]

theorem two_factors (s t : Fin 8) :
    Binary73.F3Point93.fFactor (Binary73.E5T3.pattern 0 s s t) = 1 ∧
    Binary73.F3Point93.eFactor (Binary73.E5T3.pattern 0 s s t) =
      (if t = 0 ∨ t = s then 5 else -3) := by
  simpa only [or_self] using Binary73.E5T3.factors 0 s s t

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C} {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem charts (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch)
    (noneF : Binary73.Trunk51.tally fam.tag .F = 0) (two : Binary73.Trunk51.tally fam.tag .T = 2) :
    ∃ (s : Fin 8) (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8),
      Binary73.F2E6.Shape s ∧ Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = Binary73.E5T3.pattern 0 s s t := by
  obtain ⟨i,j,ij,hT⟩ := Binary73.F2E2.ordered_pair fam.tag .T two
  let c := Binary73.F2E6.pick i j
  have ok : Binary73.F2E6.Law i j c := Binary73.F2E6.book_checked i j ij
  obtain ⟨G,st,readG⟩ := Binary73.F2E6.realize p ch ok
  obtain ⟨idx,dual⟩ := Binary73.F3Phase93.odd_equiv G st.fixes
  obtain ⟨shape,_,_,_,_,_,move⟩ := ok
  refine ⟨c.1,G,idx,shape,st,dual,?_⟩
  intro t
  have et : fam.tag (idx t) = .T ↔ t = 0 ∨ t = c.1 := by
    rw [hT]
    rcases move with ⟨hi,hj⟩|⟨hj,hi⟩
    · rw [← Binary73.F2E1.recover_index dual readG hi,← Binary73.F2E1.recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff]
    · rw [← Binary73.F2E1.recover_index dual readG hi,← Binary73.F2E1.recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff,or_comm]
  rw [Binary73.E6T2.two_sites]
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

#check Binary73.E6T2.two_sites
#check Binary73.E6T2.two_factors
#check Binary73.E6T2.charts

#print axioms Binary73.E6T2.two_sites
#print axioms Binary73.E6T2.two_factors
#print axioms Binary73.E6T2.charts

end Binary73.E6T2
