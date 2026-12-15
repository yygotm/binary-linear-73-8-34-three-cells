import BinaryBasics.Basic
import CodeArithmetic.Weight
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Position51
import Binary73.Partition51
import Binary73.Quintets51
import Binary73.PairMoment51
import Binary73.F1Row107
import Binary73.F1Chart113
import Binary73.F2Chart100
import Binary73.F2Chart103
import Binary73.F3Phase93
import Binary73.F3Point93
import Binary73.E5Chart118
import Binary73.E5Rows118

namespace Binary73.E7T1
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- Repetition in pattern is a disjunction of equalities at the same slot. -/
theorem one_site (t : Fin 8) : Binary73.E5T3.pattern 0 0 0 t =
    (if t = 0 then Binary73.Trunk51.Kind.T else .E) := by
  simp only [Binary73.E5T3.pattern,or_self]

theorem factors (t : Fin 8) :
    Binary73.F3Point93.fFactor (Binary73.E5T3.pattern 0 0 0 t) = 1 ∧
    Binary73.F3Point93.eFactor (Binary73.E5T3.pattern 0 0 0 t) =
      (if t = 0 then 5 else -3) := by
  simpa only [or_self] using Binary73.E5T3.factors 0 0 0 t

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

/-- Move the actual T site by one shear, for the whole family at once. -/
theorem charts (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch)
    (noneF : Binary73.Trunk51.tally fam.tag .F = 0) (one : Binary73.Trunk51.tally fam.tag .T = 1) :
    ∃ (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8),
      Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = Binary73.E5T3.pattern 0 0 0 t := by
  obtain ⟨i,hT⟩ := Binary73.F1E1.sole fam.tag .T one
  obtain ⟨ok,pull⟩ := Binary73.F1E7.shear_ok i
  obtain ⟨G,st,readG⟩ := Binary73.F2E6.realize p ch ok
  obtain ⟨idx,dual⟩ := Binary73.F3Phase93.odd_equiv G st.fixes
  have hi : idx 0 = i := Binary73.F2E1.recover_index (n := Binary73.F1E7.shear i) dual readG pull
  refine ⟨G,idx,st,dual,?_⟩
  intro t
  have tag : fam.tag (idx t) = .T ↔ t = 0 := by
    rw [hT,← hi,idx.injective.eq_iff]
  rw [Binary73.E7T1.one_site]
  split_ifs with ht
  · exact tag.mpr ht
  · cases eq : fam.tag (idx t) with
    | E => rfl
    | T => exact (ht (tag.mp eq)).elim
    | F =>
      unfold Binary73.Trunk51.tally at noneF
      have mem : idx t ∈ Finset.univ.filter (fun z => fam.tag z = .F) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
      rw [Finset.card_eq_zero.mp noneF] at mem
      exact (Finset.notMem_empty _ mem).elim

end

#check Binary73.E7T1.one_site
#check Binary73.E7T1.factors
#check Binary73.E7T1.charts

#print axioms Binary73.E7T1.one_site
#print axioms Binary73.E7T1.factors
#print axioms Binary73.E7T1.charts

end Binary73.E7T1
