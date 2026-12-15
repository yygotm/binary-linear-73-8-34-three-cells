import Binary73.OutsideRow51
import Binary73.F4Rank62

namespace Binary73.F4Hits63
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Rank62
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

/-- Keep the actual f-row, including labels of multiplicity zero. Each slot
    in the eight occurrences is assigned to one copy of one label. -/
structure PhysicalRow (pos : Position C U) (ch : Chart C U) (pts : Fin 8 → Word 4) : Prop where
  enumerates : ∃ e : Fin 8 ≃ Sigma (fun i : Label => Fin (mult ch pos.f.val i)),
    ∀ t : Fin 8, pts t = smallWord (e t).1
  multiplicity : ∀ i : Label, (Finset.univ.filter (fun t => pts t = smallWord i)).card =
    mult ch pos.f.val i
  spectrum : ∀ m : Label, signedPts pts m = hat (mass ch pos.f.val) m

/-- The order used inside Coverage51.occurrences is retained in the result.
    Reindex both the label indicator and the character along this same order. -/
private theorem enumerate_row (pos : Position C U) (ch : Chart C U)
    (total : (∑ i, mult ch pos.f.val i) = 8) :
    ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts := by
  let k := mult ch pos.f.val
  let V := Sigma (fun i : Label => Fin (k i))
  have card : Fintype.card V = 8 := by simpa [V, k] using total
  let e := (Fintype.equivFinOfCardEq card).symm
  let pts (t : Fin 8) := smallWord (e t).1
  refine ⟨pts, ⟨⟨e, fun _ => rfl⟩, ?_, ?_⟩⟩
  · intro i
    rw [Finset.card_filter]
    trans ∑ x : V, if smallWord x.1 = smallWord i then (1 : ℕ) else 0
    · exact e.sum_comp (fun x : V => if smallWord x.1 = smallWord i then (1 : ℕ) else 0)
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [k]
    · intro j _ hj
      have ne : smallWord j ≠ smallWord i := fun h => hj (Example50.enumSmall.injective h)
      simp [ne]
    · simp
  · intro m
    change signedPts pts m = hat (fun i => (k i : ℤ)) m
    unfold signedPts
    trans ∑ x : V, sign (lin m (smallWord x.1))
    · exact e.sum_comp (fun x : V => sign (lin m (smallWord x.1)))
    rw [Fintype.sum_sigma]
    simp [hat, lin_dot, bit]

/-- Use the given Family and its f direction all the way through the cut
    count. The tag count is the only numerical leaf hypothesis here. -/
theorem physical_hits_four {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (four : tally fam.tag .F = 4) :
    ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 := by
  have out := ordinary_outer p ch pos.comp pos.e pos.eight pos.f pos.fn (Ne.symm pos.ne)
  have qf := (qzero p pos.f.val).mpr ((pos.zeroSet pos.f pos.fD).mpr (Or.inr rfl))
  obtain ⟨oddHat, total, _, _⟩ := ordinary_D_row p ch pos.comp pos.aligned pos.f pos.fn
    pos.fD out fam.sites fam.blocks
  obtain ⟨pts, row⟩ := enumerate_row pos ch (total qf)
  have coeff (i : Fin 8) : signedPts pts (oddLabel i) =
      -2 * ∑ j, sign (values (fam.sites i) pos.f j) :=
    (row.spectrum (oddLabel i)).trans (oddHat i)
  have values6 (i : Fin 8) : signedPts pts (oddLabel i) = 2 ∨
      signedPts pts (oddLabel i) = -2 ∨ isSix (signedPts pts (oddLabel i)) := by
    have h := (five_scores (values (fam.sites i) pos.f)).1
    have nn := (physical_bounds p ch pos _ (odd_one ch i) _ (fam.blocks i)).normals pos.f
    have notNormal : ¬normal (fam.sites i) pos.f := fun hn => (nn hn).elim pos.fn (Ne.symm pos.ne)
    have sc := (five_scores (values (fam.sites i) pos.f)).2.1.not.mp notNormal
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rw [coeff]
    unfold isSix
    omega
  have cut : tally fam.tag .F = hits (affineEval pts) := by
    rw [hits_odd_only pts values6, tally, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    have mi := (five_scores (values (fam.sites i) pos.f)).2.2
    change minority (fam.sites i) pos.f ↔ _ at mi
    have tag : fam.tag i = .F ↔ isSix (signedPts pts (oddLabel i)) := by
      rw [← minority_tag pos ch fam i, mi, coeff]
      unfold isSix
      omega
    simp only [tag]
  exact ⟨pts, row, cut.symm.trans four⟩



theorem hits_four_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        FourCases (affDim pts) (isolated (affineEval pts)).card ∧
        affDim (keptPoints pts) + (isolated (affineEval pts)).card = affDim pts ∧
        affDim (keptPoints pts) ≤ 1 := by
  obtain ⟨ch, fam, four, ne, nt⟩ := leaf
  obtain ⟨pts, row, h4⟩ := physical_hits_four (cell_iff.mp cell).1 fam four
  exact ⟨ch, fam, four, ne, nt, pts, row, h4, hits_four_structure pts h4⟩

#check physical_hits_four
#check hits_four_of_leaf
#print axioms enumerate_row
#print axioms physical_hits_four
#print axioms hits_four_of_leaf

end
end Binary73.F4Hits63
