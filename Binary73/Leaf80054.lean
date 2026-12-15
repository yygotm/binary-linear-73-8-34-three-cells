import Binary73.Pairs80054

namespace Binary73.Leaf80054
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

/-- `usable` is w-34 on nonzero words and zero on the zero word. -/
def orderedTotal (c : C) : ℤ := ∑ x : C, usable x * usable (x+c)
def cosetTotal (ch : Chart C U) (z c : C) : ℤ :=
  ∑ j : Label, usable (z+(param ch.a j).val) * usable (z+(param ch.a j).val+c)

def sixDirections (pos : Position C U) : Finset pos.Q :=
  (Finset.univ.filter (fun z : pos.Q => z∈D U pos.Q)) \ {0,pos.f}

theorem six_size {pos : Position C U} (cell : Intrinsic.Cell C U 34) :
    (sixDirections pos).card=6 := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup pos.Q := Submodule.addCommGroup (R:=F) (M:=C) pos.Q
  letI : AddCommGroup ↥(D U pos.Q) := Submodule.addCommGroup (R:=F) (M:=pos.Q) (D U pos.Q)
  have d := (dim_D (cell_iff.mp cell).1 pos.comp).2
  have so := cell.sOne
  have dc : Fintype.card (D U pos.Q)=8 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F (D U pos.Q)=3 by omega]; decide
  have sub : ({0,pos.f} : Finset pos.Q) ⊆ Finset.univ.filter (fun z : pos.Q => z∈D U pos.Q) := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> simp [pos.fD]
  unfold sixDirections
  rw [Finset.card_sdiff_of_subset sub,←Fintype.card_subtype,dc]
  simp [Ne.symm pos.fn]

theorem local_72 {pos : Position C U} {ch : Chart C U} (cell : Intrinsic.Cell C U 34)
    (fam : Family pos ch) (eight : tally fam.tag .F = 8) (a : Label)
    (zeros : ∀ i, oneZero (onSites (shifted pos ch a) (fam.sites i))) :
    8*72 ≤ ∑ z ∈ sixDirections pos, cosetTotal ch z.val (shifted pos ch a) := by
  have each (z : pos.Q) (hz : z∈sixDirections pos) :
      (96:ℤ) ≤ cosetTotal ch z.val (shifted pos ch a) := by
    obtain ⟨mem,ex⟩ := Finset.mem_sdiff.mp hz
    have zd := (Finset.mem_filter.mp mem).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ex
    exact row_product (cell_iff.mp cell).1 fam eight a zeros z zd ex.1 ex.2
  have lower := Finset.sum_le_sum (s:=sixDirections pos) each
  rw [Finset.sum_const,six_size (pos:=pos) cell] at lower
  norm_num at lower ⊢ <;> exact lower

theorem local_le_total {pos : Position C U} (p : Parent C U) (ch : Chart C U) (c : C) :
    (∑ z ∈ sixDirections pos, cosetTotal ch z.val c) ≤ orderedTotal c := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup pos.Q := Submodule.addCommGroup (R:=F) (M:=C) pos.Q
  let P (x : C) := usable x*usable (x+c)
  let R (z : pos.Q) := cosetTotal ch z.val c
  have reindex : orderedTotal c = ∑ z : pos.Q, R z := by
    let d : pos.Q × Label ≃ C := (Equiv.prodComm pos.Q Label).trans
      (((param ch.a).prodCongr (Equiv.refl pos.Q)).trans (U.prodEquivOfIsCompl pos.Q pos.comp).toEquiv)
    change (∑ x : C,P x) = _
    rw [←d.sum_comp P,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro z _
    apply Finset.sum_congr rfl; intro j _
    change P ((param ch.a j).val+z.val)=P (z.val+(param ch.a j).val)
    rw [add_comm]
  rw [reindex]
  exact Finset.sum_le_sum_of_subset_of_nonneg (f:=R) (Finset.subset_univ (sixDirections pos))
    (fun z _ _ => Finset.sum_nonneg (fun j _ => mul_nonneg (usable_pos p _) (usable_pos p _)))

theorem global_60 {pos : Position C U} (heavy : Heavy71) (p : Parent C U) (c : C)
    (hw : wt c.val=58) : orderedTotal c=8*60 := by
  have cn : c≠0 := by intro h; simpa [h,wt] using hw
  have moment := global_pairs heavy p (full_parent p pos.e pos.eight) c cn
  rw [hw] at moment
  change (∑ x : C,usable x*usable (x+c))=_
  norm_num at moment ⊢ <;> exact moment

/-- The original intrinsic parent and leaf predicate, with no extra geometric
    or table hypotheses. Heavy71 is an explicit hypothesis (proved in Heavy71C). -/
theorem excludes_leaf800 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 8 0 0 := by
  rintro ⟨ch,fam,eight,_,_⟩
  have p := (cell_iff.mp cell).1
  obtain ⟨a,_,hw,zeros⟩ := heavy_and_zeros heavy p fam eight
  have lower := local_72 cell fam eight a zeros
  have subset := local_le_total (pos:=pos) p ch (shifted pos ch a)
  have upper := global_60 (pos:=pos) heavy p _ hw
  omega

#check excludes_leaf800
#print axioms majority
#print axioms weight_exact
#print axioms heavy_and_zeros
#print axioms unit_score
#print axioms aligned_coefficients
#print axioms row_product
#print axioms local_72
#print axioms global_60
#print axioms excludes_leaf800

end
end Binary73.Leaf80054