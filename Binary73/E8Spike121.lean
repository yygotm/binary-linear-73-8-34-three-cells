import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Chart50
import Binary73.Chart51
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Delta51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.OutsideRow51
import Binary73.FZero49
import Binary73.Profile52
import Binary73.PairMoment51
import Binary73.Leaf80054
import Binary73.F1Row106
import Binary73.E8Walsh121
import Binary73.E8Row121
import Binary73.E8Product121

namespace Binary73.E8T0
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Classical
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
def other_dirs (pos : Binary73.Trunk51.Position C U) : Finset pos.Q :=
  (Finset.univ.filter (fun z : pos.Q => z∈Binary73.Leaf50.D U pos.Q)) \ {0,pos.e}

theorem other_card {pos : Binary73.Trunk51.Position C U} (cell : Binary73.Intrinsic.Cell C U 34) :
    (Binary73.E8T0.other_dirs pos).card=6 := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=CodeArithmetic.F) (M:=BinaryBasics.Word 73) C
  letI : AddCommGroup pos.Q := Submodule.addCommGroup (R:=CodeArithmetic.F) (M:=C) pos.Q
  letI : AddCommGroup ↥(Binary73.Leaf50.D U pos.Q) := Submodule.addCommGroup (R:=CodeArithmetic.F) (M:=pos.Q) (Binary73.Leaf50.D U pos.Q)
  have d := (Binary73.Trunk51.dim_D (Binary73.Trunk51.cell_iff.mp cell).1 pos.comp).2
  have so := cell.sOne
  have dc : Fintype.card (Binary73.Leaf50.D U pos.Q)=8 := by
    rw [Module.card_eq_pow_finrank (K:=CodeArithmetic.F),show Module.finrank CodeArithmetic.F (Binary73.Leaf50.D U pos.Q)=3 by omega]; decide
  have sub : ({0,pos.e} : Finset pos.Q) ⊆ Finset.univ.filter (fun z : pos.Q => z∈Binary73.Leaf50.D U pos.Q) := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> simp [pos.eD]
  unfold Binary73.E8T0.other_dirs
  rw [Finset.card_sdiff_of_subset sub,←Fintype.card_subtype,dc]
  simp [Ne.symm (Binary73.F1T7.e_ne_zero pos)]


theorem shifted_total_bound {pos : Binary73.Trunk51.Position C U} (p : Binary73.Trunk51.Parent C U) (ch : Binary73.Trunk51.Chart C U) (c : C) :
    (∑ z ∈ Binary73.E8T0.other_dirs pos, Binary73.Leaf80054.cosetTotal ch z.val c) ≤ Binary73.Leaf80054.orderedTotal c := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=CodeArithmetic.F) (M:=BinaryBasics.Word 73) C
  letI : AddCommGroup pos.Q := Submodule.addCommGroup (R:=CodeArithmetic.F) (M:=C) pos.Q
  let P (x : C) := Binary73.Trunk51.usable x*Binary73.Trunk51.usable (x+c)
  let R (z : pos.Q) := Binary73.Leaf80054.cosetTotal ch z.val c
  have reindex : Binary73.Leaf80054.orderedTotal c = ∑ z : pos.Q, R z := by
    let d : pos.Q × Binary73.Trunk51.Label ≃ C := (Equiv.prodComm pos.Q Binary73.Trunk51.Label).trans
      (((Binary73.Trunk51.param ch.a).prodCongr (Equiv.refl pos.Q)).trans (U.prodEquivOfIsCompl pos.Q pos.comp).toEquiv)
    change (∑ x : C,P x) = _
    rw [←d.sum_comp P,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro z _
    apply Finset.sum_congr rfl; intro j _
    change P ((Binary73.Trunk51.param ch.a j).val+z.val)=P (z.val+(Binary73.Trunk51.param ch.a j).val)
    rw [add_comm]
  rw [reindex]
  exact Finset.sum_le_sum_of_subset_of_nonneg (f:=R) (Finset.subset_univ (Binary73.E8T0.other_dirs pos))
    (fun z _ _ => Finset.sum_nonneg (fun j _ => mul_nonneg (Binary73.Trunk51.usable_pos p _) (Binary73.Trunk51.usable_pos p _)))


theorem spike_impossible {pos : Binary73.Trunk51.Position C U} {ch : Binary73.Trunk51.Chart C U} (heavy : Binary73.Heavy71)
    (cell : Binary73.Intrinsic.Cell C U 34) (fam : Binary73.Trunk51.Family pos ch)
    (eight : Binary73.Trunk51.tally fam.tag .E = 8) (peak : Binary73.E8T0.Spike (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val))) : False := by
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨a,ha,aligned⟩ := Binary73.E8T0.peak_shift p fam eight peak
  let c := Binary73.E8T0.eShift pos ch a
  have h58 : Binary58.wt c.val = 58 := by
    have cap := Binary73.Coincident52.weight_cap heavy p (Binary73.Trunk51.full_parent p pos.e pos.eight) c
    change 6 ≤ (Binary58.wt (pos.e.val.val+(Binary73.Trunk51.param ch.a a).val.val)-34)/4 at ha
    change Binary58.wt (pos.e.val.val+(Binary73.Trunk51.param ch.a a).val.val) ≤ 58 at cap
    change Binary58.wt (pos.e.val.val+(Binary73.Trunk51.param ch.a a).val.val) = 58
    omega
  let S := Binary73.E8T0.other_dirs pos
  have ee : pos.e + pos.e = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    exact (by decide : ∀ b : CodeArithmetic.F, b + b = 0) _
  have back (z : pos.Q) : z + pos.e = pos.f ↔ z = pos.f + pos.e := by
    constructor
    · intro h
      rw [←h,add_assoc,ee,add_zero]
    · intro h
      rw [h,add_assoc,ee,add_zero]
  have localBound (z : pos.Q) (hz : z ∈ S) :
      (96 - (if z = pos.f then 32 else 0) - (if z = pos.f + pos.e then 32 else 0) : ℤ)
        ≤ Binary73.Leaf80054.cosetTotal ch z.val c := by
    obtain ⟨mem,ex⟩ := Finset.mem_sdiff.mp hz
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ex
    have prod := Binary73.E8T0.row_product p fam eight a aligned z (Finset.mem_filter.mp mem).2 ex.1 ex.2
    simp only [back z] at prod
    change _ ≤ Binary73.Leaf80054.cosetTotal ch z.val c at prod
    by_cases hf : z = pos.f <;> by_cases hg : z = pos.f + pos.e <;>
      simp [hf,hg] at prod ⊢ <;> omega
  have atMost (v : pos.Q) : (∑ z ∈ S, if z = v then (32:ℤ) else 0) ≤ 32 := by
    by_cases hv : v ∈ S <;> simp [hv]
  have s6 : S.card = 6 := Binary73.E8T0.other_card (pos := pos) cell
  have h := Finset.sum_le_sum (s := S) localBound
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,s6] at h
  have lo := atMost pos.f
  have hi := atMost (pos.f+pos.e)
  have incl := Binary73.E8T0.shifted_total_bound (pos := pos) p ch c
  change (∑ z ∈ S, Binary73.Leaf80054.cosetTotal ch z.val c) ≤ Binary73.Leaf80054.orderedTotal c at incl
  rw [Binary73.Leaf80054.global_60 (pos := pos) heavy p c h58] at incl
  norm_num at h incl
  omega

end

#check Binary73.E8T0.other_dirs
#check Binary73.E8T0.other_card
#check Binary73.E8T0.shifted_total_bound
#check Binary73.E8T0.spike_impossible

#print axioms Binary73.E8T0.other_dirs
#print axioms Binary73.E8T0.other_card
#print axioms Binary73.E8T0.shifted_total_bound
#print axioms Binary73.E8T0.spike_impossible

end Binary73.E8T0
