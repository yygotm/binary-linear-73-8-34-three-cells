import Binary73.LocalPairs51
import Binary73.Zero51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

theorem outside_impossible (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (hc : IsCompl U Q) (al : Aligned U Q)
    (e f : Q) (eight : outer U e.val=8) (fn : f≠0) (fd : f∈D U Q)
    (fonly : ∀ z∈D U Q, wt z.val.val%4=0 ↔ z=0 ∨ z=f) : e ∈ D U Q := by
  by_contra outside
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup Q := Submodule.addCommGroup (R:=F) (M:=C) Q
  letI : AddCommGroup ↥(D U Q) := Submodule.addCommGroup (R:=F) (M:=Q) (D U Q)
  have p := (cell_iff.mp cell).1
  obtain ⟨ch⟩ := chart_exists p
  obtain ⟨s,bs⟩ := enumerate_odd p ch
  have minor (i : Fin 8) := all_f_minority p ch hc al cell.sOne e f eight outside fonly (s i) _ (odd_one ch i) (bs i)
  have ordinary (z : Q) (zn : z≠0) (zd : z ∈ D U Q) := ordinary_outer p ch hc e eight z zn (fun eq => outside (eq ▸ zd))
  have qf : qbit f.val.val=0 := (qzero p f.val).mpr ((fonly f fd).mpr (Or.inr rfl))
  obtain ⟨four,total,_,_⟩ := ordinary_D_row p ch hc al f fn fd (ordinary f fn fd) s bs
  have six (i : Fin 8) : isSix (hat (mass ch f.val) (oddLabel i)) := by
    have m := (five_scores (values (s i) f)).2.2.mp (minor i)
    change score (s i) f=3 ∨ score (s i) f= -3 at m
    rw [four]; unfold isSix; omega
  obtain ⟨a,ha⟩ := all_minor_heavy (mult ch f.val) (total qf) six
  let c := f.val+(param ch.a a).val
  have cn : c≠0 := fun h => nonzero_shift hc f fn _ (congrArg Subtype.val h)
  have cw : 58 ≤ wt c.val := by
    change 6 ≤ (wt (f.val.val+(param ch.a a).val.val)-34)/4 at ha
    change 58 ≤ wt (f.val.val+(param ch.a a).val.val); omega
  have peak (i : Fin 8) : sign (bit (oddLabel i) a)*score (s i) f= -3 := by
    have lo := hat_peak (mass ch f.val) (fun _ => Int.natCast_nonneg _) a (oddLabel i)
    have t : (∑ i,mass ch f.val i)=8 := by
      change (∑ i,(mult ch f.val i:ℤ))=8; exact_mod_cast total qf
    have a6 : (6:ℤ)≤mass ch f.val a := by change (6:ℤ)≤(mult ch f.val a:ℤ); exact_mod_cast ha
    rw [four,t] at lo
    have m := (five_scores (values (s i) f)).2.2.mp (minor i)
    change score (s i) f=3 ∨ score (s i) f= -3 at m
    rcases m with h|h <;> rw [h] at lo ⊢ <;> rcases (by decide : ∀ t : F,sign t=1 ∨ sign t= -1) (bit (oddLabel i) a) with b|b <;> rw [b] at lo ⊢ <;> omega
  let directions := (Finset.univ.filter (fun z : Q => z∈D U Q)) \ {0,f}
  have d := (dim_D p hc).2; have so := cell.sOne
  have dc : Fintype.card (D U Q)=8 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F (D U Q)=3 by omega]; decide
  have count : directions.card=6 := by
    have sub : ({0,f} : Finset Q) ⊆ Finset.univ.filter (fun z : Q => z∈D U Q) := by
      intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz; rcases hz with rfl|rfl <;> simp [fd]
    rw [Finset.card_sdiff_of_subset sub,←Fintype.card_subtype,dc]
    simp [Ne.symm fn]
  let P (x : C) := usable x*usable (x+c)
  let R (z : Q) := ∑ j, P (z.val+(param ch.a j).val)
  have reindex : (∑ x : C,P x) = ∑ z : Q, R z := by
    let d : Q × Label ≃ C := (Equiv.prodComm Q Label).trans (((param ch.a).prodCongr (Equiv.refl Q)).trans
      (U.prodEquivOfIsCompl Q hc).toEquiv)
    rw [←d.sum_comp P,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro z _
    apply Finset.sum_congr rfl; intro j _
    change P ((param ch.a j).val+z.val)=P (z.val+(param ch.a j).val)
    rw [add_comm]
  have each (z : Q) (hz : z∈directions) : 96 ≤ R z := by
    obtain ⟨mem,ex⟩ := Finset.mem_sdiff.mp hz
    have zd := (Finset.mem_filter.mp mem).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ex
    have np : z+f≠0 := fun h => ex.2 (Subtype.ext (Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg (fun x : Q => x.val.val) h))))
    have pd := (D U Q).add_mem zd fd
    have nfp : z+f≠f := fun h => ex.1 (add_right_cancel (h.trans (zero_add f).symm))
    have one (v : Q) (vd : v∈D U Q) (n : v≠0) (nf : v≠f) : qbit v.val.val=1 :=
      (by decide : ∀ t : F,t≠0 → t=1) _ (fun eq => ((fonly v vd).mp ((qzero p v.val).mp eq)).elim n nf)
    exact local_pairs p ch hc al f z a s bs ex.1 np zd pd (ordinary z ex.1 zd) (ordinary _ np pd)
      (one z zd ex.1 ex.2) (one _ pd np nfp) peak
  have subset := Finset.sum_le_sum_of_subset_of_nonneg (f:=R) (Finset.subset_univ directions)
    (fun z _ _ => Finset.sum_nonneg (fun j _ => mul_nonneg (usable_pos p _) (usable_pos p _)))
  have lower := Finset.sum_le_sum (s:=directions) each
  rw [Finset.sum_const,count] at lower
  have upper := global_pairs heavy p (full_parent p e eight) c cn
  change (∑ x : C,P x)=_ at upper
  rw [reindex] at upper
  norm_num at lower
  omega

/-- The exceptional branch still required to remove all positional assumptions. -/
def CoincidentExclusion : Prop := ∀ (C : BinaryCode 73) (U Q : Submodule F C),
  Intrinsic.Cell C U 34 → IsCompl U Q → Aligned U Q → ∀ e : Q, outer U e.val=8 → e≠0 → e∈D U Q →
  (∀ z∈D U Q, wt z.val.val%4=0 ↔ z=0 ∨ z=e) → False

theorem coverage_of_coincident (coinc : Heavy71 → CoincidentExclusion) : ParentCoverage := by
  intro heavy C U p
  rcases parent_reduction heavy p with h|⟨s,Q,e,f,hc,al,he,fn,fd,hf,ex|⟨pos,k,_,_,_,hk,hL⟩⟩
  · exact False.elim (s_ne_zero p h)
  · have cell := cell_iff.mpr ⟨p,s⟩
    rcases ex with out|eq
    · exact False.elim (out (outside_impossible heavy cell hc al e f ((he e).mpr rfl) fn fd hf))
    · subst f; exact False.elim (coinc heavy C U Q cell hc al e ((he e).mpr rfl) fn fd hf)
  · exact ⟨pos,k,s,hk,hL⟩
end
end Binary73.Trunk51
