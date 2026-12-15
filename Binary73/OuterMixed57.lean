import Binary73.OuterJ57
import Binary73.Packing62056

namespace Binary73.F6Upper57
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 Coincident52
open Leaf62056 (good point pointsEquiv chart_point)
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

def fiber (ch : Chart C U) (z : C) : ℤ :=
  ∑ i : Label,sign (qbit (z.val+(param ch.a i).val.val))

/-- Four isotropic labels on U, twelve anisotropic labels. -/
theorem U_factor : (∑ i : Label,sign (qLabel i))= -8 := by decide +kernel

theorem fiber_in (p : Parent C U) (ch : Chart C U) (pos : Position C U)
    (z : pos.Q) (zd : z∈D U pos.Q) : fiber ch z.val=sign (qbit z.val.val)*(-8) := by
  unfold fiber
  simp only [zero_phase p ch pos z zd,bit_zero,add_zero,sign_add,←Finset.mul_sum,U_factor]

/-- A genuine vector of K=rad(U), on the original chart. Its translation
    negates the quadratic sign at every position of this same U-coset. -/
theorem radical_flipper (p : Parent C U) (ch : Chart C U) (pos : Position C U)
    (z : pos.Q) (zd : z∉D U pos.Q) :
    ∃ k : Label, (param ch.a k).val∈Intrinsic.radical U ∧ ∀ i : Label,
      sign (qbit (z.val.val+(param ch.a (i^^^k)).val.val)) =
        -sign (qbit (z.val.val+(param ch.a i).val.val)) := by
  obtain ⟨m,hm,form⟩ := coset_form p ch z.val
  have notK := mt (mask_D_iff p ch z m hm).mpr zd
  push Not at notK
  obtain ⟨k,hk,detected⟩ := notK
  have stable : ∀ i k : Label,k.val<4 → qLabel (i^^^k)=qLabel i := by decide +kernel
  have minus : sign (bit m k)= -1 := by simp [sign,detected]
  refine ⟨k,(chart_radical p ch k).mpr hk,?_⟩
  intro i
  rw [form (i^^^k),form i]
  simp only [sign_add]
  rw [stable i k hk,sign_shift,minus]; ring

theorem fiber_out (p : Parent C U) (ch : Chart C U) (pos : Position C U)
    (z : pos.Q) (zd : z∉D U pos.Q) : fiber ch z.val=0 := by
  obtain ⟨k,_,flip⟩ := radical_flipper p ch pos z zd
  let v (i : Label) := sign (qbit (z.val.val+(param ch.a i).val.val))
  have negated (i : Label) : v (i^^^k)= -v i := flip i
  have perm := Equiv.sum_comp (xorShift k) v
  change (∑ i : Label,v (i^^^k))=∑ i : Label,v i at perm
  simp_rw [negated,Finset.sum_neg_distrib] at perm
  change (∑ i : Label,v i)=0
  omega

def dRows (pos : Position C U) : Finset pos.Q := Finset.univ.filter (fun z => z∈D U pos.Q)

private theorem mem_dRows (pos : Position C U) (z : pos.Q) :
    z∈dRows pos ↔ z∈D U pos.Q := by simp [dRows]

/-- On D, the restriction of this physical column is a nontrivial character:
    its value on e is one. -/
private theorem character_D (p : Parent C U) (pos : Position C U) {j : Fin 73}
    (hj : j∈(Intrinsic.support U)ᶜ) : (∑ z∈dRows pos,sign (z.val.val j))=0 := by
  let D' := D U pos.Q
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup pos.Q := Submodule.addCommGroup (R:=F) (M:=C) pos.Q
  letI : AddCommGroup D' := Submodule.addCommGroup (R:=F) (M:=pos.Q) D'
  let l : D' →+ F := ((column C j).comp pos.Q.subtype.toAddMonoidHom).comp D'.subtype.toAddMonoidHom
  have ne : l≠0 := by
    intro h
    have hz : pos.e.val.val j=0 := DFunLike.congr_fun h (⟨pos.e,pos.eD⟩ : D')
    have one := e_bit p pos hj
    exact one_ne_zero (one.symm.trans hz)
  have total := char_sum l
  rw [if_neg ne] at total
  rw [Finset.sum_subtype (dRows pos) (mem_dRows pos) (fun z : pos.Q => sign (z.val.val j))]
  exact total

/-- The quadratic sign is positive at 0,f only on D. The two exceptional
    terms have coordinate bit zero, while the unrestricted character sums to 0. -/
theorem D_factor (p : Parent C U) (pos : Position C U) {j : Fin 73} (hj : j∈J pos) :
    (∑ z∈dRows pos,sign (qbit z.val.val+z.val.val j))=4 := by
  obtain ⟨out,fz⟩ := Finset.mem_filter.mp hj
  have fquad := (qzero p pos.f.val).mpr ((pos.zeroSet pos.f pos.fD).mpr (Or.inr rfl))
  have val (z : pos.Q) (inD : z∈dRows pos) :
      sign (qbit z.val.val+z.val.val j) =
      (if z=0 then (2:ℤ) else 0)+(if z=pos.f then 2 else 0)-sign (z.val.val j) := by
    by_cases h0 : z=0
    · subst z; norm_num [qbit,wt,sign,Ne.symm pos.fn]
    by_cases hf : z=pos.f
    · subst z; norm_num [pos.fn,fquad,fz,sign]
    have nq : qbit z.val.val≠0 := fun h =>
      ((pos.zeroSet z ((mem_dRows pos z).mp inD)).mp ((qzero p z.val).mp h)).elim h0 hf
    rw [if_neg h0,if_neg hf,sign_add,show sign (qbit z.val.val)= -1 by simp [sign,nq]]
    ring
  have zmem : (0:pos.Q)∈dRows pos := (mem_dRows pos _).mpr (D U pos.Q).zero_mem
  have fmem : pos.f∈dRows pos := (mem_dRows pos _).mpr pos.fD
  rw [Finset.sum_congr rfl val,Finset.sum_sub_distrib,Finset.sum_add_distrib,character_D p pos out]
  simp [Finset.sum_ite_eq',zmem,fmem]

/-- Remove the constant coordinate character from each U-fiber. -/
private theorem outer_rows (ch : Chart C U) (pos : Position C U) {j : Fin 73}
    (out : j∈(Intrinsic.support U)ᶜ) :
    gauss (column C j)=∑ z : pos.Q,sign (z.val.val j)*fiber ch z.val := by
  let G (x : C) := sign (qbit x.val+x.val j)
  change (∑ x : C,G x)=_
  rw [←Equiv.sum_comp (pointsEquiv pos ch) G,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro z _
  rw [fiber,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [chart_point]
  change sign (qbit (z.val.val+(param ch.a i).val.val)+(z.val.val j+(param ch.a i).val.val j))=_
  rw [outer_kills_U out (param ch.a i),add_zero,sign_add]
  exact mul_comm _ _

theorem gauss_on_J (p : Parent C U) (ch : Chart C U) (pos : Position C U)
    {j : Fin 73} (hj : j∈J pos) : gauss (column C j)= -32 := by
  let W (z : pos.Q) := sign (qbit z.val.val+z.val.val j)
  have row (z : pos.Q) : sign (z.val.val j)*fiber ch z.val =
      if z∈dRows pos then (-8:ℤ)*W z else 0 := by
    by_cases h : z∈dRows pos
    · rw [if_pos h,fiber_in p ch pos z ((mem_dRows pos z).mp h)]
      dsimp only [W]; rw [sign_add]; ring
    · rw [if_neg h,fiber_out p ch pos z (mt (mem_dRows pos z).mpr h),mul_zero]
  rw [outer_rows ch pos (Finset.mem_filter.mp hj).1]
  simp_rw [row]
  rw [Finset.sum_ite_mem_eq,←Finset.mul_sum]
  have sumW : (∑ z∈dRows pos,W z)=4 := D_factor p pos hj
  rw [sumW] <;> norm_num

theorem mixed_on_J (p : Parent C U) (ch : Chart C U) (pos : Position C U) {j : Fin 73}
    (hj : j∈J pos) : mixed (column C j)= -16 := by
  have h := twice_mixed p (column C j) (full_parent p pos.e pos.eight j)
  rw [gauss_on_J p ch pos hj] at h; omega

/-- If a radical word took bit one here, translation by it would make the
    same Gauss coefficient vanish. This avoids choosing a basis for rad C. -/
theorem good_on_J (p : Parent C U) (ch : Chart C U) (pos : Position C U) {j : Fin 73}
    (hj : j∈J pos) : good C j := by
  intro r hr
  by_contra nz
  have h := outside_vanish p (column C j) r hr nz
  rw [gauss_on_J p ch pos hj] at h
  omega

end
end Binary73.F6Upper57
