import Binary73.HeavyBounds52
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open scoped Classical BigOperators
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

-- The two-level averaging argument for the outside coset.  Doubling the
-- correlation gives the product of sums on the two ends of an r-pair.
theorem paired_floor {G : Type*} [AddCommGroup G] [Fintype G]
    (v : G → ℤ) (r c : G) (rr : r+r=0) (card : Fintype.card G=128)
    (total : (∑ x,v x)=320) (floor : ∀ x,2≤v x+v (x+r)) :
    1024 ≤ ∑ x,v x*(v (x+c)+v (x+c+r)) := by
  let V (x : G) := v x+v (x+r)
  let A (x : G) := v x*V (x+c)
  have fixed (x : G) : V (x+r)=V x := by simp [V,add_assoc,rr,add_comm (v x)]
  have both (x : G) : A x+A (x+r)=V x*V (x+c) := by
    unfold A; rw [add_right_comm x r c,fixed]; unfold V; ring
  have each (x : G) : 2*V x + 2*V (x+c)-4≤A x+A (x+r) := by
    rw [both]; have h := floor x; have k := floor (x+c)
    change 2≤V x at h; change 2≤V (x+c) at k
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  have re (f : G → ℤ) (t : G) : (∑ x,f (x+t))=∑ x,f x := Equiv.sum_comp (Equiv.addRight t) f
  have mass : (∑ x,V x)=640 := by simp [V,Finset.sum_add_distrib,re,total]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => each x)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,re,
    Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,mass] at sum
  change 1024≤∑ x,A x; omega

-- Each nonzero column restriction has zero signed first moment on this coset.
theorem outside_total (V : Submodule F C) (card : Fintype.card V=128) (y : C)
    (fullV : ∀ j : Fin 73,atU (U:=V) j≠0) :
    (∑ x : V,surplus (y+x.val))=320 := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup V := Submodule.addCommGroup (R:=F) (M:=C) V
  have zero (j : Fin 73) : (∑ x : V,sign (x.val.val j))=0 := by
    have ne : (atU (U:=V) j).toAddMonoidHom≠0 :=
      fun eq => fullV j (LinearMap.ext (fun x => DFunLike.congr_fun eq x))
    exact (char_sum (atU (U:=V) j).toAddMonoidHom).trans (if_neg ne)
  have one (x : V) : 2*surplus (y+x.val)=5-∑ j,sign (y.val j)*sign (x.val.val j) := by
    have signed : (∑ j,sign ((y+x.val).val j))=73-2*(wt (y+x.val).val:ℤ) := signed_univ _
    simp only [Submodule.coe_add,Pi.add_apply,sign_add] at signed
    change 2*((wt (y.val+x.val.val):ℤ)-34)=_; omega
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => one x)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at sum
  rw [Finset.sum_comm] at sum
  simp only [←Finset.mul_sum,zero,mul_zero,Finset.sum_const_zero,sub_zero] at sum
  omega

theorem physical_flip_bound (p : Parent C U) (V : Submodule F C) (card : Fintype.card V=128)
    (fullV : ∀ j : Fin 73,atU (U:=V) j≠0) (y : C) (outside : y∉V)
    (r c : V) (orth : ∀ x : V,dot x.val.val r.val.val=0) (flip : qbit r.val.val+dot y.val r.val.val=1) :
    let v (x : V) := surplus (y+x.val)
    1024≤∑ x,v x*(v (x+c)+v (x+c+r)) := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup V := Submodule.addCommGroup (R:=F) (M:=C) V
  let v (x : V) := surplus (y+x.val)
  have nz (x : V) : y+x.val≠0 := fun eq => outside
    ((Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val eq)) : y=x.val) ▸ x.property)
  have dist (x : V) : 34≤wt (y+x.val).val := p.distance _ (y+x.val).property (fun eq => nz x (Subtype.ext eq))
  have floor (x : V) : 2≤v x+v (x+r) := by
    have sep : qbit (y+(x+r).val).val=qbit (y+x.val).val+1 := by
      change qbit (y.val+(x.val.val+r.val.val))=_
      rw [←add_assoc]
      change qbit ((y+x.val).val+r.val.val)=_
      rw [qbit_add p (y+x.val) r.val]
      change qbit (y+x.val).val+qbit r.val.val+dot (y.val+x.val.val) r.val.val=_
      rw [dot_add_left,orth,add_zero,add_assoc,flip]
    have d1 := dist x; have d2 := dist (x+r)
    have ev1 := p.even (y+x.val); have ev2 := p.even (y+(x+r).val)
    change 2≤((wt (y+x.val).val:ℤ)-34)+((wt (y+(x+r).val).val:ℤ)-34)
    by_contra! lt
    have a : wt (y+x.val).val=34 := by omega
    have b : wt (y+(x+r).val).val=34 := by omega
    unfold qbit at sep
    rw [a,b] at sep
    exact (by decide : ¬(((34/2:Nat):F)=((34/2:Nat):F)+1)) sep
  exact paired_floor v r c (by ext i; exact (by decide : ∀ a : F,a+a=0) _) card
    (outside_total V card y fullV) floor
end
end Binary73.Coincident52
