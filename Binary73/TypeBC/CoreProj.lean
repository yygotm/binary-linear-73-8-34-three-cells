import Binary73.TypeBC.Core









namespace Binary73.TypeBC
open BinaryBasics Binary58 CodeArithmetic Leaf50
open Binary73.Trunk51 (qbit surplus usable outer)
open Binary73.Coincident52 (pol rad nZero indic gauss mixed punctIndic remainder radSpace
  shift_sum cancel_shift shift_swap)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

theorem global_pairs_proj (proj : Projective C) (p : ParentCore C U) (fullC : full C) (c : C) (cn : c≠0) :
    (∑ x : C, usable x*usable (x+c))=3960-60*(wt c.val:ℤ) := by
  have cardC : Fintype.card C=256 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=8 from p.rank8]; decide
  let A (x : C) := ∑ i, sign (x.val i)
  have first : (∑ x : C,A x)=0 := by
    unfold A; rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have h := char_sum (G:=C) (column C j)
    rw [if_neg (fullC j)] at h; exact h
  have firstShift : (∑ x : C,A (x+c))=0 :=
    (Equiv.sum_comp (Equiv.addRight c) A).trans first
  have orth (i j : Fin 73) : (∑ x : C,sign (x.val i)*sign (x.val j))=if i=j then 256 else 0 := by
    have h := char_sum (G:=C) (column C i + column C j)
    have iff : column C i + column C j = 0 ↔ i=j := by
      constructor
      · intro z
        apply proj.2
        ext x; exact (by decide : ∀ a b : F,a+b=0 → a=b) _ _ (DFunLike.congr_fun z x)
      · rintro rfl; ext x; exact (by decide : ∀ t : F,t+t=0) _
    rw [if_congr iff rfl rfl,cardC] at h
    simp_rw [←sign_add]; exact h
  have prod (x : C) : A x * A (x+c) =
      ∑ j, ∑ i, sign (c.val j)*(sign (x.val i)*sign (x.val j)) := by
    unfold A; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    simp only [Submodule.coe_add,Pi.add_apply,sign_add]; ring
  have gram : (∑ x : C,A x*A (x+c))=256*A c := by
    simp_rw [prod]; rw [Finset.sum_comm]
    conv_lhs => enter [2,j]; rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,orth]
    simp [A,Finset.mul_sum,mul_comm]
  have signed (x : C) : 2*surplus x=5-A x := by
    have h : A x = 73-2*(wt x.val:ℤ) := signed_univ x.val
    unfold surplus; omega
  have prodS (x : C) : 4*(surplus x*surplus (x+c))=25-5*A x-5*A (x+c)+A x*A (x+c) := by
    calc
      _ = (2*surplus x)*(2*surplus (x+c)) := by ring
      _ = _ := by rw [signed,signed]; ring
  have total : 4*(∑ x : C,surplus x*surplus (x+c))=256*(98-2*(wt c.val:ℤ)) := by
    rw [Finset.mul_sum]
    simp_rw [prodS]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,first,firstShift,gram,
      Finset.sum_const,Finset.card_univ,cardC,nsmul_eq_mul]
    have ac : A c = 73-2*(wt c.val:ℤ) := signed_univ _
    rw [ac]; ring
  have diagonal (x : C) : x+c=0 ↔ x=c := ⟨fun h => Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val h)),
    fun h => by rw [h]; ext i; exact (by decide : ∀ t : F,t+t=0) _⟩
  have correction (x : C) : usable x*usable (x+c) = surplus x*surplus (x+c)+
      (if x=0 then 34*surplus c else 0)+(if x=c then 34*surplus c else 0) := by
    by_cases x0 : x=0
    · subst x; simp [usable,surplus,wt,Ne.symm cn]
    by_cases xc : x=c
    · have xc0 := (diagonal x).mpr xc
      rw [xc0,xc]; simp [usable,surplus,wt,cn]; ring
    · simp [usable,x0,xc,mt (diagonal x).mp xc]
  simp_rw [correction]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,surplus]
  unfold surplus at total
  omega

theorem weight_bound_proj (proj : Projective C) (p : ParentCore C U) (hf : full C) (c : C) (cn : c≠0) :
    14*(wt c.val:ℤ) ≤ (if c∈rad C then 704 else if qbit c.val=0 then 640 else 676)+8*(nZero C:ℤ) := by
  have eq0 (x : C) : x+c=0 ↔ x=c := ⟨fun h => Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val h)),
    fun h => by subst x; ext i; exact (by decide : ∀ a : F,a+a=0) _⟩
  have mx (x : C) : usable x*punctIndic (x+c)=surplus x*indic (x+c)+
      (if x=0 then 34*indic c else 0)-(if x=c then surplus c else 0) := by
    by_cases z : x=0
    · subst x; simp [usable,punctIndic,surplus,wt,cn,Ne.symm cn]
    by_cases ec : x=c
    · rw [(eq0 x).mpr ec,ec]; simp [usable,punctIndic,indic,qbit,wt,cn]
    · simp [usable,punctIndic,z,ec,mt (eq0 x).mp ec]
  have ac (x : C) : punctIndic x*punctIndic (x+c) = indic x*indic (x+c)-
      (if x=0 then indic c else 0)-(if x=c then indic c else 0) := by
    by_cases z : x=0
    · subst x; simp [punctIndic,indic,qbit,wt,cn,Ne.symm cn]
    by_cases ec : x=c
    · rw [(eq0 x).mpr ec,ec]; simp [punctIndic,indic,qbit,wt,cn]
    · simp [punctIndic,z,ec,mt (eq0 x).mp ec]
  have expand (x : C) : remainder x*remainder (x+c)=usable x*usable (x+c)
      -2*(usable x*punctIndic (x+c))-2*(punctIndic x*usable (x+c))+4*(punctIndic x*punctIndic (x+c)) := by
    unfold remainder; ring
  have pos := Finset.sum_nonneg (s:=Finset.univ) (fun x _ => mul_nonneg (rem_nonnegative p x) (rem_nonnegative p (x+c)))
  simp_rw [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at pos
  rw [←shift_swap usable punctIndic,global_pairs_proj proj p hf c cn] at pos
  simp only [mx,ac,Finset.sum_add_distrib,Finset.sum_sub_distrib] at pos
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,indicator_pairs p,surplus] at pos
  have low := weight_mixed p hf c
  change _ ≤ 2*∑ x : C,((wt x.val:ℤ)-34)*indic (x+c) at low
  by_cases r : c∈rad C
  · rw [if_pos r]; have q := qrad p c r
    rw [if_pos r,show indic c=1 by simp [indic,q]] at pos; omega
  · rw [if_neg r] at pos ⊢
    by_cases q : qbit c.val=0
    · rw [if_pos q]; rw [show indic c=1 by simp [indic,q]] at pos; omega
    · rw [if_neg q]; rw [show indic c=0 by simp [indic,q]] at pos; omega


theorem weight_cap_proj (proj : Projective C) (p : ParentCore C U) (c : C) : wt c.val≤58 := by
  by_cases zero : c=0
  · simp [zero,wt]
  have up := weight_bound_proj proj p proj.1 c zero
  have n := budget19 p
  have even := p.even c
  by_cases r : c∈rad C
  · rw [if_pos r] at up
    have := root_budget p c r zero; omega
  · rw [if_neg r] at up
    by_cases q : qbit c.val=0
    · rw [if_pos q] at up; omega
    · rw [if_neg q] at up; have mod4 := mt (qzero p c).mpr q; omega

end
end Binary73.TypeBC
