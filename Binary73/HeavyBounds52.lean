import Binary73.Gauss52
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

theorem shift_sum (g : C → ℤ) (c : C) : (∑ x : C,g (x+c))=∑ x : C,g x :=
  Equiv.sum_comp (Equiv.addRight c) g
theorem cancel_shift (x c : C) : x+c+c=x := by
  ext i; exact (by decide : ∀ a b : F,a+b+b=a) _ _
theorem shift_swap (f g : C → ℤ) (c : C) :
    (∑ x : C,f x*g (x+c))=∑ x : C,g x*f (x+c) := by
  have h := shift_sum (fun x => f x*g (x+c)) c
  simp_rw [cancel_shift] at h
  exact h.symm.trans (Finset.sum_congr rfl (fun x _ => mul_comm _ _))

theorem weight_mixed (p : Parent C U) (hf : full C) (c : C) :
    2*(∑ x : C,surplus x*indic (x+c)) ≥ 720-16*(nZero C:ℤ) := by
  let T (j : Fin 73) := sign (c.val j)*mixed (column C j)
  have col (j : Fin 73) : T j ≤ if ∀ r∈rad C,r.val j=0 then 16 else 0 := by
    have eq := twice_mixed p (column C j) (hf j)
    by_cases hz : ∀ r∈rad C,r.val j=0
    · rw [if_pos hz]; have up := gauss_bound p (column C j)
      rw [abs_le] at up
      rcases (by decide : ∀ v : F, sign v=1 ∨ sign v= -1) (c.val j) with e|e <;> simp [T,e] <;> omega
    · push Not at hz
      obtain ⟨r,hr,rj⟩ := hz
      have g0 := outside_vanish p (column C j) r hr rj
      have m0 : mixed (column C j)=0 := by omega
      simp [T,m0]; split <;> decide
  have up := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => col j)
  have count : (∑ j : Fin 73,if ∀ r∈rad C,r.val j=0 then 16 else (0:ℤ))=16*(nZero C:ℤ) := by
    simp [nZero,Finset.sum_ite,mul_comm]
  rw [count] at up
  have sl (x : C) : 2*surplus (x+c) = 5-∑ j,sign ((x+c).val j) := by
    have h : (∑ j,sign ((x+c).val j)) = 73-2*(wt (x+c).val:ℤ) := signed_univ _
    unfold surplus; omega
  have cross (x : C) : 2*(indic x*surplus (x+c)) =
      5*indic x-∑ j,(sign (c.val j)*(indic x*sign (x.val j))) := by
    rw [show 2*(indic x*surplus (x+c))=indic x*(2*surplus (x+c)) by ring,sl,mul_sub,Finset.mul_sum]
    simp only [Submodule.coe_add,Pi.add_apply,sign_add]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro j _; ring
  rw [shift_swap,Finset.mul_sum]
  simp_rw [cross,Finset.sum_sub_distrib,←Finset.mul_sum,sum_indic p]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  change 5*144 - ∑ j,T j ≥ _
  omega

theorem indicator_pairs (p : Parent C U) (c : C) :
    (∑ x : C,indic x*indic (x+c))=if c∈rad C then 144 else 80 := by
  have diff (x : C) : 1-2*(indic x+indic (x+c)-2*(indic x*indic (x+c))) =
      sign (qbit c.val)*sign (pol c x) := by
    have h : qbit (x+c).val = qbit x.val+qbit c.val+pol c x := qbit_add p x c
    unfold indic; rw [h]
    exact (by decide : ∀ a b d : F, (1:ℤ)-2*((if a=0 then 1 else 0)+(if a+b+d=0 then 1 else 0)-
      2*((if a=0 then 1 else 0)*(if a+b+d=0 then 1 else 0)))=sign b*sign d) _ _ _
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => diff x)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,cardC p,nsmul_eq_mul,mul_one,sum_indic p,shift_sum,char_sum] at eq
  by_cases h : c∈rad C
  · rw [if_pos h]; have z := (Finset.mem_filter.mp h).2
    rw [if_pos z,qrad p c h] at eq; norm_num [sign] at eq; omega
  · rw [if_neg h]; have z : pol c≠0 := fun eq => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    rw [if_neg z] at eq; omega

def punctIndic (x : C) : ℤ := if x=0 then 0 else indic x
def remainder (x : C) : ℤ := usable x-2*punctIndic x
theorem rem_nonnegative (p : Parent C U) (x : C) : 0≤remainder x := by
  by_cases z : x=0
  · simp [remainder,usable,punctIndic,z]
  · have d := p.distance x.val x.property (fun h => z (Subtype.ext h))
    change 34 ≤ wt x.val at d
    by_cases q : qbit x.val=0
    · have mod4 := (qzero p x).mp q
      simp [remainder,usable,punctIndic,indic,surplus,z,q]; omega
    · simp [remainder,usable,punctIndic,indic,surplus,z,q]; omega

theorem weight_bound (heavy : Heavy71) (p : Parent C U) (hf : full C) (c : C) (cn : c≠0) :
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
  rw [←shift_swap usable punctIndic,global_pairs heavy p hf c cn] at pos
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
end
end Binary73.Coincident52
