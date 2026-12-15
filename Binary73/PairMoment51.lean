import Binary73.Outer51
import Binary73.HeavyRow51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

theorem full_parent (p : Parent C U) (e : Q) (w : outer U e.val=8) : full C := by
  let S := (Intrinsic.support U)ᶜ
  have eq : S.filter (fun j => e.val.val j≠0)=S := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (by change (Intrinsic.support U)ᶜ.card ≤ outer U e.val; rw [support_size p,w])
  intro j zero
  have out : j∈S := by
    simp only [S,Intrinsic.support,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,not_exists,not_not]
    exact fun u => DFunLike.congr_fun zero u.val
  have hj : j ∈ S.filter (fun t => e.val.val t≠0) := eq.symm ▸ out
  exact (Finset.mem_filter.mp hj).2 (DFunLike.congr_fun zero e.val)

def surplus (x : C) : ℤ := (wt x.val:ℤ)-34
def usable (x : C) : ℤ := if x=0 then 0 else surplus x
theorem usable_pos (p : Parent C U) (x : C) : 0 ≤ usable x := by
  unfold usable; split_ifs with h
  · rfl
  · have d := p.distance x.val x.property (fun hz => h (Subtype.ext hz))
    change 34 ≤ wt x.val at d
    unfold surplus; omega

/-- The ordered nontrivial-pair moment, with the weights scaled by w-34.
    At weight 58 the ordered sum is 480. -/
theorem global_pairs (heavy : Heavy71) (p : Parent C U) (fullC : full C) (c : C) (cn : c≠0) :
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
        by_contra ne; apply no_repeated_nonzero heavy C p.rank8 p.even p.distance ne (fullC i)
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
end
end Binary73.Trunk51
