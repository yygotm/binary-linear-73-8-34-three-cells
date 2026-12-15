import Binary73.Canonical51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

/-- The eight outside coordinates of a complement contain one all-ones direction.
    First and second character moments suffice, including possible repeated restrictions. -/
theorem distinguished_e (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) :
    ∃! e : Q, outer U e.val=8 := by
  let S := (Intrinsic.support U)ᶜ
  let L (j : Fin 73) := atU (U:=Q) j
  let A (z : Q) : ℤ := ∑ j ∈ S, sign (L j z)
  have eq (z : Q) : A z=8-2*(outer U z.val:ℤ) := by
    have h := outer_sum p z.val
    rw [zero_block] at h; exact h
  have cardQ : Fintype.card Q=16 := by
    have h := Submodule.finrank_add_eq_of_isCompl hc
    have u := dim_four p
    have c : Module.finrank F C=8 := p.rank8
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F Q=4 by omega]; decide
  have ch1 (j : Fin 73) : (∑ z : Q, sign (L j z))=if L j=0 then 16 else 0 := by
    have h := dual_orth (L j) 0
    simp only [LinearMap.zero_apply,show sign 0=1 by decide,mul_one,cardQ] at h
    exact h
  have first : (∑ z,A z)=16*(((S.filter fun j => L j=0).card):ℤ) := by
    unfold A; rw [Finset.sum_comm]
    simp_rw [ch1]
    have strip (j : Fin 73) : (if L j=0 then 16 else 0 : ℤ) = 16*(if L j=0 then 1 else 0) := by split_ifs <;> decide
    simp_rw [strip]
    rw [←Finset.mul_sum,Finset.sum_boole]
  have a0 : A 0=8 := by rw [eq]; simp [outer]
  have upper (z : Q) : A z ≤ if z=0 then 8 else 0 := by
    split_ifs with h
    · subst z; omega
    · have := minimum_outer p ch hc z h; rw [eq]; omega
  have upperSum := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => upper z)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at upperSum
  have first0 : (∑ z,A z)=0 := by omega
  have second (z : Q) : A z ^ 2 = ∑ i ∈ S, ∑ j ∈ S, sign (L i z) * sign (L j z) := by
    rw [pow_two,Finset.sum_mul_sum]
  have diag (i : Fin 73) (hi : i ∈ S) :
      16 ≤ ∑ j ∈ S, (if L i=L j then 16 else 0 : ℤ) := by
    have h := Finset.single_le_sum (f:=fun j => (if L i=L j then 16 else 0 : ℤ))
      (fun j _ => by split_ifs <;> decide) hi
    simpa using h
  have gram : 128 ≤ ∑ z, A z^2 := by
    simp_rw [second]
    rw [Finset.sum_comm]
    conv_rhs => enter [2,i]; rw [Finset.sum_comm]
    simp_rw [dual_orth,cardQ]
    have h := Finset.sum_le_sum (s:=S) diag
    simpa [S,support_size p] using h
  have existsE : ∃ e : Q, outer U e.val=8 := by
    by_contra! no
    have bound (z : Q) : A z^2 ≤ -6*A z+(if z=0 then 112 else 0) := by
      by_cases z0 : z=0
      · subst z; norm_num [a0]
      · have ht : outer U z.val ≤ 8 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (support_size p)
        have lo := minimum_outer p ch hc z z0
        have nz := no z
        have band : -6 ≤ A z ∧ A z ≤ 0 := by rw [eq]; omega
        rw [if_neg z0]; nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ A z+6 by omega) band.2]
    have w := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => bound z)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,first0,mul_zero,zero_add,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] at w
    omega
  obtain ⟨e,he⟩ := existsE
  refine ⟨e,he,?_⟩
  intro z hz
  by_contra ne
  have zn : z≠0 := by intro h; subst z; simp [outer] at hz
  have := ordinary_outer p ch hc e he z zn ne
  omega
end
end Binary73.Trunk51
