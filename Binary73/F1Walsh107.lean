import Binary73.FZero49
import Binary73.HeavyRow51
import Binary73.F2Plane99

/- One exceptional F coefficient and one exceptional E coefficient.
   All transforms and inequalities here are unscaled integer identities. -/
namespace Binary73.F1E1
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def Profile (d : Fin 8 → ℤ) (a b : Fin 8) : Prop :=
  a ≠ b ∧
  (Binary73.FZero.transform d a = 2 ∨ Binary73.FZero.transform d a = -2) ∧
  (Binary73.FZero.transform d b = 6 ∨ Binary73.FZero.transform d b = -6) ∧
  ∀ i, i ≠ a → i ≠ b →
    Binary73.FZero.transform d i = 10 ∨ Binary73.FZero.transform d i = -10

def term (d : Fin 8 → ℤ) (i x : Fin 8) : ℤ :=
  Binary73.FZero.chi i x * Binary73.FZero.transform d i

def agree (d : Fin 8 → ℤ) (a b x : Fin 8) : ℤ :=
  if Binary73.F1E1.term d a x * Binary73.F1E1.term d b x = 12 then 1 else 0

theorem energy {d : Fin 8 → ℤ} {a b : Fin 8}
    (h : Binary73.F1E1.Profile d a b) : (∑ x, d x ^ 2) = 80 := by
  unfold Binary73.F1E1.Profile at h
  obtain ⟨ne,ha,hb,rest⟩ := h
  have sq (i : Fin 8) : Binary73.FZero.transform d i ^ 2 =
      100 - (if i = a then 96 else 0) - (if i = b then 64 else 0) := by
    by_cases ia : i = a
    · subst i
      rcases ha with t | t <;> rw [t] <;> norm_num [ne]
    by_cases ib : i = b
    · subst i
      rcases hb with t | t <;> rw [t] <;> norm_num [Ne.symm ne]
    rcases rest i ia ib with t | t <;> rw [t] <;> norm_num [ia,ib]
  have sa : (∑ i : Fin 8, if i = a then (96 : ℤ) else 0) = 96 := by simp
  have sb : (∑ i : Fin 8, if i = b then (64 : ℤ) else 0) = 64 := by simp
  have base : (∑ _ : Fin 8, (100 : ℤ)) = 800 := by norm_num
  have p := Binary73.Trunk51.parseval8 d
  simp_rw [sq] at p
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,base,sa,sb] at p
  omega

theorem exceptional {d : Fin 8 → ℤ} {a b : Fin 8}
    (h : Binary73.F1E1.Profile d a b) (x : Fin 8) :
    (Binary73.F1E1.term d a x = 2 ∨ Binary73.F1E1.term d a x = -2) ∧
    (Binary73.F1E1.term d b x = 6 ∨ Binary73.F1E1.term d b x = -6) := by
  unfold Binary73.F1E1.Profile at h
  unfold Binary73.F1E1.term
  constructor
  · rcases Binary73.F2Hand99.sign_chi a x with e | e <;>
      rcases h.2.1 with t | t <;> rw [e,t] <;> norm_num
  · rcases Binary73.F2Hand99.sign_chi b x with e | e <;>
      rcases h.2.2.1 with t | t <;> rw [e,t] <;> norm_num

/-- The six T terms vanish modulo five. -/
theorem residue {d : Fin 8 → ℤ} {a b : Fin 8}
    (h : Binary73.F1E1.Profile d a b) (x : Fin 8) :
    (5 : ℤ) ∣ 8*d x - Binary73.F1E1.term d a x - Binary73.F1E1.term d b x := by
  unfold Binary73.F1E1.Profile at h
  obtain ⟨ne,_,_,rest⟩ := h
  have div : (5 : ℤ) ∣ ∑ i : Fin 8,
      (Binary73.F1E1.term d i x -
        (if i = a then Binary73.F1E1.term d a x else 0) -
        (if i = b then Binary73.F1E1.term d b x else 0)) := by
    apply Finset.dvd_sum
    intro i _
    by_cases ia : i = a
    · subst i
      simp [ne]
    by_cases ib : i = b
    · subst i
      simp [Ne.symm ne]
    rw [if_neg ia,if_neg ib,sub_zero,sub_zero]
    have five : (5 : ℤ) ∣ Binary73.FZero.transform d i := by
      rcases rest i ia ib with t | t <;> rw [t] <;> norm_num
    exact dvd_mul_of_dvd_right five (Binary73.FZero.chi i x)
  have spike (j : Fin 8) : (∑ i : Fin 8, if i = j then Binary73.F1E1.term d j x else 0)
      = Binary73.F1E1.term d j x := by simp
  have inv : (∑ i, Binary73.F1E1.term d i x) = 8 * d x := Binary73.FZero.inverse d x
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,inv,spike a,spike b] at div
  exact div

/-- Transpose the column orthogonality identity in the existing convention. -/
theorem row_ortho {a b : Fin 8} (ne : a ≠ b) :
    (∑ x, Binary73.FZero.chi a x * Binary73.FZero.chi b x) = 0 := by
  have swapChi (x : Fin 8) : Binary73.FZero.chi b x = Binary73.FZero.chi x b := by
    unfold Binary73.FZero.chi
    rw [Nat.and_comm b.val x.val]
  have h := Binary73.FZero.ortho a b
  rw [if_neg ne] at h
  have tr := Binary73.F2Hand99.transpose_sum (fun x => Binary73.FZero.chi x b) a
  unfold Binary73.FZero.transform at tr
  simp_rw [swapChi]
  exact tr.symm.trans h

/-- The sums of the two indicator functions count the two sign classes. -/
theorem four_each {d : Fin 8 → ℤ} {a b : Fin 8}
    (h : Binary73.F1E1.Profile d a b) :
    (∑ x, Binary73.F1E1.agree d a b x) = 4 ∧
    (∑ x, (1 - Binary73.F1E1.agree d a b x)) = 4 := by
  have prod (x : Fin 8) :
      Binary73.F1E1.term d a x * Binary73.F1E1.term d b x =
        24 * Binary73.F1E1.agree d a b x - 12 := by
    obtain ⟨ha,hb⟩ := Binary73.F1E1.exceptional h x
    unfold Binary73.F1E1.agree
    rcases ha with u | u <;> rcases hb with v | v <;> rw [u,v] <;> norm_num
  have ne : a ≠ b := by
    unfold Binary73.F1E1.Profile at h
    exact h.1
  have zero : (∑ x, Binary73.F1E1.term d a x * Binary73.F1E1.term d b x) = 0 := by
    calc
      _ = ∑ x, (Binary73.FZero.chi a x * Binary73.FZero.chi b x) *
          (Binary73.FZero.transform d a * Binary73.FZero.transform d b) := by
        apply Finset.sum_congr rfl
        intro x _
        unfold Binary73.F1E1.term
        ring
      _ = 0 := by rw [← Finset.sum_mul,Binary73.F1E1.row_ortho ne,zero_mul]
  simp_rw [prod] at zero
  have base : (∑ _ : Fin 8, (12 : ℤ)) = 96 := by norm_num
  have ones : (∑ _ : Fin 8, (1 : ℤ)) = 8 := by norm_num
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,base] at zero
  rw [Finset.sum_sub_distrib,ones]
  omega

/-- Only the scalar integer z in [-6,6] is split. No mask is enumerated. -/
theorem scalar_bound (z u v : ℤ) (cap : |z| ≤ 6)
    (hu : u = 2 ∨ u = -2) (hv : v = 6 ∨ v = -6)
    (div : (5 : ℤ) ∣ 8*z - u - v) :
    (10 : ℤ) - 4 * (if u*v = 12 then 1 else 0) ≤ 7*|z| - z^2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp cap
  obtain ⟨t,ht⟩ := div
  rcases hu with h | h <;> subst u <;> rcases hv with g | g <;> subst v <;>
    interval_cases z <;> norm_num at ht ⊢ <;> omega

theorem lower_bound {d : Fin 8 → ℤ} {a b : Fin 8}
    (h : Binary73.F1E1.Profile d a b) (cap : ∀ x, |d x| ≤ 6) :
    64 ≤ 7 * (∑ x, |d x|) - ∑ x, d x ^ 2 := by
  have point (x : Fin 8) :
      10 - 4 * Binary73.F1E1.agree d a b x ≤ 7*|d x| - d x ^ 2 := by
    obtain ⟨ha,hb⟩ := Binary73.F1E1.exceptional h x
    exact Binary73.F1E1.scalar_bound (d x) _ _ (cap x) ha hb (Binary73.F1E1.residue h x)
  have sumBound := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  have base : (∑ _ : Fin 8, (10 : ℤ)) = 80 := by norm_num
  have four := (Binary73.F1E1.four_each h).1
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,base,four] at sumBound
  omega

theorem impossible {d : Fin 8 → ℤ} {a b : Fin 8}
    (h : Binary73.F1E1.Profile d a b) (cap : ∀ x, |d x| ≤ 6)
    (budget : (∑ x, |d x|) ≤ 20) : False := by
  have lower := Binary73.F1E1.lower_bound h cap
  rw [Binary73.F1E1.energy h] at lower
  omega

#check Binary73.F1E1.Profile
#check Binary73.F1E1.term
#check Binary73.F1E1.agree
#check Binary73.F1E1.energy
#check Binary73.F1E1.exceptional
#check Binary73.F1E1.residue
#check Binary73.F1E1.row_ortho
#check Binary73.F1E1.four_each
#check Binary73.F1E1.scalar_bound
#check Binary73.F1E1.lower_bound
#check Binary73.F1E1.impossible

#print axioms Binary73.F1E1.Profile
#print axioms Binary73.F1E1.term
#print axioms Binary73.F1E1.agree
#print axioms Binary73.F1E1.energy
#print axioms Binary73.F1E1.exceptional
#print axioms Binary73.F1E1.residue
#print axioms Binary73.F1E1.row_ortho
#print axioms Binary73.F1E1.four_each
#print axioms Binary73.F1E1.scalar_bound
#print axioms Binary73.F1E1.lower_bound
#print axioms Binary73.F1E1.impossible

end Binary73.F1E1
