import Binary73.FZero49
import Binary73.HeavyRow51
import Binary73.F2Plane99
import Binary73.F1Walsh107
import Binary73.E2Walsh109

/- One odd spectrum. The three exceptional frequencies are distinct.
   All pointwise products refer to the same transform. -/
namespace Binary73.E3T5
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Profile (d : Fin 8 → ℤ) (a b c : Fin 8) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  (Binary73.FZero.transform d a = 6 ∨ Binary73.FZero.transform d a = -6) ∧
  (Binary73.FZero.transform d b = 6 ∨ Binary73.FZero.transform d b = -6) ∧
  (Binary73.FZero.transform d c = 6 ∨ Binary73.FZero.transform d c = -6) ∧
  ∀ i, i ≠ a → i ≠ b → i ≠ c →
    Binary73.FZero.transform d i = 10 ∨ Binary73.FZero.transform d i = -10

theorem energy {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.E3T5.Profile d a b c) : (∑ x, d x ^ 2) = 76 := by
  unfold Binary73.E3T5.Profile at h
  obtain ⟨ab,ac,bc,ha,hb,hc,rest⟩ := h
  have sq (i : Fin 8) : Binary73.FZero.transform d i ^ 2 =
      100 - (if i = a then 64 else 0) - (if i = b then 64 else 0) -
        (if i = c then 64 else 0) := by
    by_cases ia : i = a
    · subst i
      rcases ha with t | t <;> rw [t] <;> norm_num [ab,ac]
    by_cases ib : i = b
    · subst i
      rcases hb with t | t <;> rw [t] <;> norm_num [Ne.symm ab,bc]
    by_cases ic : i = c
    · subst i
      rcases hc with t | t <;> rw [t] <;> norm_num [Ne.symm ac,Ne.symm bc]
    rcases rest i ia ib ic with t | t <;> rw [t] <;> norm_num [ia,ib,ic]
  have spike (j : Fin 8) : (∑ i : Fin 8, if i = j then (64 : ℤ) else 0) = 64 := by simp
  have base : (∑ _ : Fin 8, (100 : ℤ)) = 800 := by norm_num
  have p := Binary73.Trunk51.parseval8 d
  simp_rw [sq] at p
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    base,spike a,spike b,spike c] at p
  omega

theorem exceptional {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.E3T5.Profile d a b c) (x : Fin 8) :
    (Binary73.F1E1.term d a x = 6 ∨ Binary73.F1E1.term d a x = -6) ∧
    (Binary73.F1E1.term d b x = 6 ∨ Binary73.F1E1.term d b x = -6) ∧
    (Binary73.F1E1.term d c x = 6 ∨ Binary73.F1E1.term d c x = -6) := by
  unfold Binary73.E3T5.Profile at h
  obtain ⟨_,_,_,ha,hb,hc,_⟩ := h
  have one (i : Fin 8)
      (hi : Binary73.FZero.transform d i = 6 ∨ Binary73.FZero.transform d i = -6) :
      Binary73.F1E1.term d i x = 6 ∨ Binary73.F1E1.term d i x = -6 := by
    unfold Binary73.F1E1.term
    rcases Binary73.F2Hand99.sign_chi i x with e | e <;>
      rcases hi with t | t <;> rw [e,t] <;> norm_num
  exact ⟨one a ha,one b hb,one c hc⟩

/-- Remove precisely the three E summands from the inverse transform. -/
theorem residue {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.E3T5.Profile d a b c) (x : Fin 8) :
    (5 : ℤ) ∣ 8*d x - Binary73.F1E1.term d a x - Binary73.F1E1.term d b x -
      Binary73.F1E1.term d c x := by
  unfold Binary73.E3T5.Profile at h
  obtain ⟨ab,ac,bc,_,_,_,rest⟩ := h
  have div : (5 : ℤ) ∣ ∑ i : Fin 8,
      (Binary73.F1E1.term d i x -
        (if i = a then Binary73.F1E1.term d a x else 0) -
        (if i = b then Binary73.F1E1.term d b x else 0) -
        (if i = c then Binary73.F1E1.term d c x else 0)) := by
    apply Finset.dvd_sum
    intro i _
    by_cases ia : i = a
    · subst i
      simp [ab,ac]
    by_cases ib : i = b
    · subst i
      simp [Ne.symm ab,bc]
    by_cases ic : i = c
    · subst i
      simp [Ne.symm ac,Ne.symm bc]
    rw [if_neg ia,if_neg ib,if_neg ic,sub_zero,sub_zero,sub_zero]
    have five : (5 : ℤ) ∣ Binary73.FZero.transform d i := by
      rcases rest i ia ib ic with t | t <;> rw [t] <;> norm_num
    exact dvd_mul_of_dvd_right five (Binary73.FZero.chi i x)
  have spike (j : Fin 8) : (∑ i : Fin 8, if i = j then Binary73.F1E1.term d j x else 0)
      = Binary73.F1E1.term d j x := by simp
  have inv : (∑ i, Binary73.F1E1.term d i x) = 8 * d x := Binary73.FZero.inverse d x
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    inv,spike a,spike b,spike c] at div
  exact div

/-- Each cross term is a constant times the nontrivial character at i XOR j. -/
theorem cross_zero (d : Fin 8 → ℤ) {i j : Fin 8} (ne : i ≠ j) :
    (∑ x, Binary73.F1E1.term d i x * Binary73.F1E1.term d j x) = 0 := by
  obtain ⟨r,_,prod⟩ := (Binary73.E2T6.product_index i j).resolve_left ne
  calc
    _ = ∑ x, Binary73.FZero.chi r.succ x *
        (Binary73.FZero.transform d i * Binary73.FZero.transform d j) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold Binary73.F1E1.term
      rw [prod x]
      ring
    _ = 0 := by rw [← Finset.sum_mul,Binary73.F2Hand99.balanced r,zero_mul]

def aligned (u v w : ℤ) : ℤ := if u = v ∧ u = w then 1 else 0

/-- The expanded relative-sign indicator, scaled by 4 * 6^2. -/
theorem indicator (u v w : ℤ) (hu : u = 6 ∨ u = -6)
    (hv : v = 6 ∨ v = -6) (hw : w = 6 ∨ w = -6) :
    144 * Binary73.E3T5.aligned u v w = 36 + u*v + u*w + v*w := by
  rcases hu with i | i <;> rcases hv with j | j <;> rcases hw with k | k <;>
    rw [i,j,k] <;> norm_num [Binary73.E3T5.aligned]

theorem two_points {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.E3T5.Profile d a b c) :
    (∑ x, Binary73.E3T5.aligned (Binary73.F1E1.term d a x)
      (Binary73.F1E1.term d b x) (Binary73.F1E1.term d c x)) = 2 := by
  have data := h
  unfold Binary73.E3T5.Profile at data
  obtain ⟨ab,ac,bc,_,_,_,_⟩ := data
  have point (x : Fin 8) :
      144 * Binary73.E3T5.aligned (Binary73.F1E1.term d a x)
        (Binary73.F1E1.term d b x) (Binary73.F1E1.term d c x) =
      36 + Binary73.F1E1.term d a x * Binary73.F1E1.term d b x +
        Binary73.F1E1.term d a x * Binary73.F1E1.term d c x +
        Binary73.F1E1.term d b x * Binary73.F1E1.term d c x := by
    obtain ⟨ha,hb,hc⟩ := Binary73.E3T5.exceptional h x
    exact Binary73.E3T5.indicator _ _ _ ha hb hc
  have eq : (∑ x, 144 * Binary73.E3T5.aligned (Binary73.F1E1.term d a x)
      (Binary73.F1E1.term d b x) (Binary73.F1E1.term d c x)) =
      ∑ x, (36 + Binary73.F1E1.term d a x * Binary73.F1E1.term d b x +
        Binary73.F1E1.term d a x * Binary73.F1E1.term d c x +
        Binary73.F1E1.term d b x * Binary73.F1E1.term d c x) :=
    Finset.sum_congr rfl (fun x _ => point x)
  have base : (∑ _ : Fin 8, (36 : ℤ)) = 288 := by norm_num
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,base,
    Binary73.E3T5.cross_zero d ab,Binary73.E3T5.cross_zero d ac,
    Binary73.E3T5.cross_zero d bc] at eq
  omega

/-- Only the integer difference at one site is bounded and split. -/
theorem scalar_classes (z u v w : ℤ) (cap : |z| ≤ 6)
    (hu : u = 6 ∨ u = -6) (hv : v = 6 ∨ v = -6) (hw : w = 6 ∨ w = -6)
    (div : (5 : ℤ) ∣ 8*z - u - v - w) :
    (Binary73.E3T5.aligned u v w = 1 ∧ (|z| = 1 ∨ |z| = 4 ∨ |z| = 6)) ∨
    (Binary73.E3T5.aligned u v w = 0 ∧ (|z| = 2 ∨ |z| = 3)) := by
  obtain ⟨lo,hi⟩ := abs_le.mp cap
  obtain ⟨t,ht⟩ := div
  rcases hu with i | i <;> subst u <;> rcases hv with j | j <;> subst v <;>
    rcases hw with k | k <;> subst w <;> interval_cases z <;>
    norm_num [Binary73.E3T5.aligned] at ht ⊢ <;> omega

theorem scalar_bound (z u v w : ℤ) (cap : |z| ≤ 6)
    (hu : u = 6 ∨ u = -6) (hv : v = 6 ∨ v = -6) (hw : w = 6 ∨ w = -6)
    (div : (5 : ℤ) ∣ 8*z - u - v - w) :
    10 - 4 * Binary73.E3T5.aligned u v w ≤ 7*|z| - z^2 := by
  have cases' := Binary73.E3T5.scalar_classes z u v w cap hu hv hw div
  rw [← sq_abs]
  rcases cases' with ⟨hs,hz | hz | hz⟩ | ⟨hs,hz | hz⟩ <;>
    rw [hs,hz] <;> norm_num

theorem lower_bound {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.E3T5.Profile d a b c) (cap : ∀ x, |d x| ≤ 6) :
    72 ≤ 7 * (∑ x, |d x|) - ∑ x, d x ^ 2 := by
  have point (x : Fin 8) :
      10 - 4 * Binary73.E3T5.aligned (Binary73.F1E1.term d a x)
        (Binary73.F1E1.term d b x) (Binary73.F1E1.term d c x) ≤
      7*|d x| - d x ^ 2 := by
    obtain ⟨ha,hb,hc⟩ := Binary73.E3T5.exceptional h x
    exact Binary73.E3T5.scalar_bound (d x) _ _ _ (cap x) ha hb hc
      (Binary73.E3T5.residue h x)
  have sums := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  have base : (∑ _ : Fin 8, (10 : ℤ)) = 80 := by norm_num
  have two := Binary73.E3T5.two_points h
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,base,two] at sums
  omega

theorem impossible {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.E3T5.Profile d a b c) (cap : ∀ x, |d x| ≤ 6)
    (budget : (∑ x, |d x|) ≤ 20) : False := by
  have lower := Binary73.E3T5.lower_bound h cap
  rw [Binary73.E3T5.energy h] at lower
  omega

#check Binary73.E3T5.Profile
#check Binary73.E3T5.energy
#check Binary73.E3T5.exceptional
#check Binary73.E3T5.residue
#check Binary73.E3T5.cross_zero
#check Binary73.E3T5.aligned
#check Binary73.E3T5.indicator
#check Binary73.E3T5.two_points
#check Binary73.E3T5.scalar_classes
#check Binary73.E3T5.scalar_bound
#check Binary73.E3T5.lower_bound
#check Binary73.E3T5.impossible

#print axioms Binary73.E3T5.Profile
#print axioms Binary73.E3T5.energy
#print axioms Binary73.E3T5.exceptional
#print axioms Binary73.E3T5.residue
#print axioms Binary73.E3T5.cross_zero
#print axioms Binary73.E3T5.aligned
#print axioms Binary73.E3T5.indicator
#print axioms Binary73.E3T5.two_points
#print axioms Binary73.E3T5.scalar_classes
#print axioms Binary73.E3T5.scalar_bound
#print axioms Binary73.E3T5.lower_bound
#print axioms Binary73.E3T5.impossible

end Binary73.E3T5
