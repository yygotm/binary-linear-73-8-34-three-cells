import Binary73.FZero49
import Binary73.HeavyRow51
import Binary73.F2Plane99
import Binary73.F1Walsh107

/- Two E coefficients in the unscaled odd spectrum of one e-row. -/
namespace Binary73.E2T6
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Profile (d : Fin 8 → ℤ) (a b : Fin 8) : Prop :=
  a ≠ b ∧
  (Binary73.FZero.transform d a = 6 ∨ Binary73.FZero.transform d a = -6) ∧
  (Binary73.FZero.transform d b = 6 ∨ Binary73.FZero.transform d b = -6) ∧
  ∀ i, i ≠ a → i ≠ b →
    Binary73.FZero.transform d i = 10 ∨ Binary73.FZero.transform d i = -10

theorem energy {d : Fin 8 → ℤ} {a b : Fin 8}
    (h : Binary73.E2T6.Profile d a b) : (∑ x, d x ^ 2) = 84 := by
  unfold Binary73.E2T6.Profile at h
  obtain ⟨ne,ha,hb,rest⟩ := h
  have sq (i : Fin 8) : Binary73.FZero.transform d i ^ 2 =
      100 - (if i = a then 64 else 0) - (if i = b then 64 else 0) := by
    by_cases ia : i = a
    · subst i
      rcases ha with t | t <;> rw [t] <;> norm_num [ne]
    by_cases ib : i = b
    · subst i
      rcases hb with t | t <;> rw [t] <;> norm_num [Ne.symm ne]
    rcases rest i ia ib with t | t <;> rw [t] <;> norm_num [ia,ib]
  have sa : (∑ i : Fin 8, if i = a then (64 : ℤ) else 0) = 64 := by simp
  have sb : (∑ i : Fin 8, if i = b then (64 : ℤ) else 0) = 64 := by simp
  have base : (∑ _ : Fin 8, (100 : ℤ)) = 800 := by norm_num
  have p := Binary73.Trunk51.parseval8 d
  simp_rw [sq] at p
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,base,sa,sb] at p
  omega

theorem exceptional {d : Fin 8 → ℤ} {a b : Fin 8}
    (h : Binary73.E2T6.Profile d a b) (x : Fin 8) :
    (Binary73.F1E1.term d a x = 6 ∨ Binary73.F1E1.term d a x = -6) ∧
    (Binary73.F1E1.term d b x = 6 ∨ Binary73.F1E1.term d b x = -6) := by
  unfold Binary73.E2T6.Profile at h
  unfold Binary73.F1E1.term
  constructor
  · rcases Binary73.F2Hand99.sign_chi a x with e | e <;>
      rcases h.2.1 with t | t <;> rw [e,t] <;> norm_num
  · rcases Binary73.F2Hand99.sign_chi b x with e | e <;>
      rcases h.2.2.1 with t | t <;> rw [e,t] <;> norm_num

/-- The six T terms vanish modulo five. -/
theorem residue {d : Fin 8 → ℤ} {a b : Fin 8}
    (h : Binary73.E2T6.Profile d a b) (x : Fin 8) :
    (5 : ℤ) ∣ 8*d x - Binary73.F1E1.term d a x - Binary73.F1E1.term d b x := by
  unfold Binary73.E2T6.Profile at h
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

/-- Product of two distinct Walsh characters, indexed among 1,...,7. -/
theorem product_index : ∀ a b : Fin 8, a = b ∨
    ∃ r : Fin 7, r.succ.val = (a.val ^^^ b.val) ∧
      ∀ x : Fin 8, Binary73.FZero.chi r.succ x =
        Binary73.FZero.chi a x * Binary73.FZero.chi b x := by
  decide +kernel

/-- At a point x, c is the sign of the product of the two E terms. -/
def Side (z c : ℤ) : Prop :=
  (c = 1 ∧ (|z| = 1 ∨ |z| = 4 ∨ |z| = 6)) ∨
  (c = -1 ∧ (|z| = 0 ∨ |z| = 5))

theorem scalar_side (z u v c : ℤ) (cap : |z| ≤ 6)
    (hu : u = 6 ∨ u = -6) (hv : v = 6 ∨ v = -6)
    (prod : u*v = 36*c) (div : (5 : ℤ) ∣ 8*z - u - v) :
    Binary73.E2T6.Side z c := by
  obtain ⟨lo,hi⟩ := abs_le.mp cap
  obtain ⟨t,ht⟩ := div
  unfold Binary73.E2T6.Side
  rcases hu with h | h <;> subst u <;> rcases hv with g | g <;> subst v <;>
    interval_cases z <;> norm_num at prod ht ⊢ <;> omega

theorem split_profile {d : Fin 8 → ℤ} {a b : Fin 8}
    (h : Binary73.E2T6.Profile d a b) (cap : ∀ x, |d x| ≤ 6) :
    ∃ (r : Fin 7) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      ∀ x, Binary73.E2T6.Side (d x) (ε * Binary73.FZero.chi r.succ x) := by
  have data := h
  unfold Binary73.E2T6.Profile at data
  obtain ⟨ne,ha,hb,_⟩ := data
  obtain ⟨r,_,hr⟩ := (Binary73.E2T6.product_index a b).resolve_left ne
  have phase : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      Binary73.FZero.transform d a * Binary73.FZero.transform d b = 36*ε := by
    rcases ha with u | u <;> rcases hb with v | v <;> rw [u,v]
    · exact ⟨1,Or.inl rfl,by norm_num⟩
    · exact ⟨-1,Or.inr rfl,by norm_num⟩
    · exact ⟨-1,Or.inr rfl,by norm_num⟩
    · exact ⟨1,Or.inl rfl,by norm_num⟩
  obtain ⟨ε,he,eq⟩ := phase
  refine ⟨r,ε,he,fun x => ?_⟩
  obtain ⟨hu,hv⟩ := Binary73.E2T6.exceptional h x
  refine Binary73.E2T6.scalar_side (d x) (Binary73.F1E1.term d a x)
    (Binary73.F1E1.term d b x) _ (cap x) hu hv ?_ (Binary73.E2T6.residue h x)
  unfold Binary73.F1E1.term
  rw [hr x]
  calc
    _ = (Binary73.FZero.chi a x * Binary73.FZero.chi b x) *
        (Binary73.FZero.transform d a * Binary73.FZero.transform d b) := by ring
    _ = _ := by rw [eq] <;> ring

def mark (m z : ℤ) : ℤ := if |z| = m then 1 else 0

def freq (d : Fin 8 → ℤ) (m : ℤ) : ℤ :=
  ∑ x, Binary73.E2T6.mark m (d x)

theorem freq_card (d : Fin 8 → ℤ) (m : ℤ) :
    Binary73.E2T6.freq d m =
      (((Finset.univ : Finset (Fin 8)).filter (fun x => |d x| = m)).card : ℤ) := by
  simp [Binary73.E2T6.freq,Binary73.E2T6.mark,Finset.sum_boole]

/-- Twice the pointwise square, twice the absolute value, and the
    part supported on the opposite-sign side, without division. -/
theorem local_eq (z c : ℤ) (h : Binary73.E2T6.Side z c) :
    2*z^2 = 1 + c + 30*Binary73.E2T6.mark 4 z +
      70*Binary73.E2T6.mark 6 z + 50*Binary73.E2T6.mark 5 z ∧
    2*|z| = 1 + c + 6*Binary73.E2T6.mark 4 z +
      10*Binary73.E2T6.mark 6 z + 10*Binary73.E2T6.mark 5 z ∧
    |z| - c*|z| = 10*Binary73.E2T6.mark 5 z := by
  rw [← sq_abs]
  unfold Binary73.E2T6.Side at h
  unfold Binary73.E2T6.mark
  rcases h with ⟨hc,hz | hz | hz⟩ | ⟨hc,hz | hz⟩ <;>
    rw [hc,hz] <;> norm_num

/-- Twice the sizes of the two sides, as sums of 1 ± εχ. -/
theorem four_each (r : Fin 7) (ε : ℤ) :
    (∑ x, (1 + ε * Binary73.FZero.chi r.succ x)) = 8 ∧
    (∑ x, (1 - ε * Binary73.FZero.chi r.succ x)) = 8 := by
  have ones : (∑ _ : Fin 8, (1 : ℤ)) = 8 := by norm_num
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,ones,← Finset.mul_sum,
    Binary73.F2Hand99.balanced r]
  simp

theorem count_cases (u v w : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (eq : 3*u + 7*v + 5*w = 16) :
    (u = 2 ∧ v = 0 ∧ w = 2) ∨ (u = 3 ∧ v = 1 ∧ w = 0) := by
  have v2 : v ≤ 2 := by omega
  have w3 : w ≤ 3 := by omega
  interval_cases v <;> interval_cases w <;> omega

theorem masses {d : Fin 8 → ℤ} {r : Fin 7} {ε : ℤ}
    (sides : ∀ x, Binary73.E2T6.Side (d x) (ε * Binary73.FZero.chi r.succ x))
    (energy : (∑ x, d x ^ 2) = 84) :
    ((∑ x, |d x|) = 20 ∧ Binary73.E2T6.freq d 5 = 2) ∨
    ((∑ x, |d x|) = 18 ∧ Binary73.E2T6.freq d 5 = 0) := by
  have counts (m : ℤ) : 0 ≤ Binary73.E2T6.freq d m := by
    rw [Binary73.E2T6.freq_card]
    omega
  have sq : (∑ x, 2*d x^2) = ∑ x, (1 + ε * Binary73.FZero.chi r.succ x +
      30*Binary73.E2T6.mark 4 (d x) + 70*Binary73.E2T6.mark 6 (d x) +
      50*Binary73.E2T6.mark 5 (d x)) := by
    exact Finset.sum_congr rfl (fun x _ => (Binary73.E2T6.local_eq _ _ (sides x)).1)
  have ma : (∑ x, 2*|d x|) = ∑ x, (1 + ε * Binary73.FZero.chi r.succ x +
      6*Binary73.E2T6.mark 4 (d x) + 10*Binary73.E2T6.mark 6 (d x) +
      10*Binary73.E2T6.mark 5 (d x)) := by
    exact Finset.sum_congr rfl (fun x _ => (Binary73.E2T6.local_eq _ _ (sides x)).2.1)
  have base := (Binary73.E2T6.four_each r ε).1
  rw [← Finset.mul_sum,energy,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,base] at sq
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,base] at ma
  simp only [← Finset.mul_sum] at sq ma
  have eq : 3*Binary73.E2T6.freq d 4 + 7*Binary73.E2T6.freq d 6 +
      5*Binary73.E2T6.freq d 5 = 16 := by
    unfold Binary73.E2T6.freq
    omega
  have cases' := Binary73.E2T6.count_cases _ _ _ (counts 4) (counts 6) (counts 5) eq
  unfold Binary73.E2T6.freq at cases' ⊢
  omega

#check Binary73.E2T6.Profile
#check Binary73.E2T6.energy
#check Binary73.E2T6.exceptional
#check Binary73.E2T6.residue
#check Binary73.E2T6.product_index
#check Binary73.E2T6.Side
#check Binary73.E2T6.scalar_side
#check Binary73.E2T6.split_profile
#check Binary73.E2T6.mark
#check Binary73.E2T6.freq
#check Binary73.E2T6.freq_card
#check Binary73.E2T6.local_eq
#check Binary73.E2T6.four_each
#check Binary73.E2T6.count_cases
#check Binary73.E2T6.masses

#print axioms Binary73.E2T6.Profile
#print axioms Binary73.E2T6.energy
#print axioms Binary73.E2T6.exceptional
#print axioms Binary73.E2T6.residue
#print axioms Binary73.E2T6.product_index
#print axioms Binary73.E2T6.Side
#print axioms Binary73.E2T6.scalar_side
#print axioms Binary73.E2T6.split_profile
#print axioms Binary73.E2T6.mark
#print axioms Binary73.E2T6.freq
#print axioms Binary73.E2T6.freq_card
#print axioms Binary73.E2T6.local_eq
#print axioms Binary73.E2T6.four_each
#print axioms Binary73.E2T6.count_cases
#print axioms Binary73.E2T6.masses

end Binary73.E2T6
