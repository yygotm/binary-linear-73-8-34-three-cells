import Binary73.FZero49
import Binary73.HeavyRow51
import Binary73.F2Plane99

/- One exceptional E coefficient. The pointwise bound on the differences
   follows from their total absolute mass, with no weight hypothesis. -/
namespace Binary73.E1T7
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def Profile (d : Fin 8 → ℤ) (a : Fin 8) : Prop :=
  (Binary73.FZero.transform d a = 6 ∨ Binary73.FZero.transform d a = -6) ∧
  ∀ i, i ≠ a →
    Binary73.FZero.transform d i = 10 ∨ Binary73.FZero.transform d i = -10

theorem energy {d : Fin 8 → ℤ} {a : Fin 8}
    (h : Binary73.E1T7.Profile d a) : (∑ x, d x ^ 2) = 92 := by
  unfold Binary73.E1T7.Profile at h
  have sq (i : Fin 8) : Binary73.FZero.transform d i ^ 2 =
      100 - (if i = a then 64 else 0) := by
    by_cases ia : i = a
    · subst i
      rcases h.1 with t | t <;> rw [t] <;> norm_num
    rw [if_neg ia]
    rcases h.2 i ia with t | t <;> rw [t] <;> norm_num
  have spike : (∑ i : Fin 8, if i = a then (64 : ℤ) else 0) = 64 := by simp
  have base : (∑ _ : Fin 8, (100 : ℤ)) = 800 := by norm_num
  have eq := Binary73.Trunk51.parseval8 d
  simp_rw [sq] at eq
  rw [Finset.sum_sub_distrib,base,spike] at eq
  omega

/-- Remove the E term u from the inverse sum. Then 8*d(x)-u = 5*t,
    so d(x) = 5*(2*t - 3*d(x)) + 2*u with u = ±6. -/
theorem residue {d : Fin 8 → ℤ} {a : Fin 8}
    (h : Binary73.E1T7.Profile d a) (x : Fin 8) :
    ∃ q : ℤ, d x = 5*q + 2 ∨ d x = 5*q - 2 := by
  unfold Binary73.E1T7.Profile at h
  let u := Binary73.FZero.chi a x * Binary73.FZero.transform d a
  have hu : u = 6 ∨ u = -6 := by
    unfold u
    rcases Binary73.F2Hand99.sign_chi a x with e | e <;>
      rcases h.1 with t | t <;> rw [e,t] <;> norm_num
  have div : (5 : ℤ) ∣ ∑ i : Fin 8,
      (Binary73.FZero.chi i x * Binary73.FZero.transform d i -
        (if i = a then u else 0)) := by
    apply Finset.dvd_sum
    intro i _
    by_cases ia : i = a
    · subst i
      simp [u]
    rw [if_neg ia,sub_zero]
    have five : (5 : ℤ) ∣ Binary73.FZero.transform d i := by
      rcases h.2 i ia with t | t <;> rw [t] <;> norm_num
    exact dvd_mul_of_dvd_right five (Binary73.FZero.chi i x)
  have spike : (∑ i : Fin 8, if i = a then u else 0) = u := by simp
  rw [Finset.sum_sub_distrib,Binary73.FZero.inverse d x,spike] at div
  obtain ⟨t,ht⟩ := div
  rcases hu with e | e
  · exact ⟨2*t - 3*d x + 2, Or.inl (by omega)⟩
  · exact ⟨2*t - 3*d x - 2, Or.inr (by omega)⟩

theorem abs_floor {d : Fin 8 → ℤ} {a : Fin 8}
    (h : Binary73.E1T7.Profile d a) (x : Fin 8) : 2 ≤ |d x| := by
  obtain ⟨q,hq⟩ := Binary73.E1T7.residue h x
  by_contra bad
  have b := abs_le.mp (show |d x| ≤ 1 by omega)
  rcases lt_trichotomy q 0 with t | t | t <;> omega

/-- The eight nonnegative excesses |d(x)|-2 have sum at most four. -/
theorem abs_ceiling {d : Fin 8 → ℤ} {a : Fin 8}
    (h : Binary73.E1T7.Profile d a) (budget : (∑ x, |d x|) ≤ 20)
    (x : Fin 8) : |d x| ≤ 6 := by
  have nn (i : Fin 8) : 0 ≤ |d i| - 2 := sub_nonneg.mpr (Binary73.E1T7.abs_floor h i)
  have le := Finset.single_le_sum (f := fun i => |d i| - 2)
    (fun i _ => nn i) (Finset.mem_univ x)
  have base : (∑ _ : Fin 8, (2 : ℤ)) = 16 := by norm_num
  rw [Finset.sum_sub_distrib,base] at le
  omega

theorem values {d : Fin 8 → ℤ} {a : Fin 8}
    (h : Binary73.E1T7.Profile d a) (budget : (∑ x, |d x|) ≤ 20) (x : Fin 8) :
    d x = 2 ∨ d x = -2 ∨ d x = 3 ∨ d x = -3 := by
  have b := abs_le.mp (Binary73.E1T7.abs_ceiling h budget x)
  obtain ⟨q,hq⟩ := Binary73.E1T7.residue h x
  have qr : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  rcases qr with t | t | t <;> rw [t] at hq <;> omega

theorem impossible {d : Fin 8 → ℤ} {a : Fin 8}
    (h : Binary73.E1T7.Profile d a) (budget : (∑ x, |d x|) ≤ 20) : False := by
  have sq (x : Fin 8) : d x ^ 2 ≤ 9 := by
    rcases Binary73.E1T7.values h budget x with t | t | t | t <;> rw [t] <;> norm_num
  have le := Finset.sum_le_sum (s := Finset.univ) (fun x _ => sq x)
  have base : (∑ _ : Fin 8, (9 : ℤ)) = 72 := by norm_num
  rw [Binary73.E1T7.energy h,base] at le
  omega

#check Binary73.E1T7.Profile
#check Binary73.E1T7.energy
#check Binary73.E1T7.residue
#check Binary73.E1T7.abs_floor
#check Binary73.E1T7.abs_ceiling
#check Binary73.E1T7.values
#check Binary73.E1T7.impossible

#print axioms Binary73.E1T7.Profile
#print axioms Binary73.E1T7.energy
#print axioms Binary73.E1T7.residue
#print axioms Binary73.E1T7.abs_floor
#print axioms Binary73.E1T7.abs_ceiling
#print axioms Binary73.E1T7.values
#print axioms Binary73.E1T7.impossible

end Binary73.E1T7
