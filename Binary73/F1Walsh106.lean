import Binary73.BitRows
import Binary73.FZero49
import Binary73.HeavyRow51
import Binary73.F2Plane99

/- One e-row for (1,0,7). The two-point estimate needs only the
   absolute bound on nonconstant even coefficients. -/
namespace Binary73.F1T7
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The unscaled Walsh transform of the differences is -2 times the
    quintet score. The exceptional position is the unique F site. -/
def OddProfile (d : Fin 8 → ℤ) (a : Fin 8) : Prop :=
  (Binary73.FZero.transform d a = 2 ∨ Binary73.FZero.transform d a = -2) ∧
  ∀ i : Fin 8, i ≠ a →
    Binary73.FZero.transform d i = 10 ∨ Binary73.FZero.transform d i = -10

theorem odd_energy {d : Fin 8 → ℤ} {a : Fin 8}
    (odd : Binary73.F1T7.OddProfile d a) :
    (∑ x, d x ^ 2) = 88 := by
  unfold Binary73.F1T7.OddProfile at odd
  have term (i : Fin 8) :
      Binary73.FZero.transform d i ^ 2 = 100 - (if i = a then 96 else 0) := by
    by_cases h : i = a
    · subst i
      rcases odd.1 with t | t <;> rw [t] <;> norm_num
    rw [if_neg h]
    rcases odd.2 i h with t | t <;> rw [t] <;> norm_num
  have spike : (∑ i : Fin 8, if i = a then (96 : ℤ) else 0) = 96 := by simp
  have base : (∑ _ : Fin 8, (100 : ℤ)) = 800 := by norm_num
  have h := Binary73.Trunk51.parseval8 d
  simp_rw [term] at h
  rw [Finset.sum_sub_distrib, base, spike] at h
  omega

/-- Invert modulo five, isolating exactly one nonzero summand. -/
theorem odd_residue {d : Fin 8 → ℤ} {a : Fin 8}
    (odd : Binary73.F1T7.OddProfile d a) (x : Fin 8) :
    ∃ q : ℤ, d x = 5*q + 1 ∨ d x = 5*q - 1 := by
  unfold Binary73.F1T7.OddProfile at odd
  let u := Binary73.FZero.chi a x * Binary73.FZero.transform d a
  have hu : u = 2 ∨ u = -2 := by
    unfold u
    rcases Binary73.F2Hand99.sign_chi a x with h | h <;>
      rcases odd.1 with t | t <;> rw [h,t] <;> norm_num
  have div : (5 : ℤ) ∣ ∑ i : Fin 8,
      (Binary73.FZero.chi i x * Binary73.FZero.transform d i -
        (if i = a then u else 0)) := by
    apply Finset.dvd_sum
    intro i _
    by_cases h : i = a
    · subst i
      simp [u]
    rw [if_neg h,sub_zero]
    have five : (5 : ℤ) ∣ Binary73.FZero.transform d i := by
      rcases odd.2 i h with t | t <;> rw [t] <;> norm_num
    exact dvd_mul_of_dvd_right five _
  have spike : (∑ i : Fin 8, if i = a then u else 0) = u := by simp
  rw [Finset.sum_sub_distrib,Binary73.FZero.inverse d x,spike] at div
  obtain ⟨t,ht⟩ := div
  rcases hu with h | h
  · exact ⟨2*t - 3*d x + 1, Or.inr (by omega)⟩
  · exact ⟨2*t - 3*d x - 1, Or.inl (by omega)⟩

/-- For different points the two sums add up to at most 11.
    On the diagonal the same estimate gives s(x) ≤ 9. -/
theorem two_points (s : Fin 8 → ℤ) (dc : Binary73.FZero.transform s 0 = 20)
    (off : ∀ j : Fin 7, -8 ≤ Binary73.FZero.transform s j.succ ∧
      Binary73.FZero.transform s j.succ ≤ 8) (x y : Fin 8) :
    8*s x + 8*s y ≤ 88 + 8 * (if x = y then 8 else 0) := by
  have term (i : Fin 8) :
      Binary73.FZero.chi i x * Binary73.FZero.transform s i +
      Binary73.FZero.chi i y * Binary73.FZero.transform s i ≤
      8 + 8 * (Binary73.FZero.chi i x * Binary73.FZero.chi i y) +
        (if i = 0 then 24 else 0) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · have one (t : Fin 8) : Binary73.FZero.chi 0 t = 1 := by
        simp [Binary73.FZero.chi,Binary73.countBits]
      rw [one x,one y,dc] <;> norm_num
    · rw [if_neg (Fin.succ_ne_zero j)]
      have b := off j
      rcases Binary73.F2Hand99.sign_chi j.succ x with hx | hx <;>
        rcases Binary73.F2Hand99.sign_chi j.succ y with hy | hy <;>
        rw [hx,hy] <;> norm_num <;> omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)
  have spike : (∑ i : Fin 8, if i = 0 then (24 : ℤ) else 0) = 24 := by simp
  have base : (∑ _ : Fin 8, (8 : ℤ)) = 64 := by norm_num
  simp only [Finset.sum_add_distrib] at h
  rw [Binary73.FZero.inverse s x,Binary73.FZero.inverse s y,
    base,← Finset.mul_sum,Binary73.FZero.ortho x y,spike] at h
  omega

/-- If one sum reaches nine, every other sum is at most two.
    The residue and parity force those seven sums to be one. -/
theorem small_sums {d s : Fin 8 → ℤ} {a : Fin 8}
    (odd : Binary73.F1T7.OddProfile d a)
    (fits : ∀ x, |d x| ≤ s x ∧ (s x - d x) % 2 = 0)
    (dc : Binary73.FZero.transform s 0 = 20)
    (off : ∀ j : Fin 7, -8 ≤ Binary73.FZero.transform s j.succ ∧
      Binary73.FZero.transform s j.succ ≤ 8) (x : Fin 8) : s x ≤ 8 := by
  by_contra big
  have bound (y : Fin 8) : s y ≤ 1 + (if y = x then 8 else 0) := by
    have p := Binary73.F1T7.two_points s dc off y x
    by_cases h : y = x
    · rw [if_pos h] at p ⊢
      subst y
      omega
    rw [if_neg h] at p ⊢
    have b := abs_le.mp (fits y).1
    have parity := (fits y).2
    obtain ⟨q,hq⟩ := Binary73.F1T7.odd_residue odd y
    have q0 : q = 0 := by omega
    rw [q0] at hq
    omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => bound y)
  have spike : (∑ y : Fin 8, if y = x then (8 : ℤ) else 0) = 8 := by simp
  have ones : (∑ _ : Fin 8, (1 : ℤ)) = 8 := by norm_num
  rw [Finset.sum_add_distrib,ones,spike,← Binary73.F2Hand99.dc s,dc] at h
  omega

/-- At |d| = 1,4,6 the minimum losses are 0,6,0, respectively.
    Increasing the integral sum by one increases the loss by seven. -/
theorem loss_gap (v m : ℤ) (fit : |v| ≤ m) (small : m ≤ 8)
    (res : ∃ q : ℤ, v = 5*q + 1 ∨ v = 5*q - 1) :
    0 ≤ 7*m - 6 - v^2 ∧ (7*m - 6 - v^2 = 0 ∨ 6 ≤ 7*m - 6 - v^2) := by
  have b := abs_le.mp fit
  obtain ⟨q,hq⟩ := res
  have qr : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  have vals : v = 1 ∨ v = -1 ∨ v = 4 ∨ v = -4 ∨ v = 6 ∨ v = -6 := by
    rcases qr with t|t|t <;> rw [t] at hq <;> omega
  rcases vals with h|h|h|h|h|h <;> subst v <;> norm_num at b ⊢ <;> omega

theorem impossible {d s : Fin 8 → ℤ} {a : Fin 8}
    (odd : Binary73.F1T7.OddProfile d a)
    (fits : ∀ x, |d x| ≤ s x ∧ (s x - d x) % 2 = 0)
    (dc : Binary73.FZero.transform s 0 = 20)
    (off : ∀ j : Fin 7, -8 ≤ Binary73.FZero.transform s j.succ ∧
      Binary73.FZero.transform s j.succ ≤ 8) : False := by
  let g (x : Fin 8) := 7*s x - 6 - (d x)^2
  have gap (x : Fin 8) : 0 ≤ g x ∧ (g x = 0 ∨ 6 ≤ g x) :=
    Binary73.F1T7.loss_gap (d x) (s x) (fits x).1
      (Binary73.F1T7.small_sums odd fits dc off x) (Binary73.F1T7.odd_residue odd x)
  have mass : (∑ x, s x) = 20 := (Binary73.F2Hand99.dc s).symm.trans dc
  have total : (∑ x, g x) = 4 := by
    unfold g
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      mass,Binary73.F1T7.odd_energy odd]
    norm_num
  have zero (x : Fin 8) : g x = 0 := by
    have le := Finset.single_le_sum (f := g) (fun i _ => (gap i).1) (Finset.mem_univ x)
    rw [total] at le
    exact (gap x).2.resolve_right (by omega)
  have eq : (∑ x, g x) = 0 := Finset.sum_eq_zero (fun x _ => zero x)
  omega

#check Binary73.F1T7.OddProfile
#check Binary73.F1T7.odd_energy
#check Binary73.F1T7.odd_residue
#check Binary73.F1T7.two_points
#check Binary73.F1T7.small_sums
#check Binary73.F1T7.loss_gap
#check Binary73.F1T7.impossible

#print axioms Binary73.F1T7.OddProfile
#print axioms Binary73.F1T7.odd_energy
#print axioms Binary73.F1T7.odd_residue
#print axioms Binary73.F1T7.two_points
#print axioms Binary73.F1T7.small_sums
#print axioms Binary73.F1T7.loss_gap
#print axioms Binary73.F1T7.impossible

end Binary73.F1T7
