import Binary73.HeavyRow51

/- Case (2,0,6), by hand. All functions are symbolic.
   The frequency of the affine plane is obtained by inversion. -/
namespace Binary73.F2Hand99
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open FZero (chi transform)
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev Vec := Fin 8 → ℤ

def IsSign (e : Vec) : Prop := ∀ t, e t = 1 ∨ e t = -1
def Ternary (q : Vec) : Prop := ∀ x, q x = -1 ∨ q x = 0 ∨ q x = 1
def supportBit (q : Vec) : Vec := fun x => q x ^ 2

theorem transpose_sum (v : Vec) (t : Fin 8) :
    (∑ x, chi x t * v x) = transform v t := by
  unfold transform
  apply Finset.sum_congr rfl
  intro x _
  have h : chi x t = chi t x := by
    unfold chi
    rw [Nat.and_comm x.val t.val]
  rw [h]

theorem sign_chi (i x : Fin 8) : chi i x = 1 ∨ chi i x = -1 := by
  unfold chi
  split <;> simp

theorem dc (v : Vec) : transform v 0 = ∑ x, v x := by
  have h (x : Fin 8) : chi 0 x = 1 := by simp [chi,countBits]
  simp only [transform,h,one_mul]

theorem balanced (j : Fin 7) : (∑ x : Fin 8, chi j.succ x) = 0 := by
  have zero (x : Fin 8) : chi x 0 = 1 := by simp [chi,countBits]
  have nz : j.succ ≠ (0 : Fin 8) := Fin.succ_ne_zero j
  have h := FZero.ortho j.succ 0
  rw [if_neg nz] at h
  have eq := transpose_sum (fun _ => 1) j.succ
  simp only [zero,mul_one] at h
  simp only [transform,mul_one] at eq
  exact eq.symm.trans h

/-- If W e = 4 q then W q = 2 e, with the same character convention. -/
theorem back_four {e q : Vec} (hq : ∀ x, transform e x = 4 * q x) (i : Fin 8) :
    transform q i = 2 * e i := by
  have h := FZero.inverse e i
  rw [transpose_sum] at h
  have eq : transform (transform e) i = 4 * transform q i := by
    change (∑ x, chi i x * transform e x) = 4 * ∑ x, chi i x * q x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [hq x]
    ring
  rw [eq] at h
  omega

theorem four_mass {q e : Vec} (bits : IsSign e) (back : ∀ t, transform q t = 2 * e t) :
    (∑ x, supportBit q x) = 4 := by
  have sq (t) : transform q t ^ 2 = 4 := by
    rw [back t]
    rcases bits t with ht | ht <;> rw [ht] <;> norm_num
  have h := parseval8 q
  simp_rw [sq] at h
  have card : (∑ _ : Fin 8, (4 : ℤ)) = 32 := by norm_num
  rw [card] at h
  unfold supportBit
  omega

/-- (chi-1)(q^2-q) is divisible by four pointwise. Both Wq values
    are twice a sign, so subtracting the zero frequency costs a multiple of four. -/
theorem four_dvd {q e : Vec} (bits : IsSign e) (small : Ternary q)
    (back : ∀ t, transform q t = 2 * e t) (i : Fin 8) :
    (4 : ℤ) ∣ transform (supportBit q) i := by
  have h : (4 : ℤ) ∣ ∑ x,
      ((chi i x * supportBit q x - supportBit q x) - (chi i x * q x - q x)) := by
    apply Finset.dvd_sum
    intro x _
    unfold supportBit
    rcases small x with hx | hx | hx <;> rcases sign_chi i x with hc | hc <;>
      rw [hx,hc] <;> norm_num
  simp only [Finset.sum_sub_distrib] at h
  change (4 : ℤ) ∣ ((transform (supportBit q) i - ∑ x, supportBit q x) -
    (transform q i - ∑ x, q x)) at h
  rw [four_mass bits back, ← dc q, back i, back 0] at h
  have hi := bits i
  have hz := bits 0
  omega

/-- A four-point indicator with all Fourier coefficients divisible by four
    is exactly a character half-space. The normal has nonzero index. -/
theorem four_plane (w : Vec) (bit : ∀ x, w x = 0 ∨ w x = 1)
    (mass : (∑ x, w x) = 4) (div : ∀ t, (4 : ℤ) ∣ transform w t) :
    ∃ j : Fin 7, ∃ r : ℤ, (r = 1 ∨ r = -1) ∧
      ∀ x, 2 * w x = 1 + r * chi j.succ x := by
  have existsFreq : ∃ j : Fin 7, transform w j.succ ≠ 0 := by
    by_contra! allZero
    have inv := FZero.inverse w 0
    rw [Fin.sum_univ_succ,dc,mass,show chi 0 0 = 1 from rfl] at inv
    simp only [allZero,mul_zero,Finset.sum_const_zero,add_zero,one_mul] at inv
    omega
  obtain ⟨j,ne⟩ := existsFreq
  have chooseSign : ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ 4 ≤ r * transform w j.succ := by
    have h := div j.succ
    by_cases hp : 0 < transform w j.succ
    · exact ⟨1,Or.inl rfl,by rw [one_mul]; omega⟩
    · exact ⟨-1,Or.inr rfl,by rw [neg_one_mul]; omega⟩
  obtain ⟨r,hr,large⟩ := chooseSign
  refine ⟨j,r,hr,?_⟩
  let gap (x : Fin 8) := 2 * w x - (1 + r * chi j.succ x)
  have point (x : Fin 8) :
      gap x ^ 2 = 2 + (2*r) * chi j.succ x - (4*r) * (chi j.succ x * w x) := by
    unfold gap
    rcases bit x with hx | hx <;> rcases sign_chi j.succ x with hc | hc <;>
      rcases hr with he | he <;> rw [hx,hc,he] <;> norm_num
  have calcSum : (∑ x, gap x ^ 2) = 16 - 4 * (r * transform w j.succ) := by
    simp_rw [point]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,balanced j]
    change (∑ _ : Fin 8, (2 : ℤ)) + 2*r*0 - 4*r*transform w j.succ = _
    rw [show (∑ _ : Fin 8, (2 : ℤ)) = 16 by norm_num]
    ring
  intro x
  have le := Finset.single_le_sum (f := fun y => gap y ^ 2) (fun y _ => sq_nonneg (gap y))
    (Finset.mem_univ x)
  have hz : gap x ^ 2 ≤ 0 := by omega
  have h0 : gap x = 0 := sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))
  exact sub_eq_zero.mp h0

/-- An even spectrum bounded by eight off zero and total mass twenty
    allows mass at most fourteen on either affine half. -/
theorem half_bound (s w : Vec) (total : transform s 0 = 20)
    (cap : ∀ j : Fin 7, -8 ≤ transform s j.succ ∧ transform s j.succ ≤ 8)
    (plane : ∃ j : Fin 7, ∃ r : ℤ, (r = 1 ∨ r = -1) ∧
      ∀ x, 2 * w x = 1 + r * chi j.succ x) :
    (∑ x, w x * s x) ≤ 14 := by
  obtain ⟨j,r,hr,eq⟩ := plane
  have point (x : Fin 8) :
      2 * (w x * s x) = s x + r * (chi j.succ x * s x) := by
    rw [← mul_assoc,eq x]
    ring
  have h : 2 * (∑ x, w x * s x) = transform s 0 + r * transform s j.succ := by
    rw [Finset.mul_sum,dc]
    simp_rw [point]
    rw [Finset.sum_add_distrib,← Finset.mul_sum] <;> rfl
  rw [total] at h
  have hc := cap j
  rcases hr with he | he <;> rw [he] at h <;> omega

#check transpose_sum
#check sign_chi
#check dc
#check balanced
#check back_four
#check four_mass
#check four_dvd
#check four_plane
#check half_bound
#print axioms transpose_sum
#print axioms sign_chi
#print axioms dc
#print axioms balanced
#print axioms back_four
#print axioms four_mass
#print axioms four_dvd
#print axioms four_plane
#print axioms half_bound
end Binary73.F2Hand99
