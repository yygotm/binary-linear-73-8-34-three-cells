import Binary73.FZero49
import Binary73.HeavyRow51
import Binary73.F2Plane99
import Binary73.F1Walsh107
import Binary73.E3Walsh110
import Binary73.F1E2Walsh111

/- One odd spectrum. The four exceptional frequencies are distinct.
   All pointwise products refer to the same transform. -/
namespace Binary73.E4T4
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Profile (d : Fin 8 → ℤ) (a b c f : Fin 8) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ f ∧ b ≠ c ∧ b ≠ f ∧ c ≠ f ∧
  (Binary73.FZero.transform d a = 6 ∨ Binary73.FZero.transform d a = -6) ∧
  (Binary73.FZero.transform d b = 6 ∨ Binary73.FZero.transform d b = -6) ∧
  (Binary73.FZero.transform d c = 6 ∨ Binary73.FZero.transform d c = -6) ∧
  (Binary73.FZero.transform d f = 6 ∨ Binary73.FZero.transform d f = -6) ∧
  ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ f →
    Binary73.FZero.transform d i = 10 ∨ Binary73.FZero.transform d i = -10

theorem energy {d : Fin 8 → ℤ} {a b c f : Fin 8}
    (h : Binary73.E4T4.Profile d a b c f) : (∑ x, d x ^ 2) = 68 := by
  unfold Binary73.E4T4.Profile at h
  obtain ⟨ab,ac,af,bc,bf,cf,ha,hb,hc,hf,rest⟩ := h
  have sq (i : Fin 8) : Binary73.FZero.transform d i ^ 2 =
      100 - (if i = a then 64 else 0) - (if i = b then 64 else 0) -
        (if i = c then 64 else 0) - (if i = f then 64 else 0) := by
    by_cases ia : i = a
    · subst i
      rcases ha with t | t <;> rw [t] <;> norm_num [ab,ac,af]
    by_cases ib : i = b
    · subst i
      rcases hb with t | t <;> rw [t] <;> norm_num [Ne.symm ab,bc,bf]
    by_cases ic : i = c
    · subst i
      rcases hc with t | t <;> rw [t] <;> norm_num [Ne.symm ac,Ne.symm bc,cf]
    by_cases ifreq : i = f
    · subst i
      rcases hf with t | t <;> rw [t] <;> norm_num [Ne.symm af,Ne.symm bf,Ne.symm cf]
    rcases rest i ia ib ic ifreq with t | t <;> rw [t] <;> norm_num [ia,ib,ic,ifreq]
  have spike (j : Fin 8) : (∑ i : Fin 8, if i = j then (64 : ℤ) else 0) = 64 := by simp
  have base : (∑ _ : Fin 8, (100 : ℤ)) = 800 := by norm_num
  have p := Binary73.Trunk51.parseval8 d
  simp_rw [sq] at p
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,base,spike a,spike b,spike c,spike f] at p
  omega

theorem exceptional {d : Fin 8 → ℤ} {a b c f : Fin 8}
    (h : Binary73.E4T4.Profile d a b c f) (x : Fin 8) :
    (Binary73.F1E1.term d a x = 6 ∨ Binary73.F1E1.term d a x = -6) ∧
    (Binary73.F1E1.term d b x = 6 ∨ Binary73.F1E1.term d b x = -6) ∧
    (Binary73.F1E1.term d c x = 6 ∨ Binary73.F1E1.term d c x = -6) ∧
    (Binary73.F1E1.term d f x = 6 ∨ Binary73.F1E1.term d f x = -6) := by
  unfold Binary73.E4T4.Profile at h
  obtain ⟨_,_,_,_,_,_,ha,hb,hc,hf,_⟩ := h
  have one (i : Fin 8)
      (hi : Binary73.FZero.transform d i = 6 ∨ Binary73.FZero.transform d i = -6) :
      Binary73.F1E1.term d i x = 6 ∨ Binary73.F1E1.term d i x = -6 := by
    unfold Binary73.F1E1.term
    rcases Binary73.F2Hand99.sign_chi i x with e | e <;>
      rcases hi with t | t <;> rw [e,t] <;> norm_num
  exact ⟨one a ha,one b hb,one c hc,one f hf⟩

/-- Remove precisely the four E summands from the inverse transform. -/
theorem residue {d : Fin 8 → ℤ} {a b c f : Fin 8}
    (h : Binary73.E4T4.Profile d a b c f) (x : Fin 8) :
    (5 : ℤ) ∣ 8*d x - Binary73.F1E1.term d a x - Binary73.F1E1.term d b x -
      Binary73.F1E1.term d c x - Binary73.F1E1.term d f x := by
  unfold Binary73.E4T4.Profile at h
  obtain ⟨ab,ac,af,bc,bf,cf,_,_,_,_,rest⟩ := h
  have div : (5 : ℤ) ∣ ∑ i : Fin 8,
      (Binary73.F1E1.term d i x -
        (if i = a then Binary73.F1E1.term d a x else 0) -
        (if i = b then Binary73.F1E1.term d b x else 0) -
        (if i = c then Binary73.F1E1.term d c x else 0) -
        (if i = f then Binary73.F1E1.term d f x else 0)) := by
    apply Finset.dvd_sum
    intro i _
    by_cases ia : i = a
    · subst i
      simp [ab,ac,af]
    by_cases ib : i = b
    · subst i
      simp [Ne.symm ab,bc,bf]
    by_cases ic : i = c
    · subst i
      simp [Ne.symm ac,Ne.symm bc,cf]
    by_cases ifreq : i = f
    · subst i
      simp [Ne.symm af,Ne.symm bf,Ne.symm cf]
    rw [if_neg ia,if_neg ib,if_neg ic,if_neg ifreq,
      sub_zero,sub_zero,sub_zero,sub_zero]
    have five : (5 : ℤ) ∣ Binary73.FZero.transform d i := by
      rcases rest i ia ib ic ifreq with t | t <;> rw [t] <;> norm_num
    exact dvd_mul_of_dvd_right five (Binary73.FZero.chi i x)
  have spike (j : Fin 8) : (∑ i : Fin 8, if i = j then Binary73.F1E1.term d j x else 0)
      = Binary73.F1E1.term d j x := by simp
  have inv : (∑ i, Binary73.F1E1.term d i x) = 8 * d x := Binary73.FZero.inverse d x
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,inv,spike a,spike b,spike c,spike f] at div
  exact div

/-- Odd number of negative signs among four terms of magnitude six. -/
def oddProduct (u v w t : ℤ) : ℤ := if u*v*w*t = -1296 then 1 else 0

/-- Local congruences for one integer difference. R is the sum of the four terms. -/
theorem scalar_residue (z R : ℤ) (cap : |z| ≤ 6)
    (div : (5 : ℤ) ∣ 8*z - R) :
    ((R = 24 ∨ R = -24) → |z| = 2 ∨ |z| = 3) ∧
    ((R = 12 ∨ R = -12) → |z| = 1 ∨ |z| = 4 ∨ |z| = 6) ∧
    (R = 0 → |z| = 0 ∨ |z| = 5) := by
  obtain ⟨lo,hi⟩ := abs_le.mp cap
  obtain ⟨k,hk⟩ := div
  refine ⟨?_,?_,?_⟩
  · rintro (rfl | rfl) <;> interval_cases z <;> norm_num at hk ⊢ <;> omega
  · rintro (rfl | rfl) <;> interval_cases z <;> norm_num at hk ⊢ <;> omega
  · rintro rfl
    interval_cases z <;> norm_num at hk ⊢ <;> omega

/-- Twice the right hand side of the mass identity at a point is
    (u+v+w+t)^2. The six mixed terms vanish upon summation. -/
theorem local_data (z u v w t : ℤ) (cap : |z| ≤ 6)
    (hu : u = 6 ∨ u = -6) (hv : v = 6 ∨ v = -6)
    (hw : w = 6 ∨ w = -6) (ht : t = 6 ∨ t = -6)
    (div : (5 : ℤ) ∣ 8*z - u - v - w - t) :
    72 * (z^2 - 10 * (Binary73.F1E2.largeBit z * |z|) + 25 * Binary73.F1E2.largeBit z) =
      72 + u*v + u*w + u*t + v*w + v*t + w*t ∧
    (2 : ℤ) ∣ Binary73.F1E2.largeBit z - z - Binary73.E4T4.oddProduct u v w t := by
  have hd : (5 : ℤ) ∣ 8*z - (u+v+w+t) := by
    rw [show 8*z - (u+v+w+t) = 8*z - u - v - w - t by ring]
    exact div
  obtain ⟨same,odd,even⟩ := Binary73.E4T4.scalar_residue z (u+v+w+t) cap hd
  have parity : (2 : ℤ) ∣ |z| - z := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
      simp
    · rw [abs_of_nonpos h]
      exact ⟨-z,by ring⟩
  have shape :
      (72 + u*v + u*w + u*t + v*w + v*t + w*t = 288 ∧
        Binary73.E4T4.oddProduct u v w t = 0 ∧ (u+v+w+t = 24 ∨ u+v+w+t = -24)) ∨
      (72 + u*v + u*w + u*t + v*w + v*t + w*t = 72 ∧
        Binary73.E4T4.oddProduct u v w t = 1 ∧ (u+v+w+t = 12 ∨ u+v+w+t = -12)) ∨
      (72 + u*v + u*w + u*t + v*w + v*t + w*t = 0 ∧
        Binary73.E4T4.oddProduct u v w t = 0 ∧ u+v+w+t = 0) := by
    rcases hu with i | i <;> rcases hv with j | j <;> rcases hw with k | k <;>
      rcases ht with l | l <;> rw [i,j,k,l] <;> norm_num [Binary73.E4T4.oddProduct]
  rw [← sq_abs]
  unfold Binary73.F1E2.largeBit
  rcases shape with ⟨rhs,bit,h⟩ | ⟨rhs,bit,h⟩ | ⟨rhs,bit,h⟩
  · rcases same h with hz | hz <;> rw [hz] at parity <;>
      rw [rhs,bit,hz] <;> norm_num <;> omega
  · rcases odd h with hz | hz | hz <;> rw [hz] at parity <;>
      rw [rhs,bit,hz] <;> norm_num <;> omega
  · rcases even h with hz | hz <;> rw [hz] at parity <;>
      rw [rhs,bit,hz] <;> norm_num <;> omega

/-- Orthogonality gives the same relation for both possible ranks
    of the three relative characters. -/
theorem mass_identity {d : Fin 8 → ℤ} {a b c f : Fin 8}
    (h : Binary73.E4T4.Profile d a b c f) (cap : ∀ x, |d x| ≤ 6) :
    2 * (∑ x, Binary73.F1E2.largeBit (d x) * |d x|) =
      12 + 5 * ∑ x, Binary73.F1E2.largeBit (d x) := by
  have data := h
  unfold Binary73.E4T4.Profile at data
  obtain ⟨ab,ac,af,bc,bf,cf,_,_,_,_,_⟩ := data
  have eq : (∑ x, 72 * (d x ^ 2 - 10 * (Binary73.F1E2.largeBit (d x) * |d x|) +
      25 * Binary73.F1E2.largeBit (d x))) =
      ∑ x, (72 + Binary73.F1E1.term d a x * Binary73.F1E1.term d b x +
        Binary73.F1E1.term d a x * Binary73.F1E1.term d c x +
        Binary73.F1E1.term d a x * Binary73.F1E1.term d f x +
        Binary73.F1E1.term d b x * Binary73.F1E1.term d c x +
        Binary73.F1E1.term d b x * Binary73.F1E1.term d f x +
        Binary73.F1E1.term d c x * Binary73.F1E1.term d f x) := by
    apply Finset.sum_congr rfl
    intro x _
    obtain ⟨ha,hb,hc,hf⟩ := Binary73.E4T4.exceptional h x
    exact (Binary73.E4T4.local_data (d x) _ _ _ _ (cap x) ha hb hc hf
      (Binary73.E4T4.residue h x)).1
  have base : (∑ _ : Fin 8, (72 : ℤ)) = 576 := by norm_num
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Binary73.E4T4.energy h,base,Binary73.E3T5.cross_zero d ab,
    Binary73.E3T5.cross_zero d ac,Binary73.E3T5.cross_zero d af,
    Binary73.E3T5.cross_zero d bc,Binary73.E3T5.cross_zero d bf,
    Binary73.E3T5.cross_zero d cf] at eq
  omega

theorem alternatives {d : Fin 8 → ℤ} {a b c f : Fin 8}
    (h : Binary73.E4T4.Profile d a b c f) (cap : ∀ x, |d x| ≤ 6)
    (budget : (∑ x, |d x|) ≤ 20) :
    ((∑ x, Binary73.F1E2.largeBit (d x)) = 2 ∧
      (∑ x, Binary73.F1E2.largeBit (d x) * |d x|) = 11) ∨
    ((∑ x, Binary73.F1E2.largeBit (d x)) = 4 ∧
      (∑ x, Binary73.F1E2.largeBit (d x) * |d x|) = 16) := by
  have le (x : Fin 8) : Binary73.F1E2.largeBit (d x) * |d x| ≤ |d x| ∧
      Binary73.F1E2.largeBit (d x) * |d x| ≤ 6 * Binary73.F1E2.largeBit (d x) := by
    rcases Binary73.F1E2.high_bit (d x) with e | e
    · rw [e,zero_mul,mul_zero]
      exact ⟨abs_nonneg _,le_rfl⟩
    · rw [e,one_mul,mul_one]
      exact ⟨le_rfl,cap x⟩
  have l := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (le x).1)
  have u := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (le x).2)
  rw [← Finset.mul_sum] at u
  have eq := Binary73.E4T4.mass_identity h cap
  have arith (m L : ℤ) (idn : 2*L = 12 + 5*m) (lim : L ≤ 20) (pts : L ≤ 6*m) :
      (m = 2 ∧ L = 11) ∨ (m = 4 ∧ L = 16) := by
    have lo : 2 ≤ m := by omega
    have hi : m ≤ 5 := by omega
    interval_cases m <;> omega
  exact arith _ _ eq (le_trans l budget) u

#check Binary73.E4T4.Profile
#check Binary73.E4T4.energy
#check Binary73.E4T4.exceptional
#check Binary73.E4T4.residue
#check Binary73.E4T4.oddProduct
#check Binary73.E4T4.scalar_residue
#check Binary73.E4T4.local_data
#check Binary73.E4T4.mass_identity
#check Binary73.E4T4.alternatives

#print axioms Binary73.E4T4.Profile
#print axioms Binary73.E4T4.energy
#print axioms Binary73.E4T4.exceptional
#print axioms Binary73.E4T4.residue
#print axioms Binary73.E4T4.oddProduct
#print axioms Binary73.E4T4.scalar_residue
#print axioms Binary73.E4T4.local_data
#print axioms Binary73.E4T4.mass_identity
#print axioms Binary73.E4T4.alternatives

end Binary73.E4T4
