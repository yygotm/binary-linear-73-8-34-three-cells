import Binary73.FZero49
import Binary73.HeavyRow51
import Binary73.F2Plane99
import Binary73.F1Walsh107
import Binary73.E2Walsh109
import Binary73.E3Walsh110

/- One F coefficient and two E coefficients in the same odd spectrum.
   All pointwise products refer to the same transform. -/
namespace Binary73.F1E2
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Profile (d : Fin 8 → ℤ) (a b c : Fin 8) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  (Binary73.FZero.transform d a = 2 ∨ Binary73.FZero.transform d a = -2) ∧
  (Binary73.FZero.transform d b = 6 ∨ Binary73.FZero.transform d b = -6) ∧
  (Binary73.FZero.transform d c = 6 ∨ Binary73.FZero.transform d c = -6) ∧
  ∀ i, i ≠ a → i ≠ b → i ≠ c →
    Binary73.FZero.transform d i = 10 ∨ Binary73.FZero.transform d i = -10

theorem energy {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.F1E2.Profile d a b c) : (∑ x, d x ^ 2) = 72 := by
  unfold Binary73.F1E2.Profile at h
  obtain ⟨ab,ac,bc,ha,hb,hc,rest⟩ := h
  have sq (i : Fin 8) : Binary73.FZero.transform d i ^ 2 =
      100 - (if i = a then 96 else 0) - (if i = b then 64 else 0) -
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
  have first : (∑ i : Fin 8, if i = a then (96 : ℤ) else 0) = 96 := by simp
  have spike (j : Fin 8) : (∑ i : Fin 8, if i = j then (64 : ℤ) else 0) = 64 := by simp
  have base : (∑ _ : Fin 8, (100 : ℤ)) = 800 := by norm_num
  have p := Binary73.Trunk51.parseval8 d
  simp_rw [sq] at p
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    base,first,spike b,spike c] at p
  omega

theorem exceptional {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.F1E2.Profile d a b c) (x : Fin 8) :
    (Binary73.F1E1.term d a x = 2 ∨ Binary73.F1E1.term d a x = -2) ∧
    (Binary73.F1E1.term d b x = 6 ∨ Binary73.F1E1.term d b x = -6) ∧
    (Binary73.F1E1.term d c x = 6 ∨ Binary73.F1E1.term d c x = -6) := by
  unfold Binary73.F1E2.Profile at h
  obtain ⟨_,_,_,ha,hb,hc,_⟩ := h
  have first : Binary73.F1E1.term d a x = 2 ∨ Binary73.F1E1.term d a x = -2 := by
    unfold Binary73.F1E1.term
    rcases Binary73.F2Hand99.sign_chi a x with e | e <;>
      rcases ha with t | t <;> rw [e,t] <;> norm_num
  have one (i : Fin 8)
      (hi : Binary73.FZero.transform d i = 6 ∨ Binary73.FZero.transform d i = -6) :
      Binary73.F1E1.term d i x = 6 ∨ Binary73.F1E1.term d i x = -6 := by
    unfold Binary73.F1E1.term
    rcases Binary73.F2Hand99.sign_chi i x with e | e <;>
      rcases hi with t | t <;> rw [e,t] <;> norm_num
  exact ⟨first,one b hb,one c hc⟩

/-- Remove precisely the F summand and the two E summands from the inverse transform. -/
theorem residue {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.F1E2.Profile d a b c) (x : Fin 8) :
    (5 : ℤ) ∣ 8*d x - Binary73.F1E1.term d a x - Binary73.F1E1.term d b x -
      Binary73.F1E1.term d c x := by
  unfold Binary73.F1E2.Profile at h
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

/-- Indicator of the sites with absolute difference at least three. -/
def largeBit (z : ℤ) : ℤ := if 3 ≤ |z| then 1 else 0

def opposite (v w : ℤ) : ℤ := if v = w then 0 else 1

theorem high_bit (z : ℤ) :
    Binary73.F1E2.largeBit z = 0 ∨ Binary73.F1E2.largeBit z = 1 := by
  unfold Binary73.F1E2.largeBit
  split <;> simp

/-- A: opposite E terms. B: E terms in phase with F. C: E terms
    in phase with one another but opposite to F. Only one integer z is split. -/
theorem residue_classes (z u v w : ℤ) (cap : |z| ≤ 6)
    (hu : u = 2 ∨ u = -2) (hv : v = 6 ∨ v = -6) (hw : w = 6 ∨ w = -6)
    (div : (5 : ℤ) ∣ 8*z - u - v - w) :
    (v ≠ w ∧ (|z| = 1 ∨ |z| = 4 ∨ |z| = 6)) ∨
    (v = w ∧ 3*u = v ∧ (|z| = 2 ∨ |z| = 3)) ∨
    (v = w ∧ 3*u = -v ∧ (|z| = 0 ∨ |z| = 5)) := by
  obtain ⟨lo,hi⟩ := abs_le.mp cap
  obtain ⟨t,ht⟩ := div
  rcases hu with i | i <;> subst u <;> rcases hv with j | j <;> subst v <;>
    rcases hw with k | k <;> subst w <;> interval_cases z <;>
    norm_num at ht ⊢ <;> omega

/-- Subtracting five from the large absolute differences leaves
    squares 1, 4, 0 on A, B, C. The high bit is parity toggled on A. -/
theorem local_data (z u v w : ℤ) (cap : |z| ≤ 6)
    (hu : u = 2 ∨ u = -2) (hv : v = 6 ∨ v = -6) (hw : w = 6 ∨ w = -6)
    (div : (5 : ℤ) ∣ 8*z - u - v - w) :
    72 * (z^2 - 10 * (Binary73.F1E2.largeBit z * |z|) + 25 * Binary73.F1E2.largeBit z) =
      108 + 6*(u*v) + 6*(u*w) + v*w ∧
    (2 : ℤ) ∣ Binary73.F1E2.largeBit z - z - Binary73.F1E2.opposite v w := by
  have cases' := Binary73.F1E2.residue_classes z u v w cap hu hv hw div
  have parity : (2 : ℤ) ∣ |z| - z := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
      simp
    · rw [abs_of_nonpos h]
      exact ⟨-z,by ring⟩
  have shape :
      (108 + 6*(u*v) + 6*(u*w) + v*w = 72 ∧ Binary73.F1E2.opposite v w = 1 ∧
        (|z| = 1 ∨ |z| = 4 ∨ |z| = 6)) ∨
      (108 + 6*(u*v) + 6*(u*w) + v*w = 288 ∧ Binary73.F1E2.opposite v w = 0 ∧
        (|z| = 2 ∨ |z| = 3)) ∨
      (108 + 6*(u*v) + 6*(u*w) + v*w = 0 ∧ Binary73.F1E2.opposite v w = 0 ∧
        (|z| = 0 ∨ |z| = 5)) := by
    rcases hu with i | i <;> rcases hv with j | j <;> rcases hw with k | k <;>
      rw [i,j,k] at cases' ⊢ <;> norm_num [Binary73.F1E2.opposite] at cases' ⊢ <;>
      exact cases'
  rw [← sq_abs]
  unfold Binary73.F1E2.largeBit
  rcases shape with ⟨rhs,opp,hz | hz | hz⟩ | ⟨rhs,opp,hz | hz⟩ | ⟨rhs,opp,hz | hz⟩ <;>
    rw [hz] at parity <;> rw [rhs,opp,hz] <;> norm_num <;> omega

/-- One identity for all three residue classes. The pairwise cross
    terms have zero sum. L is the mass on the sites with |d| >= 3. -/
theorem mass_identity {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.F1E2.Profile d a b c) (cap : ∀ x, |d x| ≤ 6) :
    2 * (∑ x, Binary73.F1E2.largeBit (d x) * |d x|) =
      12 + 5 * ∑ x, Binary73.F1E2.largeBit (d x) := by
  have data := h
  unfold Binary73.F1E2.Profile at data
  obtain ⟨ab,ac,bc,_,_,_,_⟩ := data
  have eq : (∑ x, 72 * (d x ^ 2 - 10 * (Binary73.F1E2.largeBit (d x) * |d x|) +
      25 * Binary73.F1E2.largeBit (d x))) =
      ∑ x, (108 + 6*(Binary73.F1E1.term d a x * Binary73.F1E1.term d b x) +
        6*(Binary73.F1E1.term d a x * Binary73.F1E1.term d c x) +
        Binary73.F1E1.term d b x * Binary73.F1E1.term d c x) := by
    apply Finset.sum_congr rfl
    intro x _
    obtain ⟨ha,hb,hc⟩ := Binary73.F1E2.exceptional h x
    exact (Binary73.F1E2.local_data (d x) _ _ _ (cap x) ha hb hc
      (Binary73.F1E2.residue h x)).1
  have base : (∑ _ : Fin 8, (108 : ℤ)) = 864 := by norm_num
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Binary73.F1E2.energy h,base,Binary73.E3T5.cross_zero d ab,
    Binary73.E3T5.cross_zero d ac,Binary73.E3T5.cross_zero d bc] at eq
  omega

theorem alternatives {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.F1E2.Profile d a b c) (cap : ∀ x, |d x| ≤ 6)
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
  have eq := Binary73.F1E2.mass_identity h cap
  have arith (m L : ℤ) (idn : 2*L = 12 + 5*m) (lim : L ≤ 20) (pts : L ≤ 6*m) :
      (m = 2 ∧ L = 11) ∨ (m = 4 ∧ L = 16) := by
    have lo : 2 ≤ m := by omega
    have hi : m ≤ 5 := by omega
    interval_cases m <;> omega
  exact arith _ _ eq (le_trans l budget) u

/-- A is the half of opposite E signs, in the original order of the sites. -/
def side (d : Fin 8 → ℤ) (b c x : Fin 8) : ℤ :=
  Binary73.F1E2.opposite (Binary73.F1E1.term d b x) (Binary73.F1E1.term d c x)

theorem side_plane {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.F1E2.Profile d a b c) :
    ∃ (r : Fin 7) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      ∀ x, 2 * Binary73.F1E2.side d b c x = 1 - ε * Binary73.FZero.chi r.succ x := by
  have data := h
  unfold Binary73.F1E2.Profile at data
  obtain ⟨_,_,bc,_,hb,hc,_⟩ := data
  obtain ⟨r,_,hr⟩ := (Binary73.E2T6.product_index b c).resolve_left bc
  have phase : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      Binary73.FZero.transform d b * Binary73.FZero.transform d c = 36*ε := by
    rcases hb with u | u <;> rcases hc with v | v <;> rw [u,v]
    · exact ⟨1,Or.inl rfl,by norm_num⟩
    · exact ⟨-1,Or.inr rfl,by norm_num⟩
    · exact ⟨-1,Or.inr rfl,by norm_num⟩
    · exact ⟨1,Or.inl rfl,by norm_num⟩
  obtain ⟨ε,he,eq⟩ := phase
  refine ⟨r,ε,he,fun x => ?_⟩
  have prod : Binary73.F1E1.term d b x * Binary73.F1E1.term d c x =
      36 * (ε * Binary73.FZero.chi r.succ x) := by
    unfold Binary73.F1E1.term
    rw [hr x]
    calc
      _ = (Binary73.FZero.chi b x * Binary73.FZero.chi c x) *
          (Binary73.FZero.transform d b * Binary73.FZero.transform d c) := by ring
      _ = _ := by rw [eq] <;> ring
  have scale : 72 * Binary73.F1E2.side d b c x =
      36 - Binary73.F1E1.term d b x * Binary73.F1E1.term d c x := by
    obtain ⟨_,v,w⟩ := Binary73.F1E2.exceptional h x
    unfold Binary73.F1E2.side
    rcases v with i | i <;> rcases w with j | j <;> rw [i,j] <;>
      norm_num [Binary73.F1E2.opposite]
  rw [prod] at scale
  omega

theorem high_parity {d s : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.F1E2.Profile d a b c) (cap : ∀ x, |d x| ≤ 6)
    (par : ∀ x, (s x - d x) % 2 = 0) (x : Fin 8) :
    (2 : ℤ) ∣ Binary73.F1E2.largeBit (d x) - s x - Binary73.F1E2.side d b c x := by
  obtain ⟨ha,hb,hc⟩ := Binary73.F1E2.exceptional h x
  have loc := (Binary73.F1E2.local_data (d x) _ _ _ (cap x) ha hb hc
    (Binary73.F1E2.residue h x)).2
  have same := par x
  unfold Binary73.F1E2.side
  omega

#check Binary73.F1E2.Profile
#check Binary73.F1E2.energy
#check Binary73.F1E2.exceptional
#check Binary73.F1E2.residue
#check Binary73.F1E2.largeBit
#check Binary73.F1E2.opposite
#check Binary73.F1E2.high_bit
#check Binary73.F1E2.residue_classes
#check Binary73.F1E2.local_data
#check Binary73.F1E2.mass_identity
#check Binary73.F1E2.alternatives
#check Binary73.F1E2.side
#check Binary73.F1E2.side_plane
#check Binary73.F1E2.high_parity

#print axioms Binary73.F1E2.Profile
#print axioms Binary73.F1E2.energy
#print axioms Binary73.F1E2.exceptional
#print axioms Binary73.F1E2.residue
#print axioms Binary73.F1E2.largeBit
#print axioms Binary73.F1E2.opposite
#print axioms Binary73.F1E2.high_bit
#print axioms Binary73.F1E2.residue_classes
#print axioms Binary73.F1E2.local_data
#print axioms Binary73.F1E2.mass_identity
#print axioms Binary73.F1E2.alternatives
#print axioms Binary73.F1E2.side
#print axioms Binary73.F1E2.side_plane
#print axioms Binary73.F1E2.high_parity

end Binary73.F1E2
