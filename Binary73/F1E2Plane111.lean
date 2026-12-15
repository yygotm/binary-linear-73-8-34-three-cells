import Binary73.F1E2Walsh111
import Binary73.BitRows
import Binary73.FZero49
import Binary73.HeavyRow51
import Binary73.F2Plane99
import Binary73.F1Walsh107

/- The selected sites are the symmetric difference of the odd sites
   of the pair sums with the plane of opposite E signs. -/
namespace Binary73.F1E2
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem char_dvd (i j : Fin 8) :
    (8 : ℤ) ∣ ∑ x, Binary73.FZero.chi i x * Binary73.FZero.chi j x := by
  by_cases eq : i = j
  · subst j
    have sq (x : Fin 8) : Binary73.FZero.chi i x * Binary73.FZero.chi i x = 1 := by
      rcases Binary73.F2Hand99.sign_chi i x with e | e <;> rw [e] <;> norm_num
    simp_rw [sq]
    norm_num
  · rw [Binary73.F1E1.row_ortho eq]
    exact dvd_zero _

theorem side_dvd {d : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.F1E2.Profile d a b c) (i : Fin 8) :
    (4 : ℤ) ∣ Binary73.FZero.transform (Binary73.F1E2.side d b c) i := by
  obtain ⟨r,ε,_,plane⟩ := Binary73.F1E2.side_plane h
  have one (x : Fin 8) : Binary73.FZero.chi 0 x = 1 := by
    simp [Binary73.FZero.chi,Binary73.countBits]
  have point (x : Fin 8) :
      2 * (Binary73.FZero.chi i x * Binary73.F1E2.side d b c x) =
        Binary73.FZero.chi i x * Binary73.FZero.chi 0 x -
          ε * (Binary73.FZero.chi i x * Binary73.FZero.chi r.succ x) := by
    rw [one x,mul_left_comm (2 : ℤ) (Binary73.FZero.chi i x),plane x]
    ring
  obtain ⟨l,hl⟩ := Binary73.F1E2.char_dvd i 0
  obtain ⟨m,hm⟩ := Binary73.F1E2.char_dvd i r.succ
  have eq : 2 * Binary73.FZero.transform (Binary73.F1E2.side d b c) i =
      8 * (l - ε*m) := by
    unfold Binary73.FZero.transform
    rw [Finset.mul_sum]
    simp_rw [point]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hl,hm]
    ring
  exact ⟨l - ε*m,by omega⟩

/-- A change by an even number at each point leaves the spectral
    difference from the constant frequency unchanged modulo four. -/
theorem transfer_parity {p s q : Fin 8 → ℤ}
    (par : ∀ x, (2 : ℤ) ∣ p x - s x - q x)
    (hs : ∀ i, (4 : ℤ) ∣ Binary73.FZero.transform s i)
    (hq : ∀ i, (4 : ℤ) ∣ Binary73.FZero.transform q i)
    (i : Fin 8) :
    (4 : ℤ) ∣ Binary73.FZero.transform p i - ∑ x, p x := by
  have joint : (4 : ℤ) ∣ ∑ x,
      ((Binary73.FZero.chi i x * p x - p x) -
       (Binary73.FZero.chi i x * s x - s x) -
       (Binary73.FZero.chi i x * q x - q x)) := by
    apply Finset.dvd_sum
    intro x _
    obtain ⟨n,hn⟩ := par x
    rcases Binary73.F2Hand99.sign_chi i x with e | e
    · simp [e]
    · refine ⟨-n,?_⟩
      rw [e]
      simp only [neg_one_mul]
      omega
  simp only [Finset.sum_sub_distrib] at joint
  change (4 : ℤ) ∣ ((Binary73.FZero.transform p i - ∑ x, p x) -
    (Binary73.FZero.transform s i - ∑ x, s x) -
    (Binary73.FZero.transform q i - ∑ x, q x)) at joint
  rw [← Binary73.F2Hand99.dc s,← Binary73.F2Hand99.dc q] at joint
  have si := hs i
  have s0 := hs 0
  have qi := hq i
  have q0 := hq 0
  omega

/-- A two-point indicator cannot have all eight coefficients congruent
    to two modulo four: Parseval gives 16 while their squares sum to at least 32. -/
theorem not_two (p : Fin 8 → ℤ) (bit : ∀ x, p x = 0 ∨ p x = 1)
    (div : ∀ i, (4 : ℤ) ∣ Binary73.FZero.transform p i - ∑ x, p x)
    (two : (∑ x, p x) = 2) : False := by
  have sq (x : Fin 8) : p x ^ 2 = p x := by
    rcases bit x with e | e <;> rw [e] <;> norm_num
  have energy := Binary73.Trunk51.parseval8 p
  simp_rw [sq] at energy
  rw [two] at energy
  have low (i : Fin 8) : (4 : ℤ) ≤ Binary73.FZero.transform p i ^ 2 := by
    have hi := div i
    rw [two] at hi
    have scalar (y : ℤ) (res : (4 : ℤ) ∣ y - 2) : 4 ≤ y^2 := by
      obtain ⟨k,hk⟩ := res
      have gap : 0 ≤ (y - 2) * (y + 2) := by
        by_cases h : 2 ≤ y
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      calc
        (4 : ℤ) ≤ 4 + (y - 2) * (y + 2) := le_add_of_nonneg_right gap
        _ = y^2 := by ring
    exact scalar _ hi
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => low i)
  rw [show (∑ _ : Fin 8, (4 : ℤ)) = 32 by norm_num] at le
  omega

theorem impossible {d s : Fin 8 → ℤ} {a b c : Fin 8}
    (h : Binary73.F1E2.Profile d a b c) (cap : ∀ x, |d x| ≤ 6)
    (fits : ∀ x, |d x| ≤ s x ∧ (s x - d x) % 2 = 0)
    (dc : Binary73.FZero.transform s 0 = 20)
    (off : ∀ j : Fin 7, (4 : ℤ) ∣ Binary73.FZero.transform s j.succ ∧
      -8 ≤ Binary73.FZero.transform s j.succ ∧ Binary73.FZero.transform s j.succ ≤ 8) :
    False := by
  let p : Fin 8 → ℤ := fun x => Binary73.F1E2.largeBit (d x)
  have bit (x : Fin 8) : p x = 0 ∨ p x = 1 := Binary73.F1E2.high_bit (d x)
  have hs (i : Fin 8) : (4 : ℤ) ∣ Binary73.FZero.transform s i := by
    refine Fin.cases ?_ (fun j => (off j).1) i
    rw [dc]
    norm_num
  have par (x : Fin 8) : (2 : ℤ) ∣ p x - s x - Binary73.F1E2.side d b c x :=
    Binary73.F1E2.high_parity (s := s) h cap (fun y => (fits y).2) x
  have div (i : Fin 8) : (4 : ℤ) ∣ Binary73.FZero.transform p i - ∑ x, p x :=
    Binary73.F1E2.transfer_parity (p := p) (s := s) (q := Binary73.F1E2.side d b c)
      par hs (Binary73.F1E2.side_dvd h) i
  have budget : (∑ x, |d x|) ≤ 20 := by
    have le := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (fits x).1)
    rw [← Binary73.F2Hand99.dc s,dc] at le
    exact le
  rcases Binary73.F1E2.alternatives h cap budget with ⟨two,_⟩ | ⟨four,mass⟩
  · exact Binary73.F1E2.not_two p bit div two
  · have allDiv (i : Fin 8) : (4 : ℤ) ∣ Binary73.FZero.transform p i := by
      have hi := div i
      change (∑ x, p x) = 4 at four
      rw [four] at hi
      omega
    have plane := Binary73.F2Hand99.four_plane p bit four allDiv
    have upper := Binary73.F2Hand99.half_bound s p dc (fun j => (off j).2) plane
    have le : (∑ x, p x * |d x|) ≤ ∑ x, p x * s x := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (fits x).1 (by rcases bit x with e | e <;> rw [e] <;> norm_num)
    change (∑ x, p x * |d x|) = 16 at mass
    omega

#check Binary73.F1E2.char_dvd
#check Binary73.F1E2.side_dvd
#check Binary73.F1E2.transfer_parity
#check Binary73.F1E2.not_two
#check Binary73.F1E2.impossible

#print axioms Binary73.F1E2.char_dvd
#print axioms Binary73.F1E2.side_dvd
#print axioms Binary73.F1E2.transfer_parity
#print axioms Binary73.F1E2.not_two
#print axioms Binary73.F1E2.impossible

end Binary73.F1E2
