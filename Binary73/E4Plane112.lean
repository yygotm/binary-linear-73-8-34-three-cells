import Binary73.E4Walsh112
import Binary73.BitRows
import Binary73.FZero49
import Binary73.F2Plane99
import Binary73.F1Walsh107
import Binary73.E2Walsh109
import Binary73.F1E2Walsh111
import Binary73.F1E2Plane111

/- The product of four signs can be constant. No rank assumption
   is made on the relative frequencies. -/
namespace Binary73.E4T4
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def side (d : Fin 8 → ℤ) (a b c f x : Fin 8) : ℤ :=
  Binary73.E4T4.oddProduct (Binary73.F1E1.term d a x) (Binary73.F1E1.term d b x)
    (Binary73.F1E1.term d c x) (Binary73.F1E1.term d f x)

/-- Include frequency zero when the two input frequencies agree. -/
theorem product_any (i j : Fin 8) :
    ∃ k : Fin 8, ∀ x, Binary73.FZero.chi k x =
      Binary73.FZero.chi i x * Binary73.FZero.chi j x := by
  rcases Binary73.E2T6.product_index i j with h | ⟨r,_,hr⟩
  · subst j
    refine ⟨0,fun x => ?_⟩
    have one : Binary73.FZero.chi 0 x = 1 := by
      simp [Binary73.FZero.chi,Binary73.countBits]
    rcases Binary73.F2Hand99.sign_chi i x with e | e <;> rw [one,e] <;> norm_num
  · exact ⟨r.succ,hr⟩

theorem side_character {d : Fin 8 → ℤ} {a b c f : Fin 8}
    (h : Binary73.E4T4.Profile d a b c f) :
    ∃ (r : Fin 8) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      ∀ x, 2 * Binary73.E4T4.side d a b c f x = 1 - ε * Binary73.FZero.chi r x := by
  obtain ⟨i,hi⟩ := Binary73.E4T4.product_any a b
  obtain ⟨j,hj⟩ := Binary73.E4T4.product_any c f
  obtain ⟨r,hr⟩ := Binary73.E4T4.product_any i j
  have signProduct :
      Binary73.FZero.transform d a * Binary73.FZero.transform d b *
        Binary73.FZero.transform d c * Binary73.FZero.transform d f = 1296 ∨
      Binary73.FZero.transform d a * Binary73.FZero.transform d b *
        Binary73.FZero.transform d c * Binary73.FZero.transform d f = -1296 := by
    have data := h
    unfold Binary73.E4T4.Profile at data
    obtain ⟨_,_,_,_,_,_,ha,hb,hc,hf,_⟩ := data
    rcases ha with u | u <;> rcases hb with v | v <;>
      rcases hc with w | w <;> rcases hf with t | t <;> rw [u,v,w,t] <;> norm_num
  have phase : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      Binary73.FZero.transform d a * Binary73.FZero.transform d b *
      Binary73.FZero.transform d c * Binary73.FZero.transform d f = 1296*ε := by
    rcases signProduct with e | e
    · exact ⟨1,Or.inl rfl,by rw [e] <;> norm_num⟩
    · exact ⟨-1,Or.inr rfl,by rw [e] <;> norm_num⟩
  obtain ⟨ε,he,eq⟩ := phase
  refine ⟨r,ε,he,fun x => ?_⟩
  have prod : Binary73.F1E1.term d a x * Binary73.F1E1.term d b x *
      Binary73.F1E1.term d c x * Binary73.F1E1.term d f x =
      1296 * (ε * Binary73.FZero.chi r x) := by
    unfold Binary73.F1E1.term
    rw [hr x,hi x,hj x]
    calc
      _ = ((Binary73.FZero.chi a x * Binary73.FZero.chi b x) *
          (Binary73.FZero.chi c x * Binary73.FZero.chi f x)) *
          (Binary73.FZero.transform d a * Binary73.FZero.transform d b *
           Binary73.FZero.transform d c * Binary73.FZero.transform d f) := by ring
      _ = _ := by rw [eq] <;> ring
  have scale : 2592 * Binary73.E4T4.side d a b c f x =
      1296 - Binary73.F1E1.term d a x * Binary73.F1E1.term d b x *
        Binary73.F1E1.term d c x * Binary73.F1E1.term d f x := by
    obtain ⟨ha,hb,hc,hf⟩ := Binary73.E4T4.exceptional h x
    unfold Binary73.E4T4.side
    rcases ha with u | u <;> rcases hb with v | v <;>
      rcases hc with w | w <;> rcases hf with t | t <;>
      rw [u,v,w,t] <;> norm_num [Binary73.E4T4.oddProduct]
  rw [prod] at scale
  omega

theorem side_dvd {d : Fin 8 → ℤ} {a b c f : Fin 8}
    (h : Binary73.E4T4.Profile d a b c f) (i : Fin 8) :
    (4 : ℤ) ∣ Binary73.FZero.transform (Binary73.E4T4.side d a b c f) i := by
  obtain ⟨r,ε,_,plane⟩ := Binary73.E4T4.side_character h
  have one (x : Fin 8) : Binary73.FZero.chi 0 x = 1 := by
    simp [Binary73.FZero.chi,Binary73.countBits]
  have point (x : Fin 8) :
      2 * (Binary73.FZero.chi i x * Binary73.E4T4.side d a b c f x) =
        Binary73.FZero.chi i x * Binary73.FZero.chi 0 x -
          ε * (Binary73.FZero.chi i x * Binary73.FZero.chi r x) := by
    rw [one x,mul_left_comm (2 : ℤ) (Binary73.FZero.chi i x),plane x]
    ring
  obtain ⟨l,hl⟩ := Binary73.F1E2.char_dvd i 0
  obtain ⟨m,hm⟩ := Binary73.F1E2.char_dvd i r
  have eq : 2 * Binary73.FZero.transform (Binary73.E4T4.side d a b c f) i =
      8 * (l - ε*m) := by
    unfold Binary73.FZero.transform
    rw [Finset.mul_sum]
    simp_rw [point]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hl,hm]
    ring
  exact ⟨l - ε*m,by omega⟩

theorem high_parity {d s : Fin 8 → ℤ} {a b c f : Fin 8}
    (h : Binary73.E4T4.Profile d a b c f) (cap : ∀ x, |d x| ≤ 6)
    (par : ∀ x, (s x - d x) % 2 = 0) (x : Fin 8) :
    (2 : ℤ) ∣ Binary73.F1E2.largeBit (d x) - s x - Binary73.E4T4.side d a b c f x := by
  obtain ⟨ha,hb,hc,hf⟩ := Binary73.E4T4.exceptional h x
  have loc := (Binary73.E4T4.local_data (d x) _ _ _ _ (cap x) ha hb hc hf
    (Binary73.E4T4.residue h x)).2
  have same := par x
  unfold Binary73.E4T4.side
  omega

theorem impossible {d s : Fin 8 → ℤ} {a b c f : Fin 8}
    (h : Binary73.E4T4.Profile d a b c f) (cap : ∀ x, |d x| ≤ 6)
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
  have par (x : Fin 8) : (2 : ℤ) ∣ p x - s x - Binary73.E4T4.side d a b c f x :=
    Binary73.E4T4.high_parity (s := s) h cap (fun y => (fits y).2) x
  have div (i : Fin 8) : (4 : ℤ) ∣ Binary73.FZero.transform p i - ∑ x, p x :=
    Binary73.F1E2.transfer_parity (p := p) (s := s) (q := Binary73.E4T4.side d a b c f)
      par hs (Binary73.E4T4.side_dvd h) i
  have budget : (∑ x, |d x|) ≤ 20 := by
    have le := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (fits x).1)
    rw [← Binary73.F2Hand99.dc s,dc] at le
    exact le
  rcases Binary73.E4T4.alternatives h cap budget with ⟨two,_⟩ | ⟨four,mass⟩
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

#check Binary73.E4T4.side
#check Binary73.E4T4.product_any
#check Binary73.E4T4.side_character
#check Binary73.E4T4.side_dvd
#check Binary73.E4T4.high_parity
#check Binary73.E4T4.impossible

#print axioms Binary73.E4T4.side
#print axioms Binary73.E4T4.product_any
#print axioms Binary73.E4T4.side_character
#print axioms Binary73.E4T4.side_dvd
#print axioms Binary73.E4T4.high_parity
#print axioms Binary73.E4T4.impossible

end Binary73.E4T4
