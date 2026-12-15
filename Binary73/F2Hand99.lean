import Binary73.F2Plane99
import Binary73.F2ShortRow99

/- Hand proof for (2,0,6). The signs are parameters throughout.
   Only the physical interface is shared with the sign-enumeration route. -/
namespace Binary73.F2Hand99
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open FZero (chi transform difference evenIndex oddIndex)
open F3Diff93 (numer invertDiff maskSigns)
open F3Columns93 (smallSize)
open F3EPairs93 (EData sums pairHat pairHat_zero pairHat_succ eCoeff)
open F2Short99 (signs206 real_row count_le cap_e)
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def correction (e : Vec) (a b : Fin 8) : Vec :=
  fun x => chi a x * e a + chi b x * e b

theorem correction_bound {e : Vec} (he : IsSign e) (a b x : Fin 8) :
    -2 ≤ correction e a b x ∧ correction e a b x ≤ 2 := by
  have term (t : Fin 8) : chi t x * e t = 1 ∨ chi t x * e t = -1 := by
    rcases sign_chi t x with h | h <;> rw [h] <;>
      rcases he t with v | v <;> rw [v] <;> norm_num
  have ha := term a
  have hb := term b
  unfold correction
  omega

theorem odd_eq {S d : Vec} (inv : invertDiff S = some d) (x : Fin 8) :
    numer S x = 4 * d x := by
  unfold invertDiff at inv
  by_cases good : ∀ y, numer S y % 4 = 0
  · rw [if_pos good] at inv
    have eq := congrFun (Option.some.inj inv) x
    change numer S x / 4 = d x at eq
    have h := good x
    omega
  · rw [if_neg good] at inv
    cases inv

theorem split_signal {a b : Fin 8} (ne : a ≠ b) (m : Fin 256) (x : Fin 8) :
    numer (signs206 a b m) x =
      -(5 * transform (maskSigns m) x - 4 * correction (maskSigns m) a b x) := by
  let v (t : Fin 8) := chi t x * maskSigns m t
  have term (t : Fin 8) : chi t x * signs206 a b m t =
      5 * v t - (if t = a then 4 * v a else 0) - (if t = b then 4 * v b else 0) := by
    by_cases ha : t = a
    · subst t
      simp [signs206,v,ne] <;> ring
    by_cases hb : t = b
    · subst t
      simp [signs206,v,Ne.symm ne] <;> ring
    simp [signs206,v,ha,hb] <;> ring
  have pick (i : Fin 8) : (∑ t : Fin 8, if t = i then 4 * v i else 0) = 4 * v i := by
    simp
  have wt : (∑ t, v t) = transform (maskSigns m) x := transpose_sum _ _
  unfold numer
  simp_rw [term]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,wt,pick a,pick b]
  change -(5 * transform (maskSigns m) x - 4 * v a - 4 * v b) =
    -(5 * transform (maskSigns m) x - 4 * (v a + v b))
  ring

/-- Writing q = c-d-W(e) gives an integral quotient without division. -/
theorem quarter {e d : Vec} (he : IsSign e) (a b : Fin 8)
    (eq : ∀ x, 4 * d x = -(5 * transform e x - 4 * correction e a b x))
    (cap : ∀ x, -6 ≤ d x ∧ d x ≤ 6) :
    ∃ q : Vec, Ternary q ∧ (∀ t, transform q t = 2 * e t) ∧
      ∀ x, d x = correction e a b x - 5 * q x := by
  let q : Vec := fun x => correction e a b x - d x - transform e x
  have four (x : Fin 8) : transform e x = 4 * q x := by
    have h := eq x
    dsimp only [q]
    omega
  have line (x : Fin 8) : d x = correction e a b x - 5 * q x := by
    have h := eq x
    rw [four x] at h
    omega
  refine ⟨q,?_,back_four four,line⟩
  intro x
  have h := line x
  have c := correction_bound he a b x
  have bnd := cap x
  omega

/-- Each exceptional site contributes exactly two. -/
theorem correction_sum {q e : Vec} (he : IsSign e)
    (back : ∀ t, transform q t = 2 * e t) (a b : Fin 8) :
    (∑ x, q x * correction e a b x) = 4 := by
  have single (t : Fin 8) : (∑ x, q x * (chi t x * e t)) = 2 := by
    calc
      _ = (∑ x, chi t x * q x) * e t := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = 2 := by
        change transform q t * e t = 2
        rw [back t]
        rcases he t with h | h <;> rw [h] <;> norm_num
  unfold correction
  simp only [mul_add,Finset.sum_add_distrib,single] <;> norm_num

/-- On the support of q, the pair sums dominate -q*d pointwise. -/
theorem concentrated {q e d s : Vec} {a b : Fin 8} (he : IsSign e) (small : Ternary q)
    (back : ∀ t, transform q t = 2 * e t)
    (line : ∀ x, d x = correction e a b x - 5 * q x)
    (fits : ∀ x, -s x ≤ d x ∧ d x ≤ s x) :
    16 ≤ ∑ x, supportBit q x * s x := by
  have point (x : Fin 8) :
      5 * supportBit q x - q x * correction e a b x ≤ supportBit q x * s x := by
    have h := fits x
    rw [line x] at h
    unfold supportBit
    rcases small x with hx | hx | hx <;> rw [hx] at h ⊢ <;> norm_num at h ⊢ <;> omega
  have low := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,four_mass he back,correction_sum he back] at low
  omega

theorem off_zero (n : Fin 7 → ℕ) (bound : ∀ i, n i ≤ smallSize i) (j : Fin 7) :
    -8 ≤ pairHat n j.succ ∧ pairHat n j.succ ≤ 8 := by
  have h := bound j
  have parity : (Coincident52.label7 j).val % 4 = 0 ∨
      (Coincident52.label7 j).val % 4 = 2 := by
    change 2*(j.val+1) % 4 = 0 ∨ 2*(j.val+1) % 4 = 2
    omega
  simp only [pairHat_succ,eCoeff,smallSize] at h ⊢
  split_ifs at * <;> omega

theorem impossible {k : Label → ℕ} {n : Fin 7 → ℕ} {a b : Fin 8} {m : Fin 256}
    (ne : a ≠ b) (data : EData k n (signs206 a b m))
    (bound : ∀ i, n i ≤ smallSize i) (cap : ∀ j, k j ≤ 6) : False := by
  have he : IsSign (maskSigns m) := by
    intro t
    unfold maskSigns sign
    split <;> simp
  have eq (x : Fin 8) : 4 * difference k x =
      -(5 * transform (maskSigns m) x - 4 * correction (maskSigns m) a b x) :=
    (odd_eq data.inverted x).symm.trans (split_signal ne m x)
  have capD (x : Fin 8) : -6 ≤ difference k x ∧ difference k x ≤ 6 := by
    have h0 := cap (evenIndex x)
    have h1 := cap (oddIndex x)
    unfold difference
    omega
  obtain ⟨q,small,back,line⟩ := quarter he a b eq capD
  have bit (x : Fin 8) : supportBit q x = 0 ∨ supportBit q x = 1 := by
    unfold supportBit
    rcases small x with hx | hx | hx <;> rw [hx] <;> norm_num
  have plane := four_plane (supportBit q) bit (four_mass he back) (four_dvd he small back)
  have low := concentrated (s := sums k) he small back line
    (fun x => abs_le.mp (data.fits x).1)
  have total : transform (sums k) 0 = 20 := by rw [data.spectrum,pairHat_zero]
  have high := half_bound (sums k) (supportBit q) total
    (fun j => by rw [data.spectrum]; exact off_zero n bound j) plane
  omega

variable {C : BinaryCode 73} {U : Submodule F C}

theorem excludes_leaf206 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 2 0 6 := by
  rintro ⟨ch,fam,two,noneE,_⟩
  have p := (cell_iff.mp cell).1
  obtain ⟨a,b,lt,m,data⟩ := real_row p fam two noneE
  exact impossible (ne_of_lt lt) data (count_le p ch pos) (cap_e heavy p ch pos)

#check correction_bound
#check odd_eq
#check split_signal
#check quarter
#check correction_sum
#check concentrated
#check off_zero
#check impossible
#check excludes_leaf206
#print axioms correction_bound
#print axioms odd_eq
#print axioms split_signal
#print axioms quarter
#print axioms correction_sum
#print axioms concentrated
#print axioms off_zero
#print axioms impossible
#print axioms excludes_leaf206
end Binary73.F2Hand99
