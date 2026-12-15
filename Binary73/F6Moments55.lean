import Binary73.HeavyRow51

namespace Binary73.F6
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators Classical
noncomputable section


theorem difference_moments (k : Label → Nat) (tag : Fin 8 → Kind)
    (total : (∑ j, k j) = 8) (six : tally tag .F = 6)
    (power : ∀ i, (transform (difference k) i)^2 =
      4 + 32 * (if tag i = .F then 1 else 0 : ℤ)) :
    (∑ x, (difference k x)^2) = 28 ∧ (∑ x, |difference k x|) ≤ 8 := by
  have energy := parseval8 (difference k)
  simp_rw [power] at energy
  simp only [Finset.sum_add_distrib, ←Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at energy
  change (Finset.univ.filter (fun i => tag i = .F)).card = 6 at six
  have l1 := Finset.sum_le_sum (s := Finset.univ) (fun (x : Fin 8) _ =>
    show |difference k x| ≤ (k (evenIndex x):ℤ) + k (oddIndex x) from
      abs_le.mpr (by unfold difference; constructor <;> omega))
  rw [←split16 (fun j => (k j:ℤ))] at l1
  have mass : (∑ j, (k j:ℤ)) = 8 := by exact_mod_cast total
  exact ⟨by omega, by omega⟩

/-- If the eight absolute differences are at most four, count those of each
    positive size. Their mass and energy would be incompatible. -/
private theorem large_difference (d : Fin 8 → ℤ)
    (energy : (∑ x, d x ^ 2) = 28) (budget : (∑ x, |d x|) ≤ 8) :
    ∃ x, 5 ≤ |d x| := by
  by_contra! small
  let hit (j : ℤ) (x : Fin 8) : ℤ := if |d x| = j then 1 else 0
  let count (j : ℤ) : ℤ := ∑ x, hit j x
  have nn (j : ℤ) : 0 ≤ count j := by
    change 0 ≤ ∑ x : Fin 8, hit j x
    apply Finset.sum_nonneg
    intro x _
    dsimp only [hit]
    split <;> decide
  have terms (x : Fin 8) :
      |d x| = hit 1 x + 2 * hit 2 x + 3 * hit 3 x + 4 * hit 4 x ∧
      |d x|^2 = hit 1 x + 4 * hit 2 x + 9 * hit 3 x + 16 * hit 4 x := by
    have lo := abs_nonneg (d x)
    have hi := small x
    have cases' : |d x|=0 ∨ |d x|=1 ∨ |d x|=2 ∨ |d x|=3 ∨ |d x|=4 := by omega
    rcases cases' with h|h|h|h|h <;> norm_num [hit,h]
  have massEq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => (terms x).1)
  have squareEq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => (terms x).2)
  simp only [Finset.sum_add_distrib, ←Finset.mul_sum, sq_abs] at massEq squareEq
  change (∑ x, |d x|) = count 1 + 2*count 2 + 3*count 3 + 4*count 4 at massEq
  change (∑ x, d x ^ 2) = count 1 + 4*count 2 + 9*count 3 + 16*count 4 at squareEq
  have n1 := nn 1; have n2 := nn 2; have n3 := nn 3; have n4 := nn 4
  by_cases four : count 4 = 0
  · omega
  · have onlyFour : count 4 = 1 := by omega
    have threes : count 3 = 0 ∨ count 3 = 1 := by omega
    rcases threes with h|h <;> omega

theorem multiplicity_ge_five (k : Label → Nat)
    (energy : (∑ x, (difference k x)^2) = 28) (budget : (∑ x, |difference k x|) ≤ 8) :
    ∃ a, 5 ≤ k a := by
  obtain ⟨x,hx⟩ := large_difference (difference k) energy budget
  by_contra! light
  have he := light (evenIndex x)
  have ho := light (oddIndex x)
  have h : |difference k x| < 5 := abs_lt.mpr (by unfold difference; constructor <;> omega)
  omega

end
end Binary73.F6