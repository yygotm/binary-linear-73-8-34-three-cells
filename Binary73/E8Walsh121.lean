import Binary73.FZero49
import Binary73.HeavyRow51

namespace Binary73.E8T0
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- The translate with difference six is unique and all other differences vanish. -/
def Spike (d : Fin 8 → ℤ) : Prop :=
  ∃ x, (d x = 6 ∨ d x = -6) ∧ ∀ y, y ≠ x → d y = 0

def Four (d : Fin 8 → ℤ) : Prop :=
  (Finset.univ.filter (fun x => d x ≠ 0)).card = 4 ∧
    ∀ x, d x = 0 ∨ d x = 3 ∨ d x = -3

theorem spectrum_shape (d : Fin 8 → ℤ)
    (coeff : ∀ i, Binary73.FZero.transform d i = 6 ∨ Binary73.FZero.transform d i = -6) :
    Binary73.E8T0.Spike d ∨ Binary73.E8T0.Four d := by
  classical
  have coeffDiv (i) : (3 : ℤ) ∣ Binary73.FZero.transform d i := by
    rcases coeff i with h | h <;> rw [h] <;> decide
  have div (x) : (3 : ℤ) ∣ d x := by
    have h : (3 : ℤ) ∣ ∑ i, Binary73.FZero.chi i x * Binary73.FZero.transform d i :=
      Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right
        (coeffDiv i) _
    rw [Binary73.FZero.inverse] at h
    omega
  have sq (i) : Binary73.FZero.transform d i ^ 2 = 36 := by
    rcases coeff i with h | h <;> rw [h] <;> norm_num
  have energy : ∑ x, d x ^ 2 = 36 := by
    have h := Binary73.Trunk51.parseval8 d
    simp_rw [sq] at h
    norm_num at h
    omega
  have bound (x : Fin 8) : d x ^ 2 ≤ 36 := by
    rw [← energy]
    exact Finset.single_le_sum (f := fun t => d t ^ 2) (fun t _ => sq_nonneg _) (Finset.mem_univ x)
  by_cases peak : ∃ x, d x = 6 ∨ d x = -6
  · obtain ⟨x,hx⟩ := peak
    refine Or.inl ⟨x,hx,?_⟩
    have peakSq : d x ^ 2 = 36 := by rcases hx with h | h <;> rw [h] <;> norm_num
    have rest : ∑ t ∈ (Finset.univ.erase x), d t ^ 2 = 0 := by
      have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 8))
        (fun t => d t ^ 2) (Finset.mem_univ x)
      rw [peakSq,energy] at h
      omega
    intro y hy
    have h := Finset.single_le_sum (f := fun t => d t ^ 2) (fun t _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hy,Finset.mem_univ y⟩ : y ∈ Finset.univ.erase x)
    rw [rest] at h
    nlinarith
  · have small (x : Fin 8) : d x = 0 ∨ d x = 3 ∨ d x = -3 := by
      have h := bound x
      have s : -6 ≤ d x ∧ d x ≤ 6 := by constructor <;> nlinarith [sq_nonneg (d x - 6), sq_nonneg (d x + 6)]
      have m := div x
      have n : ¬(d x = 6 ∨ d x = -6) := fun hx => peak ⟨x,hx⟩
      omega
    refine Or.inr ⟨?_,small⟩
    have term (x : Fin 8) : (if d x ≠ 0 then (9:ℤ) else 0) = d x ^ 2 := by
      rcases small x with h | h | h <;> rw [h] <;> norm_num
    have sum : (∑ x, if d x ≠ 0 then (9:ℤ) else 0) = ∑ x, d x ^ 2 :=
      Finset.sum_congr rfl (fun x _ => term x)
    rw [energy,← Finset.sum_filter] at sum
    simp only [Finset.sum_const,nsmul_eq_mul] at sum
    omega

/-- Two v-pairs occupy the old four-point K, so a nonzero pair lies outside it. -/
theorem four_outside {d : Fin 8 → ℤ} (h : Binary73.E8T0.Four d) :
    ∃ x, 2 ≤ x.val ∧ (d x = 3 ∨ d x = -3) := by
  classical
  by_contra no
  have sub : Finset.univ.filter (fun x => d x ≠ 0) ⊆
      Finset.univ.filter (fun x : Fin 8 => x.val < 2) := by
    intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra! large
    rcases h.2 x with eq | eq | eq
    · exact hn eq
    · exact no ⟨x,large,Or.inl eq⟩
    · exact no ⟨x,large,Or.inr eq⟩
  have card := Finset.card_le_card sub
  rw [h.1,show (Finset.univ.filter (fun x : Fin 8 => x.val < 2)).card = 2 by decide] at card
  omega

#check Binary73.E8T0.Spike
#check Binary73.E8T0.Four
#check Binary73.E8T0.spectrum_shape
#check Binary73.E8T0.four_outside

#print axioms Binary73.E8T0.Spike
#print axioms Binary73.E8T0.Four
#print axioms Binary73.E8T0.spectrum_shape
#print axioms Binary73.E8T0.four_outside

end Binary73.E8T0
