import Binary73.F1Walsh107
import Binary73.F1Row106
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Partition51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Rows51
import Binary73.Cuts51
import Binary73.OutsideRow51
import Binary73.FZero49
import Binary73.HeavyRow51
import Binary73.F3Point93
import Binary73.F3Transport93
import Binary73.F3EPairs93
import Binary73.F2Plane99
import Binary73.F2ShortRow99
import BinaryBasics.Basic
import CodeArithmetic.Weight
import CodeArithmetic.Walsh

/- The chart and the family come from the same leaf. Only the final
   application of cap_e requires the external weight hypothesis. -/
namespace Binary73.F1E1
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

theorem sole (tag : Fin 8 → Binary73.Trunk51.Kind) (kind : Binary73.Trunk51.Kind)
    (one : Binary73.Trunk51.tally tag kind = 1) :
    ∃ a : Fin 8, ∀ i, tag i = kind ↔ i = a := by
  unfold Binary73.Trunk51.tally at one
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp one
  refine ⟨a,fun i => ?_⟩
  have mem : i ∈ Finset.univ.filter (fun t => tag t = kind) ↔ i = a := by
    rw [ha,Finset.mem_singleton]
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using mem

theorem tag_pair (tag : Fin 8 → Binary73.Trunk51.Kind)
    (oneF : Binary73.Trunk51.tally tag .F = 1)
    (oneE : Binary73.Trunk51.tally tag .E = 1) :
    ∃ a b : Fin 8, a ≠ b ∧ tag a = .F ∧ tag b = .E ∧
      ∀ i, i ≠ a → i ≠ b → tag i = .T := by
  obtain ⟨a,fa⟩ := Binary73.F1E1.sole tag .F oneF
  obtain ⟨b,eb⟩ := Binary73.F1E1.sole tag .E oneE
  have ha := (fa a).mpr rfl
  have hb := (eb b).mpr rfl
  have ne : a ≠ b := by
    intro eq
    subst b
    rw [ha] at hb
    cases hb
  refine ⟨a,b,ne,ha,hb,?_⟩
  intro i ia ib
  cases h : tag i with
  | F => exact (ia ((fa i).mp h)).elim
  | E => exact (ib ((eb i).mp h)).elim
  | T => rfl

theorem difference_cap (k : Fin 16 → ℕ) (cap : ∀ j, k j ≤ 6) (x : Fin 8) :
    |Binary73.FZero.difference k x| ≤ 6 := by
  have even := cap (Binary73.FZero.evenIndex x)
  have odd := cap (Binary73.FZero.oddIndex x)
  unfold Binary73.FZero.difference
  exact abs_le.mpr (by constructor <;> omega)

theorem difference_budget (k : Fin 16 → ℕ) (mass : (∑ j, (k j : ℤ)) = 20) :
    (∑ x, |Binary73.FZero.difference k x|) ≤ 20 := by
  have total : (∑ x, Binary73.F3EPairs93.sums k x) = 20 := by
    rw [← Binary73.F2Hand99.dc (Binary73.F3EPairs93.sums k),
      Binary73.F3EPairs93.transform_zero k,mass]
  rw [← total]
  exact Finset.sum_le_sum (fun x _ => (Binary73.F3EPairs93.compatible k x).1)

noncomputable section
open scoped Classical
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
variable {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

/-- Both conclusions refer to k = mult ch pos.e.val, with the original
    order of the eight quintets and the original evaluations at e. -/
theorem actual_row (p : Binary73.Trunk51.Parent C U)
    (fam : Binary73.Trunk51.Family pos ch)
    (oneF : Binary73.Trunk51.tally fam.tag .F = 1)
    (oneE : Binary73.Trunk51.tally fam.tag .E = 1) :
    (∑ j, (Binary73.Trunk51.mult ch pos.e.val j : ℤ)) = 20 ∧
    ∃ a b : Fin 8, fam.tag a = .F ∧ fam.tag b = .E ∧
      Binary73.F1E1.Profile
        (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) a b := by
  obtain ⟨a,b,ne,ha,hb,ht⟩ := Binary73.F1E1.tag_pair fam.tag oneF oneE
  have nz := Binary73.F1T7.e_ne_zero pos
  have coeff (i : Fin 8) :
      Binary73.FZero.transform
          (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) i =
        -2 * (Binary73.F3Point93.eFactor (fam.tag i) *
          CodeArithmetic.sign (Binary73.F3Point93.pointD fam i (Binary73.F3Point93.eDir pos))) := by
    have law : Binary73.Trunk51.hat (fun u => (Binary73.Trunk51.mult ch pos.e.val u : ℤ))
        (Binary73.Trunk51.oddLabel i) = -2 * Binary73.Trunk51.score (fam.sites i) pos.e :=
      (Binary73.F3Transport93.old_laws p fam (Binary73.F3Point93.eDir pos) nz i).2
    rw [← Binary73.Trunk51.odd_transform,law,Binary73.F3Point93.e_score fam i]
  constructor
  · have target : Binary73.F3Transport93.targetMass pos (Binary73.F3Point93.eDir pos) = 20 := by
      unfold Binary73.F3Transport93.targetMass
      rw [if_neg (show (Binary73.F3Point93.eDir pos).val ≠ pos.f from pos.ne),
        if_pos (show (Binary73.F3Point93.eDir pos).val = pos.e from rfl)]
    exact (Binary73.F3Transport93.old_laws p fam (Binary73.F3Point93.eDir pos) nz 0).1.trans target
  refine ⟨a,b,ha,hb,?_⟩
  unfold Binary73.F1E1.Profile
  refine ⟨ne,?_,?_,?_⟩
  · rw [coeff a,ha]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num
  · rw [coeff b,hb]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num
  · intro i ia ib
    rw [coeff i,ht i ia ib]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num

theorem excludes_leaf116 (heavy : Binary73.Heavy71)
    (cell : Binary73.Intrinsic.Cell C U 34) (pos : Binary73.Trunk51.Position C U) :
    ¬ Binary73.Trunk51.AtLeaf pos 1 1 6 := by
  rintro ⟨ch,fam,oneF,oneE,_⟩
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨mass,a,b,_,_,h⟩ := Binary73.F1E1.actual_row p fam oneF oneE
  exact Binary73.F1E1.impossible h
    (Binary73.F1E1.difference_cap _ (Binary73.F2Short99.cap_e heavy p ch pos))
    (Binary73.F1E1.difference_budget _ mass)

end

#check Binary73.F1E1.sole
#check Binary73.F1E1.tag_pair
#check Binary73.F1E1.difference_cap
#check Binary73.F1E1.difference_budget
#check Binary73.F1E1.actual_row
#check Binary73.F1E1.excludes_leaf116

#print axioms Binary73.F1E1.sole
#print axioms Binary73.F1E1.tag_pair
#print axioms Binary73.F1E1.difference_cap
#print axioms Binary73.F1E1.difference_budget
#print axioms Binary73.F1E1.actual_row
#print axioms Binary73.F1E1.excludes_leaf116

end Binary73.F1E1
