import Binary73.E1Walsh108
import Binary73.F1Row107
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
import BinaryBasics.Basic
import CodeArithmetic.Weight
import CodeArithmetic.Walsh

/- The original chart supplies one E site and seven T sites.
   Only the mass and the odd frequencies of this one e-row enter. -/
namespace Binary73.E1T7
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

theorem tag_one (tag : Fin 8 → Binary73.Trunk51.Kind)
    (noneF : Binary73.Trunk51.tally tag .F = 0)
    (oneE : Binary73.Trunk51.tally tag .E = 1) :
    ∃ a : Fin 8, tag a = .E ∧ ∀ i, i ≠ a → tag i = .T := by
  obtain ⟨a,ea⟩ := Binary73.F1E1.sole tag .E oneE
  refine ⟨a,(ea a).mpr rfl,?_⟩
  intro i ne
  cases h : tag i with
  | F =>
    unfold Binary73.Trunk51.tally at noneF
    have mem : i ∈ Finset.univ.filter (fun t => tag t = .F) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [Finset.card_eq_zero.mp noneF] at mem
    exact (Finset.notMem_empty _ mem).elim
  | E => exact (ne ((ea i).mp h)).elim
  | T => rfl

noncomputable section
open scoped Classical
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
variable {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem actual_row (p : Binary73.Trunk51.Parent C U)
    (fam : Binary73.Trunk51.Family pos ch)
    (noneF : Binary73.Trunk51.tally fam.tag .F = 0)
    (oneE : Binary73.Trunk51.tally fam.tag .E = 1) :
    (∑ j, (Binary73.Trunk51.mult ch pos.e.val j : ℤ)) = 20 ∧
    ∃ a : Fin 8, fam.tag a = .E ∧
      Binary73.E1T7.Profile
        (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) a := by
  obtain ⟨a,ha,ht⟩ := Binary73.E1T7.tag_one fam.tag noneF oneE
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
  refine ⟨a,ha,?_⟩
  unfold Binary73.E1T7.Profile
  constructor
  · rw [coeff a,ha]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num
  · intro i ia
    rw [coeff i,ht i ia]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num

theorem excludes_leaf017 (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) : ¬ Binary73.Trunk51.AtLeaf pos 0 1 7 := by
  rintro ⟨ch,fam,noneF,oneE,_⟩
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨mass,a,_,h⟩ := Binary73.E1T7.actual_row p fam noneF oneE
  exact Binary73.E1T7.impossible h
    (Binary73.F1E1.difference_budget (Binary73.Trunk51.mult ch pos.e.val) mass)

end

#check Binary73.E1T7.tag_one
#check Binary73.E1T7.actual_row
#check Binary73.E1T7.excludes_leaf017

#print axioms Binary73.E1T7.tag_one
#print axioms Binary73.E1T7.actual_row
#print axioms Binary73.E1T7.excludes_leaf017

end Binary73.E1T7
