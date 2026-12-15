import Binary73.E3Walsh110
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
import Binary73.F2ShortRow99
import BinaryBasics.Basic
import CodeArithmetic.Weight
import CodeArithmetic.Walsh

/- Use a single chart, family and physical e-row throughout. -/
namespace Binary73.E3T5
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

theorem tag_three (tag : Fin 8 → Binary73.Trunk51.Kind)
    (noneF : Binary73.Trunk51.tally tag .F = 0)
    (threeE : Binary73.Trunk51.tally tag .E = 3) :
    ∃ a b c : Fin 8, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      tag a = .E ∧ tag b = .E ∧ tag c = .E ∧
      ∀ i, i ≠ a → i ≠ b → i ≠ c → tag i = .T := by
  unfold Binary73.Trunk51.tally at noneF threeE
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp threeE
  have atE (i : Fin 8) : tag i = .E ↔ i = a ∨ i = b ∨ i = c := by
    have mem : i ∈ Finset.univ.filter (fun t => tag t = .E) ↔ i = a ∨ i = b ∨ i = c := by
      rw [eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using mem
  refine ⟨a,b,c,ab,ac,bc,(atE a).mpr (Or.inl rfl),
    (atE b).mpr (Or.inr (Or.inl rfl)),(atE c).mpr (Or.inr (Or.inr rfl)),?_⟩
  intro i ia ib ic
  cases h : tag i with
  | F =>
    have mem : i ∈ Finset.univ.filter (fun t => tag t = .F) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [Finset.card_eq_zero.mp noneF] at mem
    exact (Finset.notMem_empty _ mem).elim
  | E =>
    rcases (atE i).mp h with e | e | e
    · exact (ia e).elim
    · exact (ib e).elim
    · exact (ic e).elim
  | T => rfl

noncomputable section
open scoped Classical
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
variable {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem actual_row (p : Binary73.Trunk51.Parent C U)
    (fam : Binary73.Trunk51.Family pos ch)
    (noneF : Binary73.Trunk51.tally fam.tag .F = 0)
    (threeE : Binary73.Trunk51.tally fam.tag .E = 3) :
    (∑ j, (Binary73.Trunk51.mult ch pos.e.val j : ℤ)) = 20 ∧
    ∃ a b c : Fin 8, fam.tag a = .E ∧ fam.tag b = .E ∧ fam.tag c = .E ∧
      Binary73.E3T5.Profile
        (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) a b c := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc,ht⟩ := Binary73.E3T5.tag_three fam.tag noneF threeE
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
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  unfold Binary73.E3T5.Profile
  refine ⟨ab,ac,bc,?_,?_,?_,?_⟩
  · rw [coeff a,ha]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num
  · rw [coeff b,hb]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num
  · rw [coeff c,hc]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num
  · intro i ia ib ic
    rw [coeff i,ht i ia ib ic]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num

theorem excludes_leaf035 (heavy : Binary73.Heavy71)
    (cell : Binary73.Intrinsic.Cell C U 34) (pos : Binary73.Trunk51.Position C U) :
    ¬ Binary73.Trunk51.AtLeaf pos 0 3 5 := by
  rintro ⟨ch,fam,noneF,threeE,_⟩
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨mass,a,b,c,_,_,_,h⟩ := Binary73.E3T5.actual_row p fam noneF threeE
  exact Binary73.E3T5.impossible h
    (Binary73.F1E1.difference_cap (Binary73.Trunk51.mult ch pos.e.val)
      (Binary73.F2Short99.cap_e heavy p ch pos))
    (Binary73.F1E1.difference_budget (Binary73.Trunk51.mult ch pos.e.val) mass)

end

#check Binary73.E3T5.tag_three
#check Binary73.E3T5.actual_row
#check Binary73.E3T5.excludes_leaf035

#print axioms Binary73.E3T5.tag_three
#print axioms Binary73.E3T5.actual_row
#print axioms Binary73.E3T5.excludes_leaf035

end Binary73.E3T5
