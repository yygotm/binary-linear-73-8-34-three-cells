import Binary73.E2Walsh109
import Binary73.E2Even109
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
import Binary73.F3EPairs93
import Binary73.F2Plane99
import Binary73.F2ShortRow99
import BinaryBasics.Basic
import CodeArithmetic.Weight
import CodeArithmetic.Walsh

/- Read both spectra of the same physical e-row in the original chart. -/
namespace Binary73.E2T6
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

theorem tag_pair (tag : Fin 8 → Binary73.Trunk51.Kind)
    (noneF : Binary73.Trunk51.tally tag .F = 0)
    (twoE : Binary73.Trunk51.tally tag .E = 2) :
    ∃ a b : Fin 8, a ≠ b ∧ tag a = .E ∧ tag b = .E ∧
      ∀ i, i ≠ a → i ≠ b → tag i = .T := by
  unfold Binary73.Trunk51.tally at noneF twoE
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp twoE
  have atE (i : Fin 8) : tag i = .E ↔ i = a ∨ i = b := by
    have mem : i ∈ Finset.univ.filter (fun t => tag t = .E) ↔ i = a ∨ i = b := by
      rw [eq,Finset.mem_insert,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using mem
  refine ⟨a,b,ne,(atE a).mpr (Or.inl rfl),(atE b).mpr (Or.inr rfl),?_⟩
  intro i ia ib
  cases h : tag i with
  | F =>
    have mem : i ∈ Finset.univ.filter (fun t => tag t = .F) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [Finset.card_eq_zero.mp noneF] at mem
    exact (Finset.notMem_empty _ mem).elim
  | E => exact ((atE i).mp h).elim (fun e => (ia e).elim) (fun e => (ib e).elim)
  | T => rfl

noncomputable section
open scoped Classical
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
variable {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem actual_odd (p : Binary73.Trunk51.Parent C U)
    (fam : Binary73.Trunk51.Family pos ch)
    (noneF : Binary73.Trunk51.tally fam.tag .F = 0)
    (twoE : Binary73.Trunk51.tally fam.tag .E = 2) :
    ∃ a b : Fin 8, fam.tag a = .E ∧ fam.tag b = .E ∧
      Binary73.E2T6.Profile
        (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) a b := by
  obtain ⟨a,b,ne,ha,hb,ht⟩ := Binary73.E2T6.tag_pair fam.tag noneF twoE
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
  refine ⟨a,b,ha,hb,?_⟩
  unfold Binary73.E2T6.Profile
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

theorem actual_even (p : Binary73.Trunk51.Parent C U)
    (fam : Binary73.Trunk51.Family pos ch) :
    (∑ x, Binary73.F3EPairs93.sums (Binary73.Trunk51.mult ch pos.e.val) x) = 20 ∧
    Binary73.E2T6.Bounded (Binary73.F3EPairs93.sums (Binary73.Trunk51.mult ch pos.e.val)) := by
  obtain ⟨spec,bounds⟩ := Binary73.F1T7.real_even p fam
  constructor
  · rw [← Binary73.F2Hand99.dc (Binary73.F3EPairs93.sums (Binary73.Trunk51.mult ch pos.e.val)),
      spec,Binary73.F3EPairs93.pairHat_zero]
  · unfold Binary73.E2T6.Bounded
    intro j
    rw [spec]
    exact (Binary73.F1T7.even_range _ bounds j).2

theorem excludes_leaf026 (heavy : Binary73.Heavy71)
    (cell : Binary73.Intrinsic.Cell C U 34) (pos : Binary73.Trunk51.Position C U) :
    ¬ Binary73.Trunk51.AtLeaf pos 0 2 6 := by
  rintro ⟨ch,fam,noneF,twoE,_⟩
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨a,b,_,_,h⟩ := Binary73.E2T6.actual_odd p fam noneF twoE
  obtain ⟨total,off⟩ := Binary73.E2T6.actual_even p fam
  exact Binary73.E2T6.impossible
    (s := Binary73.F3EPairs93.sums (Binary73.Trunk51.mult ch pos.e.val)) h
    (Binary73.F1E1.difference_cap (Binary73.Trunk51.mult ch pos.e.val)
      (Binary73.F2Short99.cap_e heavy p ch pos))
    (fun x => (Binary73.F3EPairs93.compatible (Binary73.Trunk51.mult ch pos.e.val) x).1)
    total off

end

#check Binary73.E2T6.tag_pair
#check Binary73.E2T6.actual_odd
#check Binary73.E2T6.actual_even
#check Binary73.E2T6.excludes_leaf026

#print axioms Binary73.E2T6.tag_pair
#print axioms Binary73.E2T6.actual_odd
#print axioms Binary73.E2T6.actual_even
#print axioms Binary73.E2T6.excludes_leaf026

end Binary73.E2T6
