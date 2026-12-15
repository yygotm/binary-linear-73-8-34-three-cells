import Binary73.F1Walsh106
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
import Binary73.Buckets52
import Binary73.F3Point93
import Binary73.F3Transport93
import Binary73.F3Columns93
import Binary73.F3EPairs93
import Binary73.F2ShortRow99
import BinaryBasics.Basic
import CodeArithmetic.Weight
import CodeArithmetic.Walsh

/- One physical e-row in the original chart. No choice of a new chart,
   of a sign mask, or of a column multiset is needed. -/
namespace Binary73.F1T7
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

theorem tag_one (tag : Fin 8 → Binary73.Trunk51.Kind)
    (one : Binary73.Trunk51.tally tag .F = 1)
    (noneE : Binary73.Trunk51.tally tag .E = 0) :
    ∃ a : Fin 8, tag a = .F ∧ ∀ i, i ≠ a → tag i = .T := by
  unfold Binary73.Trunk51.tally at one noneE
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp one
  have atF (i : Fin 8) : tag i = .F ↔ i = a := by
    have mem : i ∈ Finset.univ.filter (fun t => tag t = .F) ↔ i = a := by
      rw [ha,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using mem
  refine ⟨a,(atF a).mpr rfl,?_⟩
  intro i ne
  cases h : tag i with
  | F => exact (ne ((atF i).mp h)).elim
  | E =>
    have mem : i ∈ Finset.univ.filter (fun t => tag t = .E) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [Finset.card_eq_zero.mp noneE] at mem
    exact (Finset.notMem_empty _ mem).elim
  | T => rfl

/-- For labels 2 mod 4 the range is [-8,8]; for labels 0 mod 4 it is
    [-4,8]. Divisibility is recorded but is not needed by two_points. -/
theorem even_range (n : Fin 7 → ℕ)
    (bound : ∀ i, n i ≤ Binary73.F3Columns93.smallSize i) (j : Fin 7) :
    (4 : ℤ) ∣ Binary73.F3EPairs93.pairHat n j.succ ∧
    -8 ≤ Binary73.F3EPairs93.pairHat n j.succ ∧
      Binary73.F3EPairs93.pairHat n j.succ ≤ 8 := by
  have h := bound j
  have parity : (Binary73.Coincident52.label7 j).val % 4 = 0 ∨
      (Binary73.Coincident52.label7 j).val % 4 = 2 := by
    change 2*(j.val+1) % 4 = 0 ∨ 2*(j.val+1) % 4 = 2
    omega
  simp only [Binary73.F3EPairs93.pairHat_succ,Binary73.F3EPairs93.eCoeff,
    Binary73.F3Columns93.smallSize] at h ⊢
  split_ifs at * <;> omega

noncomputable section
open scoped Classical
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
variable {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem e_ne_zero (pos : Binary73.Trunk51.Position C U) : pos.e ≠ 0 := by
  intro eq
  have h := pos.eight
  rw [eq] at h
  simp [Binary73.Trunk51.outer] at h

theorem real_odd (p : Binary73.Trunk51.Parent C U)
    (fam : Binary73.Trunk51.Family pos ch)
    (one : Binary73.Trunk51.tally fam.tag .F = 1)
    (noneE : Binary73.Trunk51.tally fam.tag .E = 0) :
    ∃ a : Fin 8, Binary73.F1T7.OddProfile
      (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) a := by
  obtain ⟨a,ha,ht⟩ := Binary73.F1T7.tag_one fam.tag one noneE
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
  refine ⟨a,?_⟩
  unfold Binary73.F1T7.OddProfile
  constructor
  · rw [coeff a,ha]
    simp only [Binary73.F3Point93.eFactor, CodeArithmetic.sign]
    split <;> norm_num
  · intro i ne
    rw [coeff i,ht i ne]
    simp only [Binary73.F3Point93.eFactor, CodeArithmetic.sign]
    split <;> norm_num

/-- The seven counts are measured in the same chart and on the same e.
    The zero coefficient is obtained from the actual row mass. -/
theorem real_even (p : Binary73.Trunk51.Parent C U)
    (fam : Binary73.Trunk51.Family pos ch) :
    Binary73.FZero.transform (Binary73.F3EPairs93.sums
      (Binary73.Trunk51.mult ch pos.e.val)) =
      Binary73.F3EPairs93.pairHat (Binary73.F2Short99.oneCount ch pos) ∧
    (∀ i, Binary73.F2Short99.oneCount ch pos i ≤ Binary73.F3Columns93.smallSize i) := by
  have nz := Binary73.F1T7.e_ne_zero pos
  have mass : (∑ j, (Binary73.Trunk51.mult ch pos.e.val j : ℤ)) = 20 := by
    have target : Binary73.F3Transport93.targetMass pos (Binary73.F3Point93.eDir pos) = 20 := by
      unfold Binary73.F3Transport93.targetMass
      rw [if_neg (show (Binary73.F3Point93.eDir pos).val ≠ pos.f from pos.ne),
        if_pos (show (Binary73.F3Point93.eDir pos).val = pos.e from rfl)]
    exact (Binary73.F3Transport93.old_laws p fam (Binary73.F3Point93.eDir pos) nz 0).1.trans target
  exact ⟨Binary73.F3EPairs93.pair_spectrum _ _ mass
    (Binary73.F2Short99.even_counts p ch pos nz),Binary73.F2Short99.count_le p ch pos⟩

theorem excludes_leaf107_core (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) : ¬ Binary73.Trunk51.AtLeaf pos 1 0 7 := by
  rintro ⟨ch,fam,one,noneE,_⟩
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨a,odd⟩ := Binary73.F1T7.real_odd p fam one noneE
  obtain ⟨spec,bounds⟩ := Binary73.F1T7.real_even p fam
  have dc := congrFun spec 0
  rw [Binary73.F3EPairs93.pairHat_zero] at dc
  apply Binary73.F1T7.impossible odd
    (Binary73.F3EPairs93.compatible (Binary73.Trunk51.mult ch pos.e.val)) dc
  intro j
  rw [spec]
  exact (Binary73.F1T7.even_range _ bounds j).2

/-- Compatibility interface only. The proof term ignores the Heavy71 hypothesis. -/
theorem excludes_leaf107 (heavy : Binary73.Heavy71)
    (cell : Binary73.Intrinsic.Cell C U 34) (pos : Binary73.Trunk51.Position C U) :
    ¬ Binary73.Trunk51.AtLeaf pos 1 0 7 :=
  Binary73.F1T7.excludes_leaf107_core cell pos

end

#check Binary73.F1T7.tag_one
#check Binary73.F1T7.even_range
#check Binary73.F1T7.e_ne_zero
#check Binary73.F1T7.real_odd
#check Binary73.F1T7.real_even
#check Binary73.F1T7.excludes_leaf107_core
#check Binary73.F1T7.excludes_leaf107

#print axioms Binary73.F1T7.tag_one
#print axioms Binary73.F1T7.even_range
#print axioms Binary73.F1T7.e_ne_zero
#print axioms Binary73.F1T7.real_odd
#print axioms Binary73.F1T7.real_even
#print axioms Binary73.F1T7.excludes_leaf107_core
#print axioms Binary73.F1T7.excludes_leaf107

end Binary73.F1T7
