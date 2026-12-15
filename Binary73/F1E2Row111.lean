import Binary73.F1E2Walsh111
import Binary73.F1E2Plane111
import Binary73.F3EPairs93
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
namespace Binary73.F1E2
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

theorem tag_three (tag : Fin 8 → Binary73.Trunk51.Kind)
    (oneF : Binary73.Trunk51.tally tag .F = 1)
    (twoE : Binary73.Trunk51.tally tag .E = 2) :
    ∃ a b c : Fin 8, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      tag a = .F ∧ tag b = .E ∧ tag c = .E ∧
      ∀ i, i ≠ a → i ≠ b → i ≠ c → tag i = .T := by
  obtain ⟨a,atF⟩ := Binary73.F1E1.sole tag .F oneF
  unfold Binary73.Trunk51.tally at twoE
  obtain ⟨b,c,bc,eq⟩ := Finset.card_eq_two.mp twoE
  have atE (i : Fin 8) : tag i = .E ↔ i = b ∨ i = c := by
    have mem : i ∈ Finset.univ.filter (fun t => tag t = .E) ↔ i = b ∨ i = c := by
      rw [eq,Finset.mem_insert,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using mem
  have ha := (atF a).mpr rfl
  have hb := (atE b).mpr (Or.inl rfl)
  have hc := (atE c).mpr (Or.inr rfl)
  have sep (i : Fin 8) (hi : tag i = .E) : a ≠ i := by
    intro same
    rw [← same,ha] at hi
    cases hi
  refine ⟨a,b,c,sep b hb,sep c hc,bc,ha,hb,hc,?_⟩
  intro i ia ib ic
  cases h : tag i with
  | F => exact (ia ((atF i).mp h)).elim
  | E => exact ((atE i).mp h).elim (fun e => (ib e).elim) (fun e => (ic e).elim)
  | T => rfl

noncomputable section
open scoped Classical
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
variable {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem actual_odd (p : Binary73.Trunk51.Parent C U)
    (fam : Binary73.Trunk51.Family pos ch)
    (oneF : Binary73.Trunk51.tally fam.tag .F = 1)
    (twoE : Binary73.Trunk51.tally fam.tag .E = 2) :
    ∃ a b c : Fin 8, fam.tag a = .F ∧ fam.tag b = .E ∧ fam.tag c = .E ∧
      Binary73.F1E2.Profile
        (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) a b c := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc,ht⟩ := Binary73.F1E2.tag_three fam.tag oneF twoE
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
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  unfold Binary73.F1E2.Profile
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

theorem excludes_leaf125 (heavy : Binary73.Heavy71)
    (cell : Binary73.Intrinsic.Cell C U 34) (pos : Binary73.Trunk51.Position C U) :
    ¬ Binary73.Trunk51.AtLeaf pos 1 2 5 := by
  rintro ⟨ch,fam,oneF,twoE,_⟩
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨a,b,c,_,_,_,h⟩ := Binary73.F1E2.actual_odd p fam oneF twoE
  obtain ⟨spec,bounds⟩ := Binary73.F1T7.real_even p fam
  have dc := congrFun spec 0
  rw [Binary73.F3EPairs93.pairHat_zero] at dc
  apply Binary73.F1E2.impossible
    (s := Binary73.F3EPairs93.sums (Binary73.Trunk51.mult ch pos.e.val)) h
    (Binary73.F1E1.difference_cap (Binary73.Trunk51.mult ch pos.e.val)
      (Binary73.F2Short99.cap_e heavy p ch pos))
    (Binary73.F3EPairs93.compatible (Binary73.Trunk51.mult ch pos.e.val)) dc
  intro j
  rw [spec]
  exact Binary73.F1T7.even_range _ bounds j

end

#check Binary73.F1E2.tag_three
#check Binary73.F1E2.actual_odd
#check Binary73.F1E2.excludes_leaf125

#print axioms Binary73.F1E2.tag_three
#print axioms Binary73.F1E2.actual_odd
#print axioms Binary73.F1E2.excludes_leaf125

end Binary73.F1E2
