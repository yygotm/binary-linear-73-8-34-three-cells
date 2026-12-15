import Binary73.F3Count95

namespace Binary73.F3T3
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open Coincident52 (rad nZero rad_weight_sum pol gauss mixed twice_mixed)
open Leaf62056 (tau tauTerm)
open F4T1 (Ix plus low Frame weightAt Box Holds least least_le shape one_shape
  translate_sum demand demand_le bonus radCost cost_le)
open F4T2 (phase cut cut_out phase_zero pol_section highW)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- Repeating a shift is the single-word bound. The credit is for two
    words and is in the same scale as the two other demands. -/
def fails (box : Box) (a b : Label) (wa wb : ℤ) (s : Fin 7) : Bool :=
  decide (1168 + bonus (1,a) s + bonus (1,b) s <
    demand box (1,a) wa + demand box (1,b) wb + 128 +
    4 * radCost box (1,a) (1,b) s + credit box)

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : F4Refine79.Rows} {box : Box}

theorem fixed_bits (p : Parent C U) (W : Frame pos ch rs) (ext : Exterior W)
    (s : Fin 7) (hs : (shape s).image W.word = rad C)
    {j : Fin 73} (hj : j ∈ F6Upper57.J pos ∪ innerSites W) :
    Leaf62056.good C j ∧ mixed (column C j) = -16 ∧
      ∀ a : Label, a.val < 4 → (W.word (1,a)).val j = 0 := by
  rcases Finset.mem_union.mp hj with ho | hi
  · obtain ⟨g,hg⟩ := W.fcoset
    refine ⟨F6Upper57.good_on_J p ch pos ho,F6Upper57.mixed_on_J p ch pos ho,?_⟩
    intro a _
    rw [hg a]
    exact F6Upper57.shifted_zero_on_J pos ch (g a) ho
  · have h := (Finset.mem_filter.mp hi).2
    obtain ⟨good,neg⟩ := negative_column p W ext s hs h
    exact ⟨good,neg,fun a ha => h (1,a) ha⟩

theorem corrected_joint (p : Parent C U) (W : Frame pos ch rs) (ext : Exterior W)
    (s : Fin 7) (hs : (shape s).image W.word = rad C)
    (a b : Label) (ha : a.val < 4) (hb : b.val < 4) :
    tau (W.word (1,a)) + tau (W.word (1,b)) ≤ (nZero C:ℤ) +
      (∑ j : Fin 73, if Leaf62056.good C j then
        sign ((W.word (1,a)+W.word (1,b)).val j) else 0)
      - 16 - 4 * ((innerSites W).card:ℤ) := by
  let S := F6Upper57.J pos ∪ innerSites W
  let x := W.word (1,a)
  let y := W.word (1,b)
  have dis : Disjoint (F6Upper57.J pos) (innerSites W) := by
    refine Finset.disjoint_left.mpr ?_
    intro j ho hi
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp ho).1)
      (silent_inside W ext (Finset.mem_filter.mp hi).2)
  have card : S.card = 4 + (innerSites W).card := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint dis,F6Upper57.card_J p ch pos]
  have each (j : Fin 73) : tauTerm x j + tauTerm y j ≤
      (if Leaf62056.good C j then (1:ℤ) else 0) +
      (if Leaf62056.good C j then sign ((x+y).val j) else 0)
      - 4 * (if j ∈ S then 1 else 0) := by
    by_cases hj : j ∈ S
    · obtain ⟨g,m,z⟩ := fixed_bits p W ext s hs hj
      have hx : x.val j = 0 := z a ha
      have hy : y.val j = 0 := z b hb
      rw [Submodule.coe_add,Pi.add_apply,hx,hy]
      norm_num [tauTerm,g,Leaf62056.sigma,m,hx,hy,hj,sign]
    · rw [if_neg hj,mul_zero,sub_zero,Submodule.coe_add,Pi.add_apply,sign_add]
      unfold tauTerm Leaf62056.sigma sign
      split_ifs <;> norm_num
  have g : (∑ j : Fin 73,if Leaf62056.good C j then (1:ℤ) else 0)=(nZero C:ℤ) := by
    simp [Leaf62056.good,nZero,Finset.sum_boole]
  have n : (∑ j : Fin 73, if j ∈ S then (1:ℤ) else 0) = 4 + ((innerSites W).card:ℤ) := by
    rw [Finset.sum_ite_mem_eq S (fun _ => (1:ℤ))]
    simp [card]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,g,n] at h
  change tau x + tau y ≤ (nZero C:ℤ) +
      (∑ j : Fin 73, if Leaf62056.good C j then sign ((x+y).val j) else 0)
      - 16 - 4 * ((innerSites W).card:ℤ)
  unfold tau
  omega

theorem no_fail (heavy : Heavy71) (p : Parent C U) (W : Frame pos ch rs)
    (ext : Exterior W) (inside : Holds box rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C)
    (a b : Label) (ha : a.val < 4) (hb : b.val < 4) :
    fails box a b (wt (W.word (1,a)).val) (wt (W.word (1,b)).val) s ≠ true := by
  intro test
  have dx := demand_le heavy p W inside s hs (1,a) (show (1 : Fin 8) ≠ 0 by decide)
  have dy := demand_le heavy p W inside s hs (1,b) (show (1 : Fin 8) ≠ 0 by decide)
  have cost := cost_le W inside s hs (1,a) (1,b)
  have rwts := rad_weight_sum p
  have trans := translate_sum p (W.word (1,a) + W.word (1,b))
  have joint := corrected_joint p W ext s hs a b ha hb
  have cr := credit_le W inside
  unfold fails at test
  have bad := of_decide_eq_true test
  omega

#check fixed_bits
#check corrected_joint
#check no_fail
#print axioms fixed_bits
#print axioms corrected_joint
#print axioms no_fail

end
end Binary73.F3T3
