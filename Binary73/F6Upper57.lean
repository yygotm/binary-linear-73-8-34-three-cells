import Binary73.OuterMixed57

namespace Binary73.F6Upper57
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 Coincident52
open Leaf62056 (good sigma tauTerm tau pairPi pi_identity tau_bound)
open Leaf80054 (shifted)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

/-- Pointwise sharpening. Each of the four real coordinates changes its
    contribution from the a priori +1 bound to the known value -1. -/
theorem term_cut (p : Parent C U) (ch : Chart C U) (pos : Position C U) (a : Label) (j : Fin 73) :
    tauTerm (shifted pos ch a) j ≤
      (if good C j then (1:ℤ) else 0)-2*(if j∈J pos then 1 else 0) := by
  by_cases hj : j∈J pos
  · have g := good_on_J p ch pos hj
    have z := shifted_zero_on_J pos ch a hj
    have m := mixed_on_J p ch pos hj
    norm_num [tauTerm,hj,g,z,sigma,m,sign]
  · rw [if_neg hj]
    unfold tauTerm sigma sign
    split_ifs <;> norm_num

theorem tau_cut (p : Parent C U) (ch : Chart C U) (pos : Position C U) (a : Label) :
    tau (shifted pos ch a) ≤ (nZero C:ℤ)-8 := by
  have sumG : (∑ j : Fin 73,if good C j then (1:ℤ) else 0)=(nZero C:ℤ) := by
    simp [Leaf62056.good,nZero,Finset.sum_boole]
  have sumJ : (∑ j : Fin 73,if j∈J pos then (1:ℤ) else 0)=4 := by
    rw [Finset.sum_ite_mem_eq (J pos) (fun _ => (1:ℤ))]
    simp [card_J p ch pos]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => term_cut p ch pos a j)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,sumG,sumJ] at h
  exact h

theorem tau_le_eleven (p : Parent C U) (ch : Chart C U) (pos : Position C U) (a : Label) :
    tau (shifted pos ch a)≤11 := by
  have h := tau_cut p ch pos a
  have n := budget19 p
  omega

theorem upper54 (heavy : Heavy71) (p : Parent C U) (ch : Chart C U) (pos : Position C U)
    (a : Label) (w : wt (shifted pos ch a).val=54) : pairPi (shifted pos ch a)≤1 := by
  let c := shifted pos ch a
  have wc : wt c.val=54 := w
  have cn : c≠0 := by rintro h; rw [h] at wc; simp [wt] at wc
  have nq : qbit c.val≠0 := fun h => by have hm := (qzero p c).mp h; omega
  have nr : c∉rad C := fun h => nq (qrad p c h)
  have eq := pi_identity heavy p (full_parent p pos.e pos.eight) c cn
  rw [if_neg nr,if_neg nq,wc] at eq
  have cut : tau c≤11 := tau_le_eleven p ch pos a
  change pairPi c≤1
  omega

theorem upper56_off_rad (heavy : Heavy71) (p : Parent C U) (hf : full C) (c : C)
    (w : wt c.val=56) (nr : c∉rad C) : pairPi c≤1 := by
  have cn : c≠0 := by rintro rfl; simp [wt] at w
  have q := (qzero p c).mpr (show wt c.val%4=0 by omega)
  have eq := pi_identity heavy p hf c cn
  rw [if_neg nr,if_pos q,w] at eq
  have up := (abs_le.mp (tau_bound c)).2
  have n := budget19 p
  omega

theorem upper56_on_rad (heavy : Heavy71) (p : Parent C U) (hf : full C) (c : C)
    (w : wt c.val=56) (hr : c∈rad C) : pairPi c≤ -1 := by
  have cn : c≠0 := by rintro rfl; simp [wt] at w
  have eq := pi_identity heavy p hf c cn
  rw [if_pos hr,w] at eq
  have up := (abs_le.mp (tau_bound c)).2
  have n := root_budget p c hr cn
  rw [w] at n
  have nine : (nZero C:ℤ)≤9 := by omega
  omega

/-- Reusable with the very same chart, family and label as the peak case. -/
theorem upper_at_peak (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    {pos : Position C U} {ch : Chart C U} {fam : Family pos ch} {a : Label}
    (pk : F6.Peak fam a) : pairPi (shifted pos ch a)≤1 := by
  have p := (cell_iff.mp cell).1
  rcases pk.2.1 with w|w
  · exact upper54 heavy p ch pos a w
  · have hf := full_parent p pos.e pos.eight
    by_cases hr : shifted pos ch a∈rad C
    · have up := upper56_on_rad heavy p hf _ w hr
      omega
    · exact upper56_off_rad heavy p hf _ w hr

def BoundedPeak (pos : Position C U) (nE nT : Nat) : Prop :=
  ∃ (ch : Chart C U) (fam : Family pos ch),
    tally fam.tag .F=6 ∧ tally fam.tag .E=nE ∧ tally fam.tag .T=nT ∧
    ∃ a : Label, F6.Peak fam a ∧ pairPi (shifted pos ch a)≤1

theorem common_upper (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    (AtLeaf pos 6 1 1 → BoundedPeak pos 1 1) ∧
    (AtLeaf pos 6 0 2 → BoundedPeak pos 0 2) := by
  have lift (nE nT : Nat) (leaf : AtLeaf pos 6 nE nT) : BoundedPeak pos nE nT := by
    obtain ⟨ch,fam,six,e,t,a,pk⟩ := F6.peak_of_leaf heavy cell pos leaf
    exact ⟨ch,fam,six,e,t,a,pk,upper_at_peak heavy cell pk⟩
  exact ⟨lift 1 1,lift 0 2⟩

#check common_upper
#check upper_at_peak
#print axioms card_J
#print axioms shifted_zero_on_J
#print axioms radical_flipper
#print axioms fiber_out
#print axioms D_factor
#print axioms good_on_J
#print axioms mixed_on_J
#print axioms tau_cut
#print axioms tau_le_eleven
#print axioms upper54
#print axioms upper56_off_rad
#print axioms upper56_on_rad
#print axioms common_upper

end
end Binary73.F6Upper57
