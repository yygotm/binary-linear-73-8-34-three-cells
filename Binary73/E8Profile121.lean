import Binary73.F3Phase93
import Binary73.F3Point93
import Binary73.F3Transport93
import Binary73.F2Chart100
import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Chart50
import Binary73.Chart51
import Binary73.Rows51
import Binary73.Position51
import Binary73.Parent51
import Binary73.OuterJ57
import Binary73.Columns52
import Binary73.F1Row106
import Binary73.E8Row121
import Binary73.E8Walsh121
import Binary73.OutsideRow51
import Binary73.FZero49
import Binary73.F3Frame94
import Binary73.F4Frame89
import Binary73.F2Rows100
import Binary73.F2Frame101

namespace Binary73.E8T0
abbrev Lines := Fin 8 → List ℕ

def outsideWeight (u : Fin 8) : ℕ := if u = 0 then 0 else if u = 2 then 8 else 4

def inner (lines : Binary73.E8T0.Lines) (u : Fin 8) (a : Fin 16) : ℤ :=
  Binary73.F4T1.weightAt u (lines u) a - Binary73.E8T0.outsideWeight u

def peakDiff (lines : Binary73.E8T0.Lines) : ℕ :=
  ((List.finRange 8).map fun x =>
    (Binary73.F4T1.lineAt (lines 2) (Binary73.FZero.evenIndex x) -
      (Binary73.F4T1.lineAt (lines 2) (Binary73.FZero.oddIndex x) : ℤ)).natAbs).foldl max 0

def innerMax (lines : Binary73.E8T0.Lines) : ℤ :=
  ((List.finRange 8).flatMap fun u => (List.finRange 16).filterMap fun a =>
    if u.val < 2 ∧ a.val < 4 then none else some (Binary73.E8T0.inner lines u a)).foldl max 0

def planeM (lines : Binary73.E8T0.Lines) : ℤ :=
  65 - (((List.finRange 4).map fun a : Fin 4 =>
    Binary73.E8T0.inner lines 0 ⟨a.val,by omega⟩ + Binary73.E8T0.inner lines 1 ⟨a.val,by omega⟩).sum / 4)

def profileOK (lines : Binary73.E8T0.Lines) : Bool :=
  let W := Binary73.E8T0.innerMax lines
  let m := Binary73.E8T0.planeM lines
  decide (Binary73.E8T0.peakDiff lines = 6 ∨
    (Binary73.E8T0.peakDiff lines = 3 ∧ 40 ≤ W ∧
      (77 + m < 2 * W ∨ (W = 40 ∧ m = 3))))

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
  {pos : Binary73.Trunk51.Position C U} {ch : Binary73.Trunk51.Chart C U}
  {G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4}
  {b : BinaryBasics.Word 3 ≃ₗ[CodeArithmetic.F] Binary73.Leaf50.D U pos.Q}
  {σ : Binary73.Leaf50.D U pos.Q →ₗ[CodeArithmetic.F] BinaryBasics.Word 4}

theorem four_inner40 (p : Binary73.Trunk51.Parent C U)
    (pos : Binary73.Trunk51.Position C U) (ch : Binary73.Trunk51.Chart C U)
    (four : Binary73.E8T0.Four (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val))) :
    ∃ a : Fin 16, 4 ≤ a.val ∧
      Binary73.Trunk51.outer U (Binary73.E8T0.eShift pos ch a) = 8 ∧
      40 ≤ (Binary58.wt (Binary73.E8T0.eShift pos ch a).val : ℤ) - 8 := by
  obtain ⟨x,hx,hd⟩ := Binary73.E8T0.four_outside four
  obtain ⟨a,ha,hk⟩ : ∃ a : Fin 16, 4 ≤ a.val ∧ 3 ≤ Binary73.Trunk51.mult ch pos.e.val a := by
    rcases hd with h|h
    · refine ⟨Binary73.FZero.evenIndex x,?_,?_⟩
      · change 4 ≤ 2*x.val
        omega
      · unfold Binary73.FZero.difference at h
        omega
    · refine ⟨Binary73.FZero.oddIndex x,?_,?_⟩
      · change 4 ≤ 2*x.val+1
        omega
      · unfold Binary73.FZero.difference at h
        omega
  refine ⟨a,ha,?_,?_⟩
  · rw [← pos.eight]
    unfold Binary73.Trunk51.outer
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j hj
    change pos.e.val.val j + (Binary73.Trunk51.param ch.a a).val.val j ≠ 0 ↔ _
    rw [Binary73.F6Upper57.outer_kills_U hj,add_zero]
  · have nz := Binary73.F1T7.e_ne_zero pos
    have q : Binary73.Trunk51.qbit pos.e.val.val = 1 :=
      (by decide : ∀ x : CodeArithmetic.F, x ≠ 0 → x = 1) _ (fun h =>
        ((pos.zeroSet pos.e pos.eD).mp ((Binary73.Trunk51.qzero p pos.e.val).mp h)).elim nz pos.ne)
    have w := Binary73.Trunk51.weight_split p ch pos.comp pos.e nz 0
      (Binary73.Trunk51.zero_phase p ch pos pos.e pos.eD) a
    have alpha : Binary73.Trunk51.alpha 1 0 a = 1 :=
      (by decide +kernel : ∀ j : Fin 16, 4 ≤ j.val → Binary73.Trunk51.alpha 1 0 j = 1) a ha
    rw [q,alpha] at w
    change (Binary58.wt (Binary73.E8T0.eShift pos ch a).val : ℤ) =
      34 + 2*1 + 4*(Binary73.Trunk51.mult ch pos.e.val a : ℤ) at w
    omega

theorem four_peak_bound (data : Binary73.F2E2.Setup pos ch G b σ)
    (four : Binary73.E8T0.Four (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val))) :
    Binary73.E8T0.peakDiff (Binary73.F4T1.linesOf (Binary73.F3T4.rewrap (Binary73.F2E1.realRows (pos := pos) ch G b σ))) ≤ 3 := by
  let lines := Binary73.F4T1.linesOf (Binary73.F3T4.rewrap (Binary73.F2E1.realRows (pos := pos) ch G b σ))
  let pull := Binary73.F3Phase93.labelsBack (Binary73.F3Transport93.rowMap G (σ (Binary73.F3Point93.eDir pos)))
  have readAt (j : Fin 16) : Binary73.F4T1.lineAt (lines 2) j = Binary73.Trunk51.mult ch pos.e.val (pull j) := by
    change Binary73.F4T1.lineAt (List.ofFn (Binary73.F3Transport93.readNat ch G σ (b (Binary73.bits 2)))) j = _
    rw [Binary73.F4T1.lineAt_ofFn,data.second] <;> rfl
  have aligned (x : Fin 8) :
      Binary73.Trunk51.smallWord (pull (Binary73.FZero.oddIndex x)) =
        Binary73.Trunk51.smallWord (pull (Binary73.FZero.evenIndex x)) + Binary73.Trunk51.smallWord 1 := by
    have step := (by decide +kernel : ∀ t : Fin 8, Binary73.Trunk51.smallWord (Binary73.FZero.oddIndex t) =
      Binary73.Trunk51.smallWord (Binary73.FZero.evenIndex t) + Binary73.Trunk51.smallWord 1) x
    simp only [pull,Binary73.F3Phase93.labelsBack_word,Binary73.F3Transport93.rowMap_apply,step,map_add,data.stable.fixes]
    <;> abel
  have paired : ∀ i j : Fin 16, Binary73.Trunk51.smallWord j = Binary73.Trunk51.smallWord i + Binary73.Trunk51.smallWord 1 →
      ∃ t : Fin 8, (i = Binary73.FZero.evenIndex t ∧ j = Binary73.FZero.oddIndex t) ∨
        (i = Binary73.FZero.oddIndex t ∧ j = Binary73.FZero.evenIndex t) := by decide +kernel
  let diff := fun x : Fin 8 => (Binary73.F4T1.lineAt (lines 2) (Binary73.FZero.evenIndex x) -
    (Binary73.F4T1.lineAt (lines 2) (Binary73.FZero.oddIndex x) : ℤ)).natAbs
  have le (x : Fin 8) : diff x ≤ 3 := by
    obtain ⟨t,orient⟩ := paired _ _ (aligned x)
    have h := four.2 t
    unfold Binary73.FZero.difference at h
    unfold diff
    rw [readAt,readAt]
    rcases orient with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
      rcases h with h|h|h <;> rw [h] <;> decide
    · rw [a,b,← neg_sub (↑(Binary73.Trunk51.mult ch pos.e.val (Binary73.FZero.evenIndex t)) : ℤ) (↑(Binary73.Trunk51.mult ch pos.e.val (Binary73.FZero.oddIndex t)) : ℤ)]
      rcases h with h|h|h <;> rw [h] <;> decide
  have bound (ys : List ℕ) (all : ∀ y ∈ ys, y ≤ 3) : ∀ n : ℕ, n ≤ 3 → ys.foldl max n ≤ 3 := by
    induction ys with
    | nil => exact fun n hn => hn
    | cons head tail ih =>
      intro n hn
      exact ih (fun y hy => all y (by simp [hy])) (max n head) (max_le hn (all head (by simp)))
  change ((List.finRange 8).map diff).foldl max 0 ≤ 3
  refine bound _ ?_ 0 (by decide)
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact le x

theorem outer_section (p : Binary73.Trunk51.Parent C U) (data : Binary73.F2E2.Setup pos ch G b σ)
    (u : Fin 8) (a : Fin 16) :
    Binary73.Trunk51.outer U (Binary73.F4T1.sectionWord ch G σ b (u,a)) = Binary73.E8T0.outsideWeight u := by
  let z := Binary73.Coincident52.dir b u
  have same : Binary73.Trunk51.outer U (Binary73.F4T1.sectionWord ch G σ b (u,a)) = Binary73.Trunk51.outer U z.val := by
    unfold Binary73.Trunk51.outer
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j hj
    change z.val.val j + (Binary73.Trunk51.param ch.a (Binary73.F4T1.oldAt G σ b u a)).val.val j ≠ 0 ↔ z.val.val j ≠ 0
    rw [Binary73.F6Upper57.outer_kills_U hj,add_zero]
  rw [same]
  have h0 := Binary73.F4T1.dir_zero b
  have h2 : Binary73.Coincident52.dir b 2 = pos.e := congrArg Subtype.val data.second
  by_cases zero : u = 0
  · subst u
    change Binary73.Trunk51.outer U (Binary73.Coincident52.dir b 0).val = 0
    rw [h0] <;> simp [Binary73.Trunk51.outer]
  by_cases e : u = 2
  · subst u
    change Binary73.Trunk51.outer U (Binary73.Coincident52.dir b 2).val = 8
    rw [h2,pos.eight]
  rw [Binary73.E8T0.outsideWeight,if_neg zero,if_neg e]
  exact Binary73.Trunk51.ordinary_outer p ch pos.comp pos.e pos.eight z
    (fun h => zero (Binary73.Coincident52.dir_inj b (h.trans h0.symm)))
    (fun h => e (Binary73.Coincident52.dir_inj b (h.trans h2.symm)))

theorem inner_section (p : Binary73.Trunk51.Parent C U) (data : Binary73.F2E2.Setup pos ch G b σ)
    (u : Fin 8) (a : Fin 16) :
    Binary73.E8T0.inner (Binary73.F4T1.linesOf (Binary73.F3T4.rewrap (Binary73.F2E1.realRows (pos := pos) ch G b σ))) u a =
      (Binary58.wt (Binary73.F4T1.sectionWord ch G σ b (u,a)).val : ℤ) -
      Binary73.Trunk51.outer U (Binary73.F4T1.sectionWord ch G σ b (u,a)) := by
  rw [Binary73.E8T0.outer_section p data,Binary73.F2E2.section_weight p data] <;> rfl
end

#check Binary73.E8T0.Lines
#check Binary73.E8T0.outsideWeight
#check Binary73.E8T0.inner
#check Binary73.E8T0.peakDiff
#check Binary73.E8T0.innerMax
#check Binary73.E8T0.planeM
#check Binary73.E8T0.profileOK
#check Binary73.E8T0.four_inner40
#check Binary73.E8T0.four_peak_bound
#check Binary73.E8T0.outer_section
#check Binary73.E8T0.inner_section

#print axioms Binary73.E8T0.Lines
#print axioms Binary73.E8T0.outsideWeight
#print axioms Binary73.E8T0.inner
#print axioms Binary73.E8T0.peakDiff
#print axioms Binary73.E8T0.innerMax
#print axioms Binary73.E8T0.planeM
#print axioms Binary73.E8T0.profileOK
#print axioms Binary73.E8T0.four_inner40
#print axioms Binary73.E8T0.four_peak_bound
#print axioms Binary73.E8T0.outer_section
#print axioms Binary73.E8T0.inner_section

end Binary73.E8T0
