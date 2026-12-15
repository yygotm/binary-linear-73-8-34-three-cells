import Binary73.F2Rows101
import Binary73.F3Inner95

namespace Binary73.F2E2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Point93 F3Columns93
open F3Transport93 (readNat)
open F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open F2E1 (Stable stable_row_K stable_full_weight realRows)
open F3T4 (rewrap)
open F3T3 (Exterior)
open F4T1 (Ix plus low lineAt uLine linesOf weightAt lineAt_ofFn Frame
  oldAt sectionWord section_inj section_add old_roots dir_zero)
open F4Phase70 (labelsBack_word)
open F4Transport72 (rowMap_apply)
open Coincident52 (rad qrad dir dir_inj)
open Leaf62056 (k)


/- These are exactly the data needed to transport the old section.
   No condition on the number or locations of strong sites is used here. -/
open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U}
variable {G : Word 4 ≃ᵃ[F] Word 4}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {σ : D U pos.Q →ₗ[F] Word 4}

structure Setup (pos : Position C U) (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (b : Word 3 ≃ₗ[F] D U pos.Q) (shift : D U pos.Q →ₗ[F] Word 4) : Prop where
  stable : Stable ch G
  first : b (bits 1) = fDir pos
  second : b (bits 2) = eDir pos
  inK : ∀ z, shift z ∈ oldK ch

theorem old_low (p : Parent C U) (d : Setup pos ch G bD σ) (u : Fin 8) (a : Label) :
    (oldAt G σ bD u a).val < 4 ↔ a.val < 4 := by
  have test : ∀ i : Label, i.val < 4 ↔ qLabel i = 0 := by decide +kernel
  rw [test,test a,q_K p ch,q_K p ch,oldAt,labelsBack_word]
  exact stable_row_K p d.stable (d.inK _) _

theorem section_roots (p : Parent C U) (d : Setup pos ch G bD σ) (w : C) (hr : w ∈ rad C) :
    ∃ i : Fin 8, sectionWord ch G σ bD (low i) = w := by
  obtain ⟨z,l,dis,hl,eq⟩ := old_roots p pos ch w hr
  have d1 : dir bD 1 = pos.f := congrArg Subtype.val d.first
  obtain ⟨u,hu,eu⟩ : ∃ u : Fin 8, (u=0 ∨ u=1) ∧ dir bD u = z := by
    rcases dis with rfl|rfl
    · exact ⟨0,.inl rfl,dir_zero bD⟩
    · exact ⟨1,.inr rfl,d1⟩
  obtain ⟨a,ha⟩ := (oldAt G σ bD u).surjective l
  have al := (old_low p d u a).mp (by rw [ha]; exact hl)
  have cover : ∀ u : Fin 8, ∀ a : Label, (u=0 ∨ u=1) → a.val < 4 →
      ∃ i : Fin 8, low i = (u,a) := by decide +kernel
  obtain ⟨i,hi⟩ := cover u a hu al
  refine ⟨i,?_⟩
  rw [hi]
  change Leaf62056.point ch (dir bD u) (oldAt G σ bD u a) = w
  rw [eu,ha,eq]

theorem section_weight (p : Parent C U) (d : Setup pos ch G bD σ) (u : Fin 8) (a : Label) :
    (wt (sectionWord ch G σ bD (u,a)).val : ℤ) =
      weightAt u (linesOf (rewrap (realRows (pos := pos) ch G bD σ)) u) a := by
  have d0 := dir_zero bD
  have d1 : dir bD 1 = pos.f := congrArg Subtype.val d.first
  cases u using Fin.cases with
  | zero =>
    let g := oldAt G σ bD 0
    have g0 : g 0 = 0 := by
      apply Example50.enumSmall.injective
      change smallWord (g 0) = smallWord 0
      simp only [g,oldAt,labelsBack_word,rowMap_apply,
        show smallWord 0 = 0 by decide, show (bits (0:Fin 8).val : Word 3)=0 by decide,
        map_zero,add_zero]
    have g1 : g 1 = 1 := by
      apply Example50.enumSmall.injective
      change smallWord (g 1) = smallWord 1
      simp only [g,oldAt,labelsBack_word,rowMap_apply,d.stable.fixes,
        show (bits (0:Fin 8).val : Word 3)=0 by decide,map_zero,add_zero]
    have eq : wtLabel (g a) = wtLabel a := by
      apply (by decide +kernel : ∀ i j : Label, (i=0 ↔ j=0) → (i=1 ↔ j=1) →
        (i.val < 4 ↔ j.val < 4) → wtLabel i = wtLabel j)
      · exact ⟨fun h => g.injective (h.trans g0.symm),fun h => (congrArg g h).trans g0⟩
      · exact ⟨fun h => g.injective (h.trans g1.symm),fun h => (congrArg g h).trans g1⟩
      · exact old_low p d 0 a
    change (wt ((dir bD 0).val + (param ch.a (g a)).val).val : ℤ) = (wtLabel a : ℤ)
    rw [d0,Submodule.coe_zero,zero_add,ch.w,eq]
  | succ t =>
    let z := bD (bits t.succ.val)
    have nz : z.val ≠ 0 := fun e => Fin.succ_ne_zero t (dir_inj bD (e.trans d0.symm))
    have q : qbit z.val.val.val = if t.succ = 1 then 0 else 1 := by
      have iff : qbit z.val.val.val = 0 ↔ t.succ = 1 := by
        rw [qzero p z.val.val,pos.zeroSet z.val z.property,or_iff_right nz]
        change dir bD t.succ = pos.f ↔ _
        rw [← d1, (dir_inj bD).eq_iff]
      split
      · exact iff.mpr (by assumption)
      · exact (by decide : ∀ x : F, x ≠ 0 → x = 1) _ (mt iff.mp (by assumption))
    have alphaEq : ∀ (t : Fin 7) (a : Label),
        alpha (if t.succ = 1 then 0 else 1) 0 a =
        (if t.succ = 1 then (if a.val < 4 then 1 else 0) else (if 4 ≤ a.val then 1 else 0)) :=
      by decide +kernel
    have w := stable_full_weight (pos := pos) p d.stable d.inK z nz a
    rw [Coincident52.fullRow,q,alphaEq] at w
    change _ = weightAt t.succ (List.ofFn (readNat ch G σ z)) a
    rw [weightAt, if_neg (Fin.succ_ne_zero t),lineAt_ofFn]
    exact w.symm

def makeFrame (p : Parent C U) (d : Setup pos ch G bD σ) : Frame pos ch (rewrap (realRows (pos := pos) ch G bD σ)) where
  word := sectionWord ch G σ bD
  inj := section_inj pos ch _ σ bD
  zero := by
    have eq := section_add ch G σ bD (0,0) (0,0)
    rw [show plus (0,0) (0,0) = (0,0) by decide] at eq
    exact (add_left_cancel ((add_zero _).trans eq)).symm
  add := section_add ch _ σ bD
  readK := by
    intro u a
    cases u using Fin.cases with
    | zero =>
      have w := section_weight p d 0 a
      have natEq : wt (sectionWord ch G σ bD (0,a)).val = wtLabel a :=
        Int.ofNat_inj.mp w
      change k _ = (lineAt uLine a : ℤ)
      rw [Leaf62056.k,natEq,uLine,lineAt_ofFn]
    | succ t =>
      change _ = (lineAt (List.ofFn (readNat ch G σ (bD (bits t.succ.val)))) a : ℤ)
      rw [lineAt_ofFn] <;> rfl
  readW := section_weight p d
  fcoset := by
    refine ⟨oldAt G σ bD 1,?_⟩
    intro a
    have d1 : dir bD 1 = pos.f := congrArg Subtype.val d.first
    change Leaf62056.point ch (dir bD 1) _ = _
    rw [d1] <;> rfl
  roots := section_roots p d


theorem actual_exterior (p : Parent C U) (d : Setup pos ch G bD σ) :
    Exterior (makeFrame p d) := by
  intro j hj
  have d2 : dir bD 2 = pos.e := congrArg Subtype.val d.second
  change (dir bD 2).val.val j +
    (param ch.a (oldAt G σ bD 2 0)).val.val j = 1
  rw [d2,F6Upper57.outer_kills_U hj,add_zero,F6Upper57.e_bit p pos hj]


#check old_low
#check section_roots
#check section_weight
#check makeFrame
#check actual_exterior
#print axioms old_low
#print axioms section_roots
#print axioms section_weight
#print axioms makeFrame
#print axioms actual_exterior

end
end Binary73.F2E2
