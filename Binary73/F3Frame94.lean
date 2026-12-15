import Binary73.F3Trace94
import Binary73.F4Cut91

/- Only the generic section, radical and comparison API of F4Cut91.
   Rewrap each row without changing any of its counts or entries. -/
namespace Binary73.F3T4
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Std93 F3Bridge93 F3Rows93 F3Point93 F3Diff93 F3Columns93 F3EPairs93
open F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3ERows93 F3Outer93 F3Cache93
open F3T5 (atIndex exists_index atRow atMask keyOf Key domainBits emptySlot eVectors)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open F3Transport93 (readNat)
open F4T1 (Ix plus low lineAt uLine linesOf weightAt lineAt_ofFn Frame
  oldAt sectionWord section_inj section_add old_roots dir_zero)
open F4Phase70 (labelsBack_word)
open F4Transport72 (rowMap_apply)
open Coincident52 (rad qrad dir dir_inj)
open Leaf62056 (k)

def rewrap (rs : Rows) : F4Refine79.Rows := fun t => ⟨(rs t).counts,(rs t).values⟩

theorem rewrap_exact (rs : Rows) (t : Fin 7) :
    (rewrap rs t).counts = (rs t).counts ∧ linesOf (rewrap rs) t.succ = (rs t).values :=
  ⟨rfl,rfl⟩

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}


theorem old_low (p : Parent C U) (br : Bridge pos ch P v h o M)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) (u : Fin 8) (a : Label) :
    (oldAt (back P M o) σ bD u a).val < 4 ↔ a.val < 4 := by
  have test : ∀ i : Label, i.val < 4 ↔ qLabel i = 0 := by decide +kernel
  rw [test,test a,q_K p ch,q_K p ch,oldAt,labelsBack_word]
  exact row_K p br ((same_diff c).original.inK _) _

theorem section_roots (p : Parent C U) (br : Bridge pos ch P v h o M)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) (w : C) (hr : w ∈ rad C) :
    ∃ i : Fin 8, sectionWord ch (back P M o) σ bD (low i) = w := by
  obtain ⟨z,l,dis,hl,eq⟩ := old_roots p pos ch w hr
  have d1 : dir bD 1 = pos.f := congrArg Subtype.val (same_diff c).original.original.first
  obtain ⟨u,hu,eu⟩ : ∃ u : Fin 8, (u=0 ∨ u=1) ∧ dir bD u = z := by
    rcases dis with rfl|rfl
    · exact ⟨0,.inl rfl,dir_zero bD⟩
    · exact ⟨1,.inr rfl,d1⟩
  obtain ⟨a,ha⟩ := (oldAt (back P M o) σ bD u).surjective l
  have al := (old_low p br c u a).mp (by rw [ha]; exact hl)
  have cover : ∀ u : Fin 8, ∀ a : Label, (u=0 ∨ u=1) → a.val < 4 →
      ∃ i : Fin 8, low i = (u,a) := by decide +kernel
  obtain ⟨i,hi⟩ := cover u a hu al
  refine ⟨i,?_⟩
  rw [hi]
  change Leaf62056.point ch (dir bD u) (oldAt (back P M o) σ bD u a) = w
  rw [eu,ha,eq]

theorem section_weight (p : Parent C U) (br : Bridge pos ch P v h o M)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) (u : Fin 8) (a : Label) :
    (wt (sectionWord ch (back P M o) σ bD (u,a)).val : ℤ) =
      weightAt u (linesOf (rewrap (physicalRows c)) u) a := by
  have d0 := dir_zero bD
  have d1 : dir bD 1 = pos.f := congrArg Subtype.val (same_diff c).original.original.first
  cases u using Fin.cases with
  | zero =>
    let g := oldAt (back P M o) σ bD 0
    have g0 : g 0 = 0 := by
      apply Example50.enumSmall.injective
      change smallWord (g 0) = smallWord 0
      simp only [g,oldAt,labelsBack_word,rowMap_apply,
        show smallWord 0 = 0 by decide, show (bits (0:Fin 8).val : Word 3)=0 by decide,
        map_zero,add_zero]
    have g1 : g 1 = 1 := by
      apply Example50.enumSmall.injective
      change smallWord (g 1) = smallWord 1
      simp only [g,oldAt,labelsBack_word,rowMap_apply,br.fixes,
        show (bits (0:Fin 8).val : Word 3)=0 by decide,map_zero,add_zero]
    have eq : wtLabel (g a) = wtLabel a := by
      apply (by decide +kernel : ∀ i j : Label, (i=0 ↔ j=0) → (i=1 ↔ j=1) →
        (i.val < 4 ↔ j.val < 4) → wtLabel i = wtLabel j)
      · exact ⟨fun h => g.injective (h.trans g0.symm),fun h => (congrArg g h).trans g0⟩
      · exact ⟨fun h => g.injective (h.trans g1.symm),fun h => (congrArg g h).trans g1⟩
      · exact old_low p br c 0 a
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
    have w := full_weight p br (same_diff c).original z nz a
    rw [Coincident52.fullRow,q,alphaEq] at w
    change _ = weightAt t.succ (List.ofFn (readNat ch (back P M o) σ z)) a
    rw [weightAt, if_neg (Fin.succ_ne_zero t),lineAt_ofFn]
    exact w.symm

def makeFrame (p : Parent C U) (br : Bridge pos ch P v h o M)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) : Frame pos ch (rewrap (physicalRows c)) where
  word := sectionWord ch (back P M o) σ bD
  inj := section_inj pos ch _ σ bD
  zero := by
    have eq := section_add ch (back P M o) σ bD (0,0) (0,0)
    rw [show plus (0,0) (0,0) = (0,0) by decide] at eq
    exact (add_left_cancel ((add_zero _).trans eq)).symm
  add := section_add ch _ σ bD
  readK := by
    intro u a
    cases u using Fin.cases with
    | zero =>
      have w := section_weight p br c 0 a
      have natEq : wt (sectionWord ch (back P M o) σ bD (0,a)).val = wtLabel a :=
        Int.ofNat_inj.mp w
      change k _ = (lineAt uLine a : ℤ)
      rw [Leaf62056.k,natEq,uLine,lineAt_ofFn]
    | succ t =>
      change _ = (lineAt (List.ofFn (readNat ch (back P M o) σ (bD (bits t.succ.val)))) a : ℤ)
      rw [lineAt_ofFn] <;> rfl
  readW := section_weight p br c
  fcoset := by
    refine ⟨oldAt (back P M o) σ bD 1,?_⟩
    intro a
    have d1 : dir bD 1 = pos.f := congrArg Subtype.val (same_diff c).original.original.first
    change Leaf62056.point ch (dir bD 1) _ = _
    rw [d1] <;> rfl
  roots := section_roots p br c


#check rewrap_exact
#check old_low
#check section_roots
#check section_weight
#check makeFrame
#print axioms rewrap_exact
#print axioms old_low
#print axioms section_roots
#print axioms section_weight
#print axioms makeFrame

end
end Binary73.F3T4
