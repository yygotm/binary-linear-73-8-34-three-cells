import Binary73.F4Reps87
import Binary73.F6Upper57

namespace Binary73.F4T1
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76 F4SharedCols77 F4TypeOptions78
open F4Refine79 F4OrdinaryPool80 F4ERows81 F4ERefine82 F4Outer83
open Coincident52 (rad nZero qrad card_rad rad_weight_sum dir dir_inj dir_xor)
open Leaf62056 (k pairPi pairTerm tau tauTerm pi_identity)
open scoped BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

abbrev Ix := Fin 8 × Label
def plus (x y : Ix) : Ix := (x.1 ^^^ y.1, x.2 ^^^ y.2)
def low (i : Fin 8) : Ix := (if i.val < 4 then 0 else 1, ⟨i.val % 4, by omega⟩)
def lineAt (xs : List ℕ) (i : Label) : ℕ := (xs[i.val]?).getD 0
def uLine : List ℕ := List.ofFn fun j : Label => (wtLabel j - 34) / 4
def linesOf (rs : Rows) : Fin 8 → List ℕ :=
  Fin.cases uLine fun t => (rs t).values

def weightAt (u : Fin 8) (xs : List ℕ) (a : Label) : ℤ :=
  if u = 0 then (wtLabel a : ℤ) else
  34 + 2 * (if u = 1 then (if a.val < 4 then 1 else 0)
            else (if 4 ≤ a.val then 1 else 0)) + 4 * (lineAt xs a : ℤ)

def peak (xs : List ℕ) : ℤ := Finset.univ.sup' Finset.univ_nonempty (weightAt 1 xs)

theorem lineAt_ofFn (r : Label → ℕ) (j : Label) : lineAt (List.ofFn r) j = r j := by
  rw [lineAt,List.getElem?_ofFn,dif_pos j.isLt] <;> rfl

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

/-- One injection for the whole seven-dimensional section. The zero
    word is included with k=0. The last field refers to the ambient radical. -/
structure Frame (pos : Position C U) (ch : Chart C U) (rs : Rows) where
  word : Ix → C
  inj : Function.Injective word
  zero : word (0,0) = 0
  add : ∀ x y, word (plus x y) = word x + word y
  readK : ∀ u a, k (word (u,a)) = (lineAt (linesOf rs u) a : ℤ)
  readW : ∀ u a, (wt (word (u,a)).val : ℤ) = weightAt u (linesOf rs u) a
  fcoset : ∃ g : Label ≃ Label, ∀ a, word (1,a) = Leaf80054.shifted pos ch (g a)
  roots : ∀ w ∈ rad C, ∃ i : Fin 8, word (low i) = w

theorem peak_exact {rs : Rows} (W : Frame pos ch rs) :
    IsGreatest (Set.range (fun u : U => (wt (pos.f.val + u.val).val : ℤ)))
      (peak (rs 0).values) := by
  obtain ⟨g,hg⟩ := W.fcoset
  have eq (i : Label) : weightAt 1 (rs 0).values i =
      (wt (pos.f.val + (param ch.a (g i)).val).val : ℤ) := by
    change weightAt 1 (linesOf rs 1) i = _
    rw [← W.readW,hg] <;> rfl
  constructor
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset Label))
      (H := Finset.univ_nonempty) (f := weightAt 1 (rs 0).values)
    exact ⟨param ch.a (g i), (eq i).symm.trans hi.symm⟩
  · rintro w ⟨u,rfl⟩
    obtain ⟨i,rfl⟩ := (g.trans (param ch.a)).surjective u
    change (wt (pos.f.val + (param ch.a (g i)).val).val : ℤ) ≤ _
    rw [← eq]
    exact Finset.le_sup' (s := Finset.univ) (f := weightAt 1 (rs 0).values) (Finset.mem_univ i)

def oldAt {Q : Submodule F C} (G : Word 4 ≃ᵃ[F] Word 4) (σ : D U Q →ₗ[F] Word 4)
    (bD : Word 3 ≃ₗ[F] D U Q) (u : Fin 8) : Label ≃ Label :=
  labelsBack (rowMap G (σ (bD (bits u.val))))

def sectionWord {Q : Submodule F C} (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (σ : D U Q →ₗ[F] Word 4) (bD : Word 3 ≃ₗ[F] D U Q) (x : Ix) : C :=
  Leaf62056.point ch (dir bD x.1) (oldAt G σ bD x.1 x.2)

theorem section_inj (pos : Position C U) (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (σ : D U pos.Q →ₗ[F] Word 4) (bD : Word 3 ≃ₗ[F] D U pos.Q) :
    Function.Injective (sectionWord ch G σ bD) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  have eq : (dir bD u,oldAt G σ bD u a) = (dir bD v,oldAt G σ bD v b) := by
    apply (Leaf62056.pointsEquiv pos ch).injective
    rw [Leaf62056.chart_point, Leaf62056.chart_point]
    exact h
  have uv := dir_inj bD (Prod.mk.inj eq).1
  subst v
  exact congrArg (Prod.mk u) ((oldAt G σ bD u).injective (Prod.mk.inj eq).2)

theorem section_add {Q : Submodule F C} (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (σ : D U Q →ₗ[F] Word 4) (bD : Word 3 ≃ₗ[F] D U Q) (x y : Ix) :
    sectionWord ch G σ bD (plus x y) =
      sectionWord ch G σ bD x + sectionWord ch G σ bD y := by
  have ux (i j : Label) : smallWord (i ^^^ j) = smallWord i + smallWord j := by
    apply ch.a.injective
    rw [map_add]
    exact chart_xor ch.a i j
  have dz : bD (bits (x.1 ^^^ y.1).val) = bD (bits x.1.val) + bD (bits y.1.val) :=
    Subtype.ext (dir_xor bD x.1 y.1)
  have eq : oldAt G σ bD (x.1 ^^^ y.1) (x.2 ^^^ y.2) =
      oldAt G σ bD x.1 x.2 ^^^ oldAt G σ bD y.1 y.2 := by
    apply Example50.enumSmall.injective
    change smallWord (oldAt G σ bD (x.1 ^^^ y.1) (x.2 ^^^ y.2)) =
      smallWord (oldAt G σ bD x.1 x.2 ^^^ oldAt G σ bD y.1 y.2)
    rw [ux (oldAt G σ bD x.1 x.2) (oldAt G σ bD y.1 y.2)]
    simp only [oldAt,labelsBack_word,rowMap_apply,ux,dz,map_add]
    abel
  simp only [sectionWord,plus,Leaf62056.point,dir_xor,eq,chart_xor,Submodule.coe_add]
  abel

/-- Every ambient radical vector lies in K or in f+K. -/
theorem old_roots (p : Parent C U) (pos : Position C U) (ch : Chart C U)
    (w : C) (hr : w ∈ rad C) :
    ∃ (z : pos.Q) (i : Label), (z=0 ∨ z=pos.f) ∧ i.val < 4 ∧ Leaf62056.point ch z i = w := by
  obtain ⟨⟨z,i⟩,hi⟩ := (Leaf62056.pointsEquiv pos ch).surjective w
  rw [Leaf62056.chart_point] at hi
  have orth (x : C) : dot w.val x.val = 0 :=
    (dot_comm _ _).trans (DFunLike.congr_fun (Finset.mem_filter.mp hr).2 x)
  have split (x : C) : dot z.val.val x.val + dot (param ch.a i).val.val x.val = 0 := by
    have t := orth x
    rw [← hi,Leaf62056.point,Submodule.coe_add,dot_add_left] at t
    exact t
  have zd : z ∈ D U pos.Q := by
    change Intrinsic.evalOn (Intrinsic.radical U) z.val = 0
    apply LinearMap.ext
    intro x
    have e : dot (param ch.a i).val.val x.val.val = 0 :=
      (dot_comm _ _).trans (DFunLike.congr_fun
        (show Intrinsic.evalOn U x.val = 0 from x.property.2) (param ch.a i))
    change dot z.val.val x.val.val = 0
    simpa only [e,add_zero] using split x.val
  have ki : i.val < 4 := by
    apply (chart_radical p ch i).mp
    refine ⟨(param ch.a i).property,?_⟩
    apply LinearMap.ext
    intro x
    have e : dot z.val.val x.val.val = 0 := DFunLike.congr_fun (pos.aligned z zd) x
    change dot (param ch.a i).val.val x.val.val = 0
    simpa only [e,zero_add] using split x.val
  have q := qrad p w hr
  rw [← hi,Leaf62056.point,Submodule.coe_add,zero_phase p ch pos z zd i,bit_zero,
    show qLabel i = 0 from (by decide : ∀ j : Label, j.val < 4 → qLabel j = 0) i ki,
    add_zero,add_zero] at q
  exact ⟨z,i,(pos.zeroSet z zd).mp ((qzero p z.val).mp q),ki,hi⟩

theorem dir_zero {Q : Submodule F C} (bD : Word 3 ≃ₗ[F] D U Q) : dir bD 0 = 0 := by
  change (bD (bits 0)).val = 0
  rw [show (bits 0 : Word 3) = 0 by decide,map_zero] <;> rfl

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
      weightAt u (linesOf (physicalRows c) u) a := by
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
    (c : OptionRows fam P v h o M idx bD ρ γ σ) : Frame pos ch (physicalRows c) where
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

#check peak_exact
#check section_inj
#check section_add
#check old_roots
#check section_roots
#check section_weight
#check makeFrame
#print axioms peak_exact
#print axioms section_inj
#print axioms section_add
#print axioms old_roots
#print axioms section_roots
#print axioms section_weight
#print axioms makeFrame

end
end Binary73.F4T1
