import Binary73.F4SharedCols77

namespace Binary73.F4TypeOptions78
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76 F4SharedCols77
open FZero (copies copies_count strings string_mem)
open Coincident52 (numOn readBit)
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false



def pointOptions (m : ℕ) : List (List (Fin 8)) :=
  (unitLists m).filter fun xs => decide (∀ q : Fin 8, xs.count q ≤ 2)

def pointBit (q u : Fin 8) : ℕ := countBits 3 (q.val &&& u.val) % 2

/-- Entry t is the direction u = t+1. Position 0 of the profile reads f. -/
def profileOf (xs : List (Fin 8)) (t : Fin 7) : ℕ :=
  (xs.map (fun q => pointBit q t.succ)).sum

def typeOptions (m : ℕ) : List (Fin 7 → ℕ) :=
  (pointOptions m).map profileOf

/-- Candidate indices, as an integer bit set.
    t is zero based; the direction z is t.val + 1. -/
def matchRegion (m : ℕ) (t : Fin 7) (n : ℕ) : Finset (Fin (typeOptions m).length) :=
  Finset.univ.filter fun r => (typeOptions m).get r t = n

theorem mem_matchRegion (m : ℕ) (t : Fin 7) (n : ℕ) (r : Fin (typeOptions m).length) :
    r ∈ matchRegion m t n ↔ (typeOptions m).get r t = n := by
  simp only [matchRegion, Finset.mem_filter, Finset.mem_univ, true_and]

theorem pointBit_eq : ∀ q u : Fin 8, pointBit q u = readBit u q := by decide +kernel

theorem profileOf_apply (xs : List (Fin 8)) (t : Fin 7) :
    profileOf xs t = numOn t.succ xs := by
  have eq : (fun q => pointBit q t.succ) = readBit t.succ :=
    funext (fun q => pointBit_eq q t.succ)
  rw [profileOf, eq] <;> rfl

theorem strings_length (m : ℕ) (xs : List (Fin 8)) (h : xs ∈ strings m) :
    xs.length = m := by
  induction m generalizing xs with
  | zero =>
    have e : xs = [] := by simpa only [strings, List.mem_singleton] using h
    rw [e] <;> rfl
  | succ m ih =>
    rw [strings] at h
    obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hq
    rw [List.length_cons, ih ys hy]

/-- A characterization of the local list only. It makes no existence claim
    about a parent code. -/
theorem pointOptions_spec (m : ℕ) (xs : List (Fin 8)) :
    xs ∈ pointOptions m ↔ xs.length = m ∧ xs.Pairwise (· ≤ ·) ∧
      ∀ q : Fin 8, xs.count q ≤ 2 := by
  unfold pointOptions unitLists
  constructor
  · intro h
    obtain ⟨hu,hc⟩ := List.mem_filter.mp h
    obtain ⟨hs,ho⟩ := List.mem_filter.mp hu
    exact ⟨strings_length m xs hs, of_decide_eq_true ho, of_decide_eq_true hc⟩
  · rintro ⟨hl,ho,hc⟩
    have hs : xs ∈ strings m := by rw [← hl]; exact string_mem xs
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hs, decide_eq_true ho⟩,
      decide_eq_true hc⟩

/-- Retain the exact number of copies of each of the eight values. -/
def ascending (xs : List (Fin 8)) : List (Fin 8) :=
  copies (List.finRange 8) (fun q => xs.count q)

theorem ascending_count (xs : List (Fin 8)) (q : Fin 8) :
    (ascending xs).count q = xs.count q := by
  have once : ∀ v : Fin 8, (List.finRange 8).count v = 1 := by decide
  rw [ascending, copies_count, once, one_mul]

theorem ascending_perm (xs : List (Fin 8)) : (ascending xs).Perm xs :=
  List.perm_iff_count.mpr (ascending_count xs)

theorem ascending_length (xs : List (Fin 8)) : (ascending xs).length = xs.length :=
  (ascending_perm xs).length_eq

theorem ascending_order (xs : List (Fin 8)) : (ascending xs).Pairwise (· ≤ ·) := by
  unfold ascending copies
  apply List.pairwise_flatMap.mpr
  constructor
  · intro q _
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · have ordered : (List.finRange 8).Pairwise (· ≤ ·) := by decide
    apply ordered.imp
    intro a b hab x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact hab

theorem ascending_numOn (xs : List (Fin 8)) (u : Fin 8) :
    numOn u (ascending xs) = numOn u xs :=
  (List.Perm.map (readBit u) (ascending_perm xs)).sum_eq

theorem ascending_profile (xs : List (Fin 8)) :
    profileOf (ascending xs) = profileOf xs := by
  funext t
  rw [profileOf_apply, profileOf_apply, ascending_numOn]

theorem ascending_mem {m : ℕ} {xs : List (Fin 8)} (len : xs.length = m)
    (two : ∀ q : Fin 8, xs.count q ≤ 2) : ascending xs ∈ pointOptions m :=
  (pointOptions_spec m (ascending xs)).mpr
    ⟨(ascending_length xs).trans len, ascending_order xs,
      fun q => (ascending_count xs q).le.trans (two q)⟩

theorem typeOptions_mem {m : ℕ} {xs : List (Fin 8)} (len : xs.length = m)
    (two : ∀ q : Fin 8, xs.count q ≤ 2) : profileOf xs ∈ typeOptions m := by
  unfold typeOptions
  exact List.mem_map.mpr ⟨ascending xs, ascending_mem len two, ascending_profile xs⟩

/-- Lengths before any row test. Computing the seven entries is unnecessary. -/
theorem size_three : (typeOptions 3).length = 112 := by
  rw [typeOptions, List.length_map] <;> decide +kernel

theorem size_four : (typeOptions 4).length = 266 := by
  rw [typeOptions, List.length_map] <;> decide +kernel


theorem direction_order :
    List.ofFn (fun t : Fin 7 => t.succ.val) = [1,2,3,4,5,6,7] := by decide +kernel

/-- Pick one bit position before quantifying over the directions. -/
theorem match_witness {m : ℕ} {f : Fin 7 → ℕ} (h : f ∈ typeOptions m) :
    ∃ r : Fin (typeOptions m).length, (typeOptions m).get r = f ∧
      ∀ t : Fin 7, r ∈ matchRegion m t (f t) := by
  obtain ⟨r,hr⟩ := List.mem_iff_get.mp h
  exact ⟨r,hr,fun t => (mem_matchRegion m t (f t) r).mpr (congrFun hr t)⟩

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U Q : Submodule F C}

/-- Fix the block i and read its seven counts in the order of type_options. -/
def actualProfile (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (b : Word 3 ≃ₗ[F] D U Q) (σ : D U Q →ₗ[F] Word 4) (i t : Fin 7) : ℕ :=
  physicalCount ch G σ (b (bits t.succ.val)) i

variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

theorem physical_ascending (c : SharedRows fam P v h o M idx bD ρ γ σ) (i : Fin 7) :
    ascending (physicalLists c.original i) ∈ pointOptions (smallSize i) :=
  ascending_mem (c.lengths i) (c.multiplicity i)

theorem physical_profile (c : SharedRows fam P v h o M idx bD ρ γ σ) (i : Fin 7) :
    profileOf (physicalLists c.original i) = actualProfile ch (back P M o) bD σ i := by
  funext t
  rw [profileOf_apply]
  exact c.reads i t.succ

theorem physical_member (c : SharedRows fam P v h o M idx bD ρ γ σ) (i : Fin 7) :
    actualProfile ch (back P M o) bD σ i ∈ typeOptions (smallSize i) := by
  rw [← physical_profile c i]
  exact typeOptions_mem (c.lengths i) (c.multiplicity i)

theorem physical_match (c : SharedRows fam P v h o M idx bD ρ γ σ) (i : Fin 7) :
    ∃ r : Fin (typeOptions (smallSize i)).length,
      (typeOptions (smallSize i)).get r = actualProfile ch (back P M o) bD σ i ∧
      ∀ t : Fin 7, r ∈ matchRegion (smallSize i) t
        (physicalCount ch (back P M o) σ (bD (bits t.succ.val)) i) :=
  match_witness (physical_member c i)

/-- In row t the seven outputs of smallCountsList are the entries at t of
    the very same sorted physical lists, in block order. -/
theorem indexed_profile (c : SharedRows fam P v h o M idx bD ρ γ σ) (t : Fin 7) :
    smallCountsList (List.ofFn (readNat ch (back P M o) σ (bD (bits t.succ.val))))
        (if t.succ = 1 then 1 else -1) =
      some (List.ofFn (fun i : Fin 7 => profileOf (ascending (physicalLists c.original i)) t)) := by
  rw [c.indexed t.succ (Fin.succ_ne_zero t)]
  apply congrArg (fun ns : Fin 7 → ℕ => some (List.ofFn ns))
  funext i
  rw [ascending_profile, profileOf_apply]

structure OptionRows (fam : Family pos ch) (P : Placement pts) (v h o : Label)
    (M : Word 4 ≃ₗ[F] Word 4) (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
    (ρ γ σ : D U pos.Q →ₗ[F] Word 4) : Prop where
  original : SharedRows fam P v h o M idx bD ρ γ σ
  sortedPoints : ∀ i, ascending (physicalLists original.original i) ∈ pointOptions (smallSize i)
  member : ∀ i, actualProfile ch (back P M o) bD σ i ∈ typeOptions (smallSize i)
  matched : ∀ i : Fin 7, ∃ r : Fin (typeOptions (smallSize i)).length,
    (typeOptions (smallSize i)).get r = actualProfile ch (back P M o) bD σ i ∧
    ∀ t : Fin 7, r ∈ matchRegion (smallSize i) t
      (physicalCount ch (back P M o) σ (bD (bits t.succ.val)) i)
  indexed : ∀ t : Fin 7,
    smallCountsList (List.ofFn (readNat ch (back P M o) σ (bD (bits t.succ.val))))
        (if t.succ = 1 then 1 else -1) =
      some (List.ofFn (fun i : Fin 7 => profileOf (ascending (physicalLists original.original i)) t))

theorem options_at (c : SharedRows fam P v h o M idx bD ρ γ σ) :
    OptionRows fam P v h o M idx bD ρ γ σ :=
  ⟨c, physical_ascending c, physical_member c, physical_match c, indexed_profile c⟩

def WithTypeOptions (fam : Family pos ch) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16) ∧
      ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M ∧ Matches pos ch P v h o M ∧
        ∃ (newToOld : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
          (ρ γ σ : D U pos.Q →ₗ[F] Word 4), OptionRows fam P v h o M newToOld bD ρ γ σ

theorem options_of_shared (fam : Family pos ch)
    (P : Placement pts) (rows : WithShared fam P) : WithTypeOptions fam P := by
  obtain ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,γ,σ,d⟩ := rows
  exact ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,γ,σ,options_at d⟩

theorem options_of_leaf (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ WithTypeOptions fam P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,rows⟩ :=
    shared_of_leaf heavy cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    options_of_shared fam P rows⟩

#check mem_matchRegion
#check pointBit_eq
#check profileOf_apply
#check strings_length
#check pointOptions_spec
#check ascending_count
#check ascending_perm
#check ascending_length
#check ascending_order
#check ascending_numOn
#check ascending_profile
#check ascending_mem
#check typeOptions_mem
#check size_three
#check size_four
#check direction_order
#check match_witness
#check physical_ascending
#check physical_profile
#check physical_member
#check physical_match
#check indexed_profile
#check options_at
#check options_of_shared
#check options_of_leaf
#print axioms mem_matchRegion
#print axioms pointBit_eq
#print axioms profileOf_apply
#print axioms strings_length
#print axioms pointOptions_spec
#print axioms ascending_count
#print axioms ascending_perm
#print axioms ascending_length
#print axioms ascending_order
#print axioms ascending_numOn
#print axioms ascending_profile
#print axioms ascending_mem
#print axioms typeOptions_mem
#print axioms size_three
#print axioms size_four
#print axioms direction_order
#print axioms match_witness
#print axioms physical_ascending
#print axioms physical_profile
#print axioms physical_member
#print axioms physical_match
#print axioms indexed_profile
#print axioms options_at
#print axioms options_of_shared
#print axioms options_of_leaf

end
end Binary73.F4TypeOptions78
