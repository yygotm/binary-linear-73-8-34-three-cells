import Binary73.F4Normalize73
import Binary73.FParam49

namespace Binary73.F4Diff74
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72 F4Normalize73
open FZero (chi difference extra evenIndex oddIndex copies copies_count copies_length strings string_mem)
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false



/-- FZero uses frequency first. In chi(x,t), x comes first. -/
def numer (S : Fin 8 → ℤ) (x : Fin 8) : ℤ := -(∑ t, chi t x * S t)

theorem numer_as_sum (S : Fin 8 → ℤ) (x : Fin 8) :
    numer S x = -(∑ t, S t * chi x t) := by
  unfold numer
  apply congrArg (fun a : ℤ => -a)
  apply Finset.sum_congr rfl
  intro t _
  rw [(by decide : ∀ a b : Fin 8, chi a b = chi b a) t x, mul_comm]

def invertDiff (S : Fin 8 → ℤ) : Option (Fin 8 → ℤ) :=
  if ∀ x, numer S x % 4 = 0 then some (fun x => numer S x / 4) else none

def l1 (d : Fin 8 → ℤ) : ℕ := ∑ x, (d x).natAbs

/-- The finite strings in lexicographic order, keeping nondecreasing ones. -/
def unitLists (n : ℕ) : List (List (Fin 8)) :=
  (strings n).filter fun xs => decide (xs.Pairwise (· ≤ ·))

theorem unit_sizes :
    (unitLists 0).length = 1 ∧ (unitLists 1).length = 8 ∧ (unitLists 2).length = 36 := by
  decide +kernel

def assemble (d : Fin 8 → ℤ) (xs : List (Fin 8)) (j : Label) : ℕ :=
  let x : Fin 8 := ⟨j.val / 2, by omega⟩
  (if j.val % 2 = 0 then (d x).toNat else (-(d x)).toNat) + xs.count x

def maskSigns (m : Fin 256) (t : Fin 8) : ℤ := sign ((bits m.val : Word 8) t)

/-- Reject negative remainder before interpreting subtraction in Nat. -/
def ordinary (m : Fin 256) : List (List ℕ) :=
  match invertDiff (maskSigns m) with
  | none => []
  | some d =>
    if l1 d ≤ 4 ∧ (4 - l1 d) % 2 = 0 then
      (unitLists ((4 - l1 d) / 2)).map fun xs => List.ofFn (assemble d xs)
    else []

/-- No restriction on the mass or the size of S t. -/
def HasOdd (k : Label → ℕ) (S : Fin 8 → ℤ) : Prop :=
  ∀ t : Fin 8, hat (fun j => (k j : ℤ)) (oddLabel t) = -2 * S t

theorem numer_eq {k : Label → ℕ} {S : Fin 8 → ℤ} (h : HasOdd k S) (x : Fin 8) :
    numer S x = 4 * difference k x := by
  have ht (t : Fin 8) : FZero.transform (difference k) t = -2 * S t :=
    (odd_transform k t).symm.trans (h t)
  have inv := FZero.inverse (difference k) x
  simp_rw [ht] at inv
  have term (t : Fin 8) : chi t x * (-2 * S t) = -2 * (chi t x * S t) := by ring
  simp_rw [term, ← Finset.mul_sum] at inv
  unfold numer
  omega

theorem invert_exact {k : Label → ℕ} {S : Fin 8 → ℤ} (h : HasOdd k S) :
    invertDiff S = some (difference k) := by
  have ok (x : Fin 8) : numer S x % 4 = 0 := by rw [numer_eq h x]; omega
  rw [invertDiff, if_pos ok]
  apply congrArg (fun d : Fin 8 → ℤ => some d)
  funext x
  rw [numer_eq h x]
  omega

theorem reject_nonintegral (S : Fin 8 → ℤ) (x : Fin 8) (bad : numer S x % 4 ≠ 0) :
    invertDiff S = none ∧ ¬ ∃ k, HasOdd k S := by
  have notAll : ¬ ∀ y, numer S y % 4 = 0 := fun ok => bad (ok x)
  have fail : invertDiff S = none := by rw [invertDiff, if_neg notAll]
  refine ⟨fail, ?_⟩
  rintro ⟨k,hk⟩
  have eq := invert_exact hk
  rw [fail] at eq
  cases eq

/-- Pair decomposition without the mass-eight or ±2 hypotheses of limitRow. -/
theorem pair_parts (k : Label → ℕ) (x : Fin 8) :
    k (evenIndex x) = (difference k x).toNat + extra k x ∧
    k (oddIndex x) = (-(difference k x)).toNat + extra k x := by
  unfold difference extra
  omega

theorem pair_mass (k : Label → ℕ) :
    l1 (difference k) + 2 * (∑ x, extra k x) = ∑ j, k j := by
  have paired : (∑ j, k j) = ∑ x : Fin 8, (k (evenIndex x) + k (oddIndex x)) := by
    simp [Fin.sum_univ_succ, evenIndex, oddIndex]; omega
  rw [paired, l1, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Int.toNat_add_toNat_neg_eq_natAbs]
  have hp := pair_parts k x
  omega

/-- Enumerate each x precisely q_x times in the original order 0,...,7. -/
def unitsOf (k : Label → ℕ) := copies (List.finRange 8) (extra k)

theorem units_count (k : Label → ℕ) (x : Fin 8) :
    (unitsOf k).count x = extra k x := by
  have once : ∀ i : Fin 8, (List.finRange 8).count i = 1 := by decide
  rw [unitsOf, copies_count, once, one_mul]

theorem units_length (k : Label → ℕ) : (unitsOf k).length = ∑ x, extra k x := by
  rw [unitsOf, copies_length, ← List.ofFn_eq_map, List.sum_ofFn]

theorem units_sorted (k : Label → ℕ) : (unitsOf k).Pairwise (· ≤ ·) := by
  unfold unitsOf copies
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · have ordered : (List.finRange 8).Pairwise (· ≤ ·) := by decide
    apply ordered.imp
    intro a b hab x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact hab

theorem units_mem (k : Label → ℕ) : unitsOf k ∈ unitLists (unitsOf k).length :=
  List.mem_filter.mpr ⟨string_mem _, decide_eq_true (units_sorted k)⟩

theorem assemble_exact (k : Label → ℕ) : assemble (difference k) (unitsOf k) = k := by
  funext j
  let x : Fin 8 := ⟨j.val / 2, by omega⟩
  change (if j.val % 2 = 0 then (difference k x).toNat else (-(difference k x)).toNat)
      + (unitsOf k).count x = k j
  rw [units_count]
  by_cases ev : j.val % 2 = 0
  · have hj : evenIndex x = j := Fin.ext (by change 2 * (j.val / 2) = j.val; omega)
    rw [if_pos ev]
    exact (pair_parts k x).1.symm.trans (congrArg k hj)
  · have hj : oddIndex x = j := Fin.ext (by change 2 * (j.val / 2) + 1 = j.val; omega)
    rw [if_neg ev]
    exact (pair_parts k x).2.symm.trans (congrArg k hj)

/-- The witness is fixed by k. The last field is membership of all sixteen
    entries as one list, before any test on the small column types. -/
structure OrdinaryData (k : Label → ℕ) (m : Fin 256) : Prop where
  mass : (∑ j, k j) = 4
  inverted : invertDiff (maskSigns m) = some (difference k)
  parts : ∀ x, k (evenIndex x) = (difference k x).toNat + extra k x ∧
    k (oddIndex x) = (-(difference k x)).toNat + extra k x
  balance : l1 (difference k) + 2 * (∑ x, extra k x) = 4
  fits : l1 (difference k) ≤ 4 ∧ (4 - l1 (difference k)) % 2 = 0
  remainder : (∑ x, extra k x) = (4 - l1 (difference k)) / 2
  length : (unitsOf k).length = (4 - l1 (difference k)) / 2
  short : (unitsOf k).length ≤ 2
  sorted : (unitsOf k).Pairwise (· ≤ ·)
  counts : ∀ x, (unitsOf k).count x = extra k x
  chosen : unitsOf k ∈ unitLists ((4 - l1 (difference k)) / 2)
  exactRow : assemble (difference k) (unitsOf k) = k
  member : List.ofFn k ∈ ordinary m

theorem ordinary_coverage (k : Label → ℕ) (m : Fin 256)
    (mass : (∑ j, k j) = 4) (hd : invertDiff (maskSigns m) = some (difference k)) :
    OrdinaryData k m := by
  have bal := (pair_mass k).trans mass
  have fits : l1 (difference k) ≤ 4 ∧ (4 - l1 (difference k)) % 2 = 0 := by omega
  have rem : (∑ x, extra k x) = (4 - l1 (difference k)) / 2 := by omega
  have len := (units_length k).trans rem
  have chosen : unitsOf k ∈ unitLists ((4 - l1 (difference k)) / 2) := by
    rw [← len]
    exact units_mem k
  refine ⟨mass,hd,pair_parts k,bal,fits,rem,len,by omega,units_sorted k,units_count k,
    chosen,assemble_exact k,?_⟩
  simp only [ordinary, hd, if_pos fits]
  exact List.mem_map.mpr ⟨unitsOf k, chosen,
    congrArg (fun r : Label → ℕ => List.ofFn r) (assemble_exact k)⟩

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

/-- S on all nonzero directions, including e and f, with the original tags. -/
def signal (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (σ : D U pos.Q →ₗ[F] Word 4) (z : D U pos.Q) (t : Fin 8) : ℤ :=
  factor pos (fam.tag (idx t)) z * sign (newPoint fam idx σ t z)

def rowMask (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (σ : D U pos.Q →ₗ[F] Word 4) (z : D U pos.Q) : Fin 256 :=
  cube.symm (truth fam idx σ z)

theorem physical_odd (n : Normalized fam P v h o M idx bD ρ γ σ)
    (z : D U pos.Q) (nz : z.val ≠ 0) :
    HasOdd (readNat ch (back P M o) σ z) (signal fam idx σ z) := by
  intro t
  change hat (readRow ch (back P M o) σ z) (oddLabel t) = -2 * signal fam idx σ z t
  rw [n.odd z nz t, signal, mul_assoc]

theorem physical_inverse (n : Normalized fam P v h o M idx bD ρ γ σ)
    (z : D U pos.Q) (nz : z.val ≠ 0) :
    (∀ x, 4 * difference (readNat ch (back P M o) σ z) x =
      -(∑ t, signal fam idx σ z t * chi x t)) ∧
    invertDiff (signal fam idx σ z) = some (difference (readNat ch (back P M o) σ z)) := by
  have hc := physical_odd n z nz
  exact ⟨fun x => (numer_eq hc x).symm.trans (numer_as_sum _ x), invert_exact hc⟩

theorem ordinary_signal (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (σ : D U pos.Q →ₗ[F] Word 4) (z : D U pos.Q) (ne : z.val ≠ pos.e) (nf : z.val ≠ pos.f) :
    signal fam idx σ z = maskSigns (rowMask fam idx σ z) := by
  have decode : (bits (rowMask fam idx σ z).val : Word 8) = truth fam idx σ z :=
    cube.apply_symm_apply _
  funext t
  rw [signal, factor, if_neg nf, if_neg ne, one_mul, maskSigns, decode] <;> rfl

theorem physical_ordinary (n : Normalized fam P v h o M idx bD ρ γ σ)
    (z : D U pos.Q) (nz : z.val ≠ 0) (ne : z.val ≠ pos.e) (nf : z.val ≠ pos.f) :
    OrdinaryData (readNat ch (back P M o) σ z) (rowMask fam idx σ z) := by
  have total := n.totals z nz
  rw [targetMass, if_neg nf, if_neg ne] at total
  change (∑ j, (readNat ch (back P M o) σ z j : ℤ)) = 4 at total
  have hd := (physical_inverse n z nz).2
  rw [ordinary_signal fam idx σ z ne nf] at hd
  exact ordinary_coverage (readNat ch (back P M o) σ z) (rowMask fam idx σ z)
    (by exact_mod_cast total) hd

/-- The five indices in ordinary_z refer to this very bD, with 1=f and 2=e. -/
theorem ordinary_indices (n : Normalized fam P v h o M idx bD ρ γ σ)
    (i : Fin 8) (hi : 3 ≤ i.val) :
    OrdinaryData (readNat ch (back P M o) σ (bD (bits i.val)))
      (rowMask fam idx σ (bD (bits i.val))) := by
  obtain ⟨n0,n1,n2⟩ := (by decide +kernel : ∀ j : Fin 8, 3 ≤ j.val →
    (bits j.val : Word 3) ≠ 0 ∧ (bits j.val : Word 3) ≠ bits 1 ∧
    (bits j.val : Word 3) ≠ bits 2) i hi
  apply physical_ordinary n
  · intro he
    exact n0 (bD.injective ((Subtype.ext he : bD (bits i.val) = 0).trans (map_zero bD).symm))
  · intro he
    exact n2 (bD.injective ((Subtype.ext he : bD (bits i.val) = eDir pos).trans
      n.original.second.symm))
  · intro he
    exact n1 (bD.injective ((Subtype.ext he : bD (bits i.val) = fDir pos).trans
      n.original.first.symm))

structure DiffRows (fam : Family pos ch) (P : Placement pts) (v h o : Label)
    (M : Word 4 ≃ₗ[F] Word 4) (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
    (ρ γ σ : D U pos.Q →ₗ[F] Word 4) : Prop where
  original : Normalized fam P v h o M idx bD ρ γ σ
  inverted : ∀ z : D U pos.Q, z.val ≠ 0 →
    invertDiff (signal fam idx σ z) = some (difference (readNat ch (back P M o) σ z))
  regular : ∀ z : D U pos.Q, z.val ≠ 0 → z.val ≠ pos.e → z.val ≠ pos.f →
    OrdinaryData (readNat ch (back P M o) σ z) (rowMask fam idx σ z)
  indexed : ∀ i : Fin 8, 3 ≤ i.val →
    OrdinaryData (readNat ch (back P M o) σ (bD (bits i.val)))
      (rowMask fam idx σ (bD (bits i.val)))

theorem diff_at (n : Normalized fam P v h o M idx bD ρ γ σ) :
    DiffRows fam P v h o M idx bD ρ γ σ :=
  ⟨n, fun z nz => (physical_inverse n z nz).2, physical_ordinary n, ordinary_indices n⟩

def WithDiff (fam : Family pos ch) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16) ∧
      ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M ∧ Matches pos ch P v h o M ∧
        ∃ (newToOld : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
          (ρ γ σ : D U pos.Q →ₗ[F] Word 4), DiffRows fam P v h o M newToOld bD ρ γ σ

theorem diff_of_normalized (fam : Family pos ch) (P : Placement pts)
    (norm : WithNormalized fam P) : WithDiff fam P := by
  obtain ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,γ,σ,n⟩ := norm
  exact ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,γ,σ,diff_at n⟩

theorem diff_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ WithDiff fam P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,rows⟩ :=
    normalize_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    diff_of_normalized fam P rows⟩

#check numer_as_sum
#check unit_sizes
#check numer_eq
#check invert_exact
#check reject_nonintegral
#check pair_parts
#check pair_mass
#check units_count
#check units_length
#check units_sorted
#check units_mem
#check assemble_exact
#check ordinary_coverage
#check physical_odd
#check physical_inverse
#check ordinary_signal
#check physical_ordinary
#check ordinary_indices
#check diff_at
#check diff_of_normalized
#check diff_of_leaf
#print axioms numer_as_sum
#print axioms unit_sizes
#print axioms numer_eq
#print axioms invert_exact
#print axioms reject_nonintegral
#print axioms pair_parts
#print axioms pair_mass
#print axioms units_count
#print axioms units_length
#print axioms units_sorted
#print axioms units_mem
#print axioms assemble_exact
#print axioms ordinary_coverage
#print axioms physical_odd
#print axioms physical_inverse
#print axioms ordinary_signal
#print axioms physical_ordinary
#print axioms ordinary_indices
#print axioms diff_at
#print axioms diff_of_normalized
#print axioms diff_of_leaf

end
end Binary73.F4Diff74
