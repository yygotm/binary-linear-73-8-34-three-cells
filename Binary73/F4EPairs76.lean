import Binary73.F4Columns75

namespace Binary73.F4EPairs76
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75
open FZero (chi transform difference evenIndex oddIndex)
open Coincident52 (label7)
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false



def sums (k : Label → ℕ) (x : Fin 8) : ℤ :=
  (k (evenIndex x) : ℤ) + (k (oddIndex x) : ℤ)

def eCoeff (n : Fin 7 → ℕ) (j : Fin 7) : ℤ :=
  -2 * ((smallSize j : ℤ) - 2 * (n j : ℤ)) +
    (if (label7 j).val % 4 = 0 then 2 else 0)

def pairHat (n : Fin 7 → ℕ) (i : Fin 8) : ℤ :=
  if hi : i.val = 0 then 20 else eCoeff n ⟨i.val - 1, by omega⟩

theorem pairHat_zero (n : Fin 7 → ℕ) : pairHat n 0 = 20 := by rfl

theorem pairHat_succ (n : Fin 7 → ℕ) (j : Fin 7) :
    pairHat n j.succ = eCoeff n j := by
  simp [pairHat, Fin.val_succ]

def pairNum (n : Fin 7 → ℕ) (x : Fin 8) : ℤ :=
  ∑ i, pairHat n i * chi i x

def pairSums (n : Fin 7 → ℕ) : Option (Fin 8 → ℤ) :=
  if ∀ x, pairNum n x % 8 = 0 ∧ 0 ≤ pairNum n x
  then some (fun x => pairNum n x / 8)
  else none

/-- Accept the list interface without defaulting any missing slot. -/
def pairSumsList (ns : List ℕ) : Option (List ℤ) :=
  if ns.length = 7 then
    (pairSums (fun j => (ns[j.val]?).getD 0)).map (fun s => List.ofFn s)
  else none

theorem pair_list (n : Fin 7 → ℕ) :
    pairSumsList (List.ofFn n) = (pairSums n).map (fun s => List.ofFn s) := by
  have read : (fun j : Fin 7 => ((List.ofFn n)[j.val]?).getD 0) = n := by
    funext j
    rw [List.getElem?_ofFn, dif_pos j.isLt] <;> rfl
  rw [pairSumsList, if_pos (show (List.ofFn n).length = 7 by rw [List.length_ofFn]), read]

theorem label_succ : ∀ j : Fin 7, evenIndex j.succ = label7 j := by decide +kernel

/-- The two slots have identical signs at all eight even frequencies. -/
theorem even_chars : ∀ i x : Fin 8,
    sign (bit (evenIndex i) (evenIndex x)) = chi i x ∧
    sign (bit (evenIndex i) (oddIndex x)) = chi i x := by decide +kernel

theorem even_transform (k : Label → ℕ) (i : Fin 8) :
    transform (sums k) i = hat (fun j => (k j : ℤ)) (evenIndex i) := by
  rw [hat, split16]
  unfold transform
  apply Finset.sum_congr rfl
  intro x _
  simp only [sums, (even_chars i x).1, (even_chars i x).2]
  ring

theorem transform_zero (k : Label → ℕ) :
    transform (sums k) 0 = ∑ j, (k j : ℤ) := by
  have ones : ∀ x : Fin 8, chi 0 x = 1 := by decide +kernel
  rw [split16 (fun j => (k j : ℤ))]
  simp only [transform, ones, one_mul, sums]

/-- Solve the numerator for the Walsh coefficient at e.
    The minus sign in halfA (-1) becomes a PLUS on the right. -/
theorem coefficient_of_count (k : Label → ℕ) (n : Fin 7 → ℕ) (j : Fin 7)
    (eq : nFour k (-1) j = 4 * (n j : ℤ)) :
    hat (fun u => (k u : ℤ)) (label7 j) = eCoeff n j := by
  change 2 * (smallSize j : ℤ) + hat (fun u => (k u : ℤ)) (label7 j) +
    halfA (-1) j = 4 * (n j : ℤ) at eq
  unfold halfA at eq
  unfold eCoeff
  split_ifs at * <;> omega

theorem pair_spectrum (k : Label → ℕ) (n : Fin 7 → ℕ)
    (mass : (∑ j, (k j : ℤ)) = 20)
    (counts : ∀ j, nFour k (-1) j = 4 * (n j : ℤ)) :
    transform (sums k) = pairHat n := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [transform_zero, mass, pairHat_zero]
  · rw [even_transform, label_succ, pairHat_succ]
    exact coefficient_of_count k n j (counts j)

theorem numerator_exact {k : Label → ℕ} {n : Fin 7 → ℕ}
    (spec : transform (sums k) = pairHat n) (x : Fin 8) :
    pairNum n x = 8 * sums k x := by
  unfold pairNum
  rw [← spec]
  refine Eq.trans ?_ (FZero.inverse (sums k) x)
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem pair_guards {k : Label → ℕ} {n : Fin 7 → ℕ}
    (spec : transform (sums k) = pairHat n) (x : Fin 8) :
    pairNum n x % 8 = 0 ∧ 0 ≤ pairNum n x := by
  rw [numerator_exact spec x]
  unfold sums
  omega

theorem pair_exact {k : Label → ℕ} {n : Fin 7 → ℕ}
    (spec : transform (sums k) = pairHat n) :
    pairSums n = some (sums k) := by
  rw [pairSums, if_pos (pair_guards spec)]
  apply congrArg (fun s : Fin 8 → ℤ => some s)
  funext x
  rw [numerator_exact spec x]
  omega

theorem list_exact {k : Label → ℕ} {n : Fin 7 → ℕ}
    (spec : transform (sums k) = pairHat n) :
    pairSumsList (List.ofFn n) = some (List.ofFn (sums k)) := by
  rw [pair_list, pair_exact spec] <;> rfl

/- Arithmetic part of e_rows only. One supplied signal and one supplied
   count row. No tag search or test on the maximum weight. -/
def restore (s d : Fin 8 → ℤ) (j : Label) : ℕ :=
  let x : Fin 8 := ⟨j.val / 2, by omega⟩
  if j.val % 2 = 0 then ((s x + d x) / 2).toNat else ((s x - d x) / 2).toNat

def joinPairs (s d : Fin 8 → ℤ) : Option (List ℕ) :=
  if ∀ x, |d x| ≤ s x ∧ (s x - d x) % 2 = 0
  then some (List.ofFn (restore s d))
  else none

def decode (n : Fin 7 → ℕ) (S : Fin 8 → ℤ) : Option (List ℕ) :=
  (pairSums n).bind fun s => (invertDiff S).bind fun d => joinPairs s d

theorem compatible (k : Label → ℕ) (x : Fin 8) :
    |difference k x| ≤ sums k x ∧ (sums k x - difference k x) % 2 = 0 := by
  unfold sums difference
  exact ⟨abs_le.mpr (by constructor <;> omega), by omega⟩

theorem halves (k : Label → ℕ) (x : Fin 8) :
    (sums k x + difference k x) / 2 = (k (evenIndex x) : ℤ) ∧
    (sums k x - difference k x) / 2 = (k (oddIndex x) : ℤ) := by
  unfold sums difference
  constructor <;> omega

theorem restore_exact (k : Label → ℕ) : restore (sums k) (difference k) = k := by
  funext j
  let x : Fin 8 := ⟨j.val / 2, by omega⟩
  change (if j.val % 2 = 0 then ((sums k x + difference k x) / 2).toNat
    else ((sums k x - difference k x) / 2).toNat) = k j
  by_cases ev : j.val % 2 = 0
  · have hj : evenIndex x = j := Fin.ext (by change 2 * (j.val / 2) = j.val; omega)
    rw [if_pos ev, (halves k x).1, hj, Int.toNat_natCast]
  · have hj : oddIndex x = j := Fin.ext (by change 2 * (j.val / 2) + 1 = j.val; omega)
    rw [if_neg ev, (halves k x).2, hj, Int.toNat_natCast]

theorem join_exact (k : Label → ℕ) :
    joinPairs (sums k) (difference k) = some (List.ofFn k) := by
  rw [joinPairs, if_pos (compatible k), restore_exact]

theorem decode_exact {k : Label → ℕ} {n : Fin 7 → ℕ} {S : Fin 8 → ℤ}
    (spec : transform (sums k) = pairHat n) (inv : invertDiff S = some (difference k)) :
    decode n S = some (List.ofFn k) := by
  rw [decode, pair_exact spec, inv]
  exact join_exact k

/-- Every projection refers to a single row k, its seven actual counts n
    and its eight signed odd inputs S. -/
structure EData (k : Label → ℕ) (n : Fin 7 → ℕ) (S : Fin 8 → ℤ) : Prop where
  mass : (∑ j, (k j : ℤ)) = 20
  counts : smallCountsList (List.ofFn k) (-1) = some (List.ofFn n)
  spectrum : transform (sums k) = pairHat n
  numerators : ∀ x, pairNum n x = 8 * sums k x
  guards : ∀ x, pairNum n x % 8 = 0 ∧ 0 ≤ pairNum n x
  pairs : pairSums n = some (sums k)
  eight : pairSumsList (List.ofFn n) = some (List.ofFn (sums k))
  pipeline : (smallCountsList (List.ofFn k) (-1)).bind pairSumsList =
    some (List.ofFn (sums k))
  inverted : invertDiff S = some (difference k)
  fits : ∀ x, |difference k x| ≤ sums k x ∧ (sums k x - difference k x) % 2 = 0
  sixteen : decode n S = some (List.ofFn k)

theorem assemble_data (k : Label → ℕ) (n : Fin 7 → ℕ) (S : Fin 8 → ℤ)
    (mass : (∑ j, (k j : ℤ)) = 20)
    (input : smallCountsList (List.ofFn k) (-1) = some (List.ofFn n))
    (counts : ∀ j, nFour k (-1) j = 4 * (n j : ℤ))
    (inv : invertDiff S = some (difference k)) : EData k n S := by
  have spec := pair_spectrum k n mass counts
  refine ⟨mass, input, spec, numerator_exact spec, pair_guards spec, pair_exact spec,
    list_exact spec, ?_, inv, compatible k, decode_exact spec inv⟩
  rw [input]
  exact list_exact spec

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

/-- The same normalized row, at e. -/
theorem physical_pairs (c : ColumnRows fam P v h o M idx bD ρ γ σ) :
    EData (readNat ch (back P M o) σ (eDir pos))
      (physicalCount ch (back P M o) σ (eDir pos))
      (signal fam idx σ (eDir pos)) := by
  have nz : (eDir pos).val ≠ 0 := by
    change pos.e ≠ 0
    intro eq
    have h8 := pos.eight
    rw [eq] at h8
    simp [outer] at h8
  have ne : (eDir pos).val ≠ pos.f := pos.ne
  have he : (eDir pos).val = pos.e := rfl
  have neg : alphaSign pos (eDir pos) = -1 := by rw [alphaSign, if_neg ne]
  have total := c.original.original.totals (eDir pos) nz
  rw [targetMass, if_neg ne, if_pos he] at total
  change (∑ j, (readNat ch (back P M o) σ (eDir pos) j : ℤ)) = 20 at total
  have eq := c.formula (eDir pos) nz
  have input := c.counts (eDir pos) nz
  rw [neg] at eq input
  refine assemble_data _ _ _ total ?_ eq (c.original.inverted (eDir pos) nz)
  rw [list_of_row]
  exact input

/-- The second basis vector is the physical direction e. In particular
    the shift here is σ(e), not the original shift ρ(e). -/
theorem indexed_pairs (c : ColumnRows fam P v h o M idx bD ρ γ σ) :
    EData (readNat ch (back P M o) σ (bD (bits 2)))
      (physicalCount ch (back P M o) σ (bD (bits 2)))
      (signal fam idx σ (bD (bits 2))) := by
  rw [c.original.original.original.second]
  exact physical_pairs c

structure EPairRows (fam : Family pos ch) (P : Placement pts) (v h o : Label)
    (M : Word 4 ≃ₗ[F] Word 4) (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
    (ρ γ σ : D U pos.Q →ₗ[F] Word 4) : Prop where
  original : ColumnRows fam P v h o M idx bD ρ γ σ
  second : bD (bits 2) = eDir pos
  physical : EData (readNat ch (back P M o) σ (eDir pos))
    (physicalCount ch (back P M o) σ (eDir pos)) (signal fam idx σ (eDir pos))
  indexed : EData (readNat ch (back P M o) σ (bD (bits 2)))
    (physicalCount ch (back P M o) σ (bD (bits 2))) (signal fam idx σ (bD (bits 2)))

theorem e_pairs_at (c : ColumnRows fam P v h o M idx bD ρ γ σ) :
    EPairRows fam P v h o M idx bD ρ γ σ :=
  ⟨c, c.original.original.original.second, physical_pairs c, indexed_pairs c⟩

def WithEPairs (fam : Family pos ch) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16) ∧
      ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M ∧ Matches pos ch P v h o M ∧
        ∃ (newToOld : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
          (ρ γ σ : D U pos.Q →ₗ[F] Word 4), EPairRows fam P v h o M newToOld bD ρ γ σ

theorem pairs_of_columns (fam : Family pos ch)
    (P : Placement pts) (rows : WithColumns fam P) : WithEPairs fam P := by
  obtain ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,γ,σ,d⟩ := rows
  exact ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,γ,σ,e_pairs_at d⟩

theorem pairs_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ WithEPairs fam P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,rows⟩ :=
    columns_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    pairs_of_columns fam P rows⟩

#check pairHat_zero
#check pairHat_succ
#check pair_list
#check label_succ
#check even_chars
#check even_transform
#check transform_zero
#check coefficient_of_count
#check pair_spectrum
#check numerator_exact
#check pair_guards
#check pair_exact
#check list_exact
#check compatible
#check halves
#check restore_exact
#check join_exact
#check decode_exact
#check assemble_data
#check physical_pairs
#check indexed_pairs
#check e_pairs_at
#check pairs_of_columns
#check pairs_of_leaf
#print axioms pairHat_zero
#print axioms pairHat_succ
#print axioms pair_list
#print axioms label_succ
#print axioms even_chars
#print axioms even_transform
#print axioms transform_zero
#print axioms coefficient_of_count
#print axioms pair_spectrum
#print axioms numerator_exact
#print axioms pair_guards
#print axioms pair_exact
#print axioms list_exact
#print axioms compatible
#print axioms halves
#print axioms restore_exact
#print axioms join_exact
#print axioms decode_exact
#print axioms assemble_data
#print axioms physical_pairs
#print axioms indexed_pairs
#print axioms e_pairs_at
#print axioms pairs_of_columns
#print axioms pairs_of_leaf

end
end Binary73.F4EPairs76
