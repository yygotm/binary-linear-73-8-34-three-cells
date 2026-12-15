import Binary73.F3ERows93

namespace Binary73.F3Outer93
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F3Support93 F3Std93 F3Cover93 F3Bridge93
open F4Support64 (freq)
open F4Std65 (place place_apply place_linear)
open F4Cover67 (directions origins plane planes lifted chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Rows93 F3Phase93 F3Point93 F3Transport93
open F3Normalize93 F3Diff93 F3Columns93 F3EPairs93 F3SharedCols93 F3TypeOptions93
open F3Refine93 F3OrdinaryPool93 F3ERows93
open Coincident52 (validMask)
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false



def packMask (w : Word 8) : Fin 256 :=
  ⟨pack8 w % 256, Nat.mod_lt _ (by decide)⟩

theorem packMask_eq (w : Word 8) : packMask w = cube.symm w := by
  have pack : ∀ a : Fin 256, pack8 (bits a.val) = a.val := by decide +kernel
  obtain ⟨a,rfl⟩ := cube.surjective w
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  change pack8 (bits a.val) % 256 = a.val
  rw [pack a, Nat.mod_eq_of_lt a.isLt]

def phaseA (k : List ℕ) : Fin 256 :=
  packMask (fun t => if pointSign k t < 0 then 1 else 0)

def phaseStrong (k : List ℕ) : Fin 256 :=
  packMask (fun t => if (oddCoeff k t).natAbs = 6 then 1 else 0)

def fCounts (k : List ℕ) : Option (Fin 7 → ℕ) :=
  (smallCountsList k 1).bind decodeSeven

def masksBC : List (Fin 256) :=
  (List.finRange 256).filter fun m => decide (validMask m)

theorem mem_masksBC (m : Fin 256) : m ∈ masksBC ↔ validMask m := by
  simp only [masksBC, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

theorem masksBC_length : masksBC.length = 32 := by decide +kernel

/-- The first list index is direction 3 (profile index 2).
    poolsFor ignores indices 0 and 1. -/
def maskAt (a b d : Fin 256) (t : Fin 7) : Fin 256 :=
  ((fiveMasks a b d)[t.val - 2]?).getD 0

theorem read_five (f : Fin 7 → Fin 256) (a b d : Fin 256)
    (eq : ordinaryZ.map f = fiveMasks a b d) (t : Fin 7) (ht : t ∈ ordinaryZ) :
    maskAt a b d t = f t := by
  rw [maskAt, ← eq]
  simp only [ordinaryZ, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem pools_five (f : Fin 7 → Fin 256) (a b d : Fin 256)
    (eq : ordinaryZ.map f = fiveMasks a b d) :
    poolsFor (maskAt a b d) = poolsFor f := by
  funext t
  by_cases ht : t ∈ ordinaryZ
  · rw [pool_at _ t ht, pool_at _ t ht, read_five f a b d eq t ht]
  · simp only [poolsFor, if_neg ht]

structure OuterInput where
  k : List ℕ
  bMask : Fin 256
  cMask : Fin 256

def withMasks (k : List ℕ) : List OuterInput :=
  masksBC.flatMap fun b => masksBC.map fun d => ⟨k,b,d⟩

def inputs : List OuterInput := f_rows.flatMap withMasks

theorem input_mem {k : List ℕ} {b d : Fin 256} (hk : k ∈ f_rows)
    (hb : validMask b) (hd : validMask d) : OuterInput.mk k b d ∈ inputs := by
  unfold inputs
  apply List.mem_flatMap.mpr
  refine ⟨k,hk,?_⟩
  unfold withMasks
  exact List.mem_flatMap.mpr ⟨b,(mem_masksBC b).mpr hb,
    List.mem_map.mpr ⟨d,(mem_masksBC d).mpr hd,rfl⟩⟩

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (m : ℕ)
    (h : ∀ x, (f x).length = m) : (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x, ih, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

theorem withMasks_length (k : List ℕ) : (withMasks k).length = 1024 := by
  have eq : ∀ b : Fin 256, (masksBC.map (fun d => OuterInput.mk k b d)).length = 32 := by
    intro b
    rw [List.length_map, masksBC_length]
  rw [withMasks, flat_length _ _ 32 eq, masksBC_length]

/-- Count input occurrences, including repeats, before any guard. -/
theorem inputs_length : inputs.length = 28672 := by
  rw [inputs, flat_length _ _ 1024 withMasks_length, f_rows_length]

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

/-- t = 0 in the seven-direction profile is bD(bits 1) = f. -/
theorem f_read (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    (physicalRows c 0).values = List.ofFn (readNat ch (back P M o) σ (fDir pos)) := by
  change List.ofFn (readNat ch (back P M o) σ (bD (bits 1))) = _
  rw [(same_diff c).original.original.first]

theorem f_generated (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (mt : Matches pos ch P v h o M) : (physicalRows c 0).values ∈ f_rows := by
  rw [f_read c, ← (same_diff c).original.candidateEq]
  exact mt.generated

/-- The later reduction uses these equations with sign +1 precisely here. -/
theorem f_indexed (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    smallCountsList (physicalRows c 0).values 1 =
      some (List.ofFn (physicalRows c 0).counts) := by
  have eq := c.indexed 0
  rw [if_pos (show (0 : Fin 7).succ = 1 from rfl)] at eq
  exact eq

theorem f_counts (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    fCounts (physicalRows c 0).values = some (physicalRows c 0).counts := by
  rw [fCounts, f_indexed c]
  exact decode_ofFn _

theorem f_A (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    phaseA (physicalRows c 0).values = rowMask fam idx σ (fDir pos) := by
  rw [f_read c, ← (same_diff c).original.candidateEq]
  have bitsEq : (fun t => if pointSign (candidate (profileList P) v h o) t < 0
      then (1 : F) else 0) = truth fam idx σ (fDir pos) := by
    funext t
    rw [(same_diff c).original.pointSigns t]
    exact (by decide : ∀ x : F, (if sign x < 0 then (1 : F) else 0) = x)
      (newPoint fam idx σ t (fDir pos))
  rw [phaseA, bitsEq, packMask_eq] <;> rfl

theorem f_strong (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    phaseStrong (physicalRows c 0).values = tagMask fam.tag idx .F := by
  rw [f_read c, phaseStrong, packMask_eq, tagMask]
  apply congrArg cube.symm
  funext t
  have eq := (strong_read c t).symm.trans (tag_on fam.tag idx .F t)
  by_cases hf : fam.tag (idx t) = .F
  · rw [if_pos (eq.mpr hf), if_pos hf]
  · rw [if_neg (mt eq.mp hf), if_neg hf]

def actualInput (c : OptionRows fam P v h o M idx bD ρ γ σ) : OuterInput :=
  ⟨(physicalRows c 0).values, rowMask fam idx σ (eDir pos),
    rowMask fam idx σ (bD (bits 4))⟩

theorem actual_mem (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (mt : Matches pos ch P v h o M) : actualInput c ∈ inputs :=
  input_mem (f_generated c mt) (same_diff c).original.validB (same_diff c).original.validC

theorem actual_pools (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    poolsFor (maskAt (phaseA (actualInput c).k) (actualInput c).bMask (actualInput c).cMask) =
      poolsFor (ordinaryMaskAt fam idx bD σ) := by
  apply pools_five
  change ordinaryZ.map (ordinaryMaskAt fam idx bD σ) =
    fiveMasks (phaseA (physicalRows c 0).values) (rowMask fam idx σ (eDir pos))
      (rowMask fam idx σ (bD (bits 4)))
  rw [f_A c]
  exact ordinary_masks c


#check inputs_length
#check f_generated
#check f_counts
#check f_A
#check f_strong
#check actual_mem
#check actual_pools
#print axioms inputs_length
#print axioms f_generated
#print axioms f_counts
#print axioms f_A
#print axioms f_strong
#print axioms actual_mem
#print axioms actual_pools

end
end Binary73.F3Outer93
