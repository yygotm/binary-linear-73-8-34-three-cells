import Binary73.F3OrdinaryPool93

namespace Binary73.F3ERows93
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F3Support93 F3Std93 F3Cover93 F3Bridge93
open F4Support64 (freq)
open F4Std65 (place place_apply place_linear)
open F4Cover67 (directions origins plane planes lifted chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Rows93 F3Phase93 F3Point93 F3Transport93
open F3Normalize93 F3Diff93 F3Columns93 F3EPairs93 F3SharedCols93 F3TypeOptions93
open F3Refine93 F3OrdinaryPool93
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false



def flag (m : Fin 256) (t : Fin 8) : F := (bits m.val : Word 8) t

def apart (strong tau : Fin 256) : Prop :=
  ∀ t : Fin 8, flag strong t = 1 → flag tau t ≠ 1

instance (strong tau : Fin 256) : Decidable (apart strong tau) := by
  unfold apart
  infer_instance

def eSignal (B strong tau : Fin 256) (t : Fin 8) : ℤ :=
  maskSigns B t * (if flag strong t = 1 then 1 else if flag tau t = 1 then 5 else -3)

def tryTau (B strong : Fin 256) (s : Fin 8 → ℤ) (tau : Fin 256) : Option (List ℕ) :=
  if apart strong tau then (invertDiff (eSignal B strong tau)).bind (joinPairs s)
  else none

open scoped Classical
noncomputable section

/-- Encode a kind using the very same permutation as the normalized phases. -/
def tagMask (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (kind : Kind) : Fin 256 :=
  cube.symm (fun t => if tag (idx t) = kind then 1 else 0)

theorem tag_bit (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (kind : Kind) (t : Fin 8) :
    flag (tagMask tag idx kind) t = if tag (idx t) = kind then 1 else 0 :=
  congrFun (cube.apply_symm_apply (fun u => if tag (idx u) = kind then 1 else 0)) t

theorem tag_on (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (kind : Kind) (t : Fin 8) :
    flag (tagMask tag idx kind) t = 1 ↔ tag (idx t) = kind := by
  rw [tag_bit]
  by_cases h : tag (idx t) = kind <;> simp [h]

theorem tags_apart (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) :
    apart (tagMask tag idx .F) (tagMask tag idx .T) := by
  intro t hf ht
  have f := (tag_on tag idx .F t).mp hf
  have g := (tag_on tag idx .T t).mp ht
  cases f.symm.trans g

theorem tag_count (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (kind : Kind) :
    countBits 8 (tagMask tag idx kind).val = tally tag kind := by
  rw [← countBits_spec]
  change hammingNorm (bits (tagMask tag idx kind).val : Word 8) = _
  rw [norm_eq_sum, tally, Finset.card_filter]
  refine Eq.trans ?_ (idx.sum_comp (fun j => if tag j = kind then (1 : ℕ) else 0))
  apply Finset.sum_congr rfl
  intro t _
  change (flag (tagMask tag idx kind) t).val = if tag (idx t) = kind then 1 else 0
  rw [tag_bit]
  by_cases h : tag (idx t) = kind <;> simp [h] <;> rfl

variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

theorem strong_coeff (c : OptionRows fam P v h o M idx bD ρ γ σ) (t : Fin 8) :
    flag (tagMask fam.tag idx .F) t = 1 ↔
      (oddCoeff (candidate (profileList P) v h o) t).natAbs = 6 :=
  (tag_on fam.tag idx .F t).trans
    (((same_diff c).original.original.points t).phase.strong.symm)

theorem strong_read (c : OptionRows fam P v h o M idx bD ρ γ σ) (t : Fin 8) :
    flag (tagMask fam.tag idx .F) t = 1 ↔
      (oddCoeff (List.ofFn (readNat ch (back P M o) σ (fDir pos))) t).natAbs = 6 := by
  rw [← (same_diff c).original.candidateEq]
  exact strong_coeff c t

theorem e_signal (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (σ : D U pos.Q →ₗ[F] Word 4) :
    eSignal (rowMask fam idx σ (eDir pos)) (tagMask fam.tag idx .F) (tagMask fam.tag idx .T) =
      signal fam idx σ (eDir pos) := by
  funext t
  have ne : (eDir pos).val ≠ pos.f := pos.ne
  have he : (eDir pos).val = pos.e := rfl
  have coeff : (if flag (tagMask fam.tag idx .F) t = 1 then (1 : ℤ)
      else if flag (tagMask fam.tag idx .T) t = 1 then 5 else -3) =
      eFactor (fam.tag (idx t)) := by
    simp only [tag_on]
    cases fam.tag (idx t) <;> decide
  rw [eSignal, coeff, maskSigns, decode_row_bit, signal, factor, if_neg ne, if_pos he, mul_comm]

def eK (_c : OptionRows fam P v h o M idx bD ρ γ σ) : Label → ℕ :=
  readNat ch (back P M o) σ (eDir pos)

def eN (_c : OptionRows fam P v h o M idx bD ρ γ σ) : Fin 7 → ℕ :=
  physicalCount ch (back P M o) σ (eDir pos)

theorem same_e (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    EData (eK c) (eN c) (eSignal (rowMask fam idx σ (eDir pos))
      (tagMask fam.tag idx .F) (tagMask fam.tag idx .T)) := by
  rw [e_signal]
  exact c.original.original.physical

/-- All the pair sums, differences and restored entries refer to one row. -/
theorem e_trial (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    tryTau (rowMask fam idx σ (eDir pos)) (tagMask fam.tag idx .F)
      (sums (eK c)) (tagMask fam.tag idx .T) = some (List.ofFn (eK c)) := by
  have data := same_e c
  have exact16 := data.sixteen
  rw [F3EPairs93.decode, data.pairs] at exact16
  rw [tryTau, if_pos (tags_apart fam.tag idx)]
  exact exact16

theorem counts_e (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    (physicalRows c 1).counts = eN c := by
  funext i
  change profileOf (ascending (physicalLists c.original.original i)) 1 = _
  rw [ascending_profile, physical_profile c.original i]
  change physicalCount ch (back P M o) σ (bD (bits 2)) i = _
  rw [c.original.original.second] <;> rfl

theorem values_e (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    (physicalRows c 1).values = List.ofFn (eK c) := by
  change List.ofFn (readNat ch (back P M o) σ (bD (bits 2))) = _
  rw [c.original.original.second] <;> rfl

theorem e_bound (c : OptionRows fam P v h o M idx bD ρ γ σ) (i : Fin 7) :
    eN c i ≤ smallSize i :=
  (c.original.original.original.bounds (eDir pos) i).2


#check tag_on
#check strong_read
#check e_signal
#check same_e
#check e_trial
#check counts_e
#check e_bound
#print axioms tag_on
#print axioms strong_read
#print axioms e_signal
#print axioms same_e
#print axioms e_trial
#print axioms counts_e
#print axioms e_bound

end
end Binary73.F3ERows93
