import Binary73.F4OrdinaryPool80
import Binary73.Profile52

namespace Binary73.F4ERows81
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76 F4SharedCols77 F4TypeOptions78
open F4Refine79 F4OrdinaryPool80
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

def preRows (B strong : Fin 256) (s : Fin 8 → ℤ) : List (Fin 256 × List ℕ) :=
  (List.finRange 256).filterMap fun tau =>
    (tryTau B strong s tau).map fun k => (tau,k)

def labelWeight (j : Label) (n : ℕ) : ℤ :=
  34 + 2 * (if 4 ≤ j.val then 1 else 0) + 4 * (n : ℤ)

def within58 (k : List ℕ) : Prop :=
  k.length = 16 ∧ ∀ j : Label, labelWeight j ((k[j.val]?).getD 0) ≤ 58

instance (k : List ℕ) : Decidable (within58 k) := by
  unfold within58
  infer_instance

def eRows (B strong : Fin 256) (s : Fin 8 → ℤ) : List (Fin 256 × List ℕ) :=
  (preRows B strong s).filter fun w => decide (within58 w.2)

theorem mem_preRows {B strong tau : Fin 256} {s : Fin 8 → ℤ} {k : List ℕ}
    (ok : tryTau B strong s tau = some k) : (tau,k) ∈ preRows B strong s := by
  unfold preRows
  exact List.mem_filterMap.mpr ⟨tau,List.mem_finRange _,
    Option.map_eq_some_iff.mpr ⟨k,ok,rfl⟩⟩

theorem within_ofFn (k : Label → ℕ) (cap : ∀ j, labelWeight j (k j) ≤ 58) :
    within58 (List.ofFn k) := by
  refine ⟨by rw [List.length_ofFn],?_⟩
  intro j
  rw [List.getElem?_ofFn, dif_pos j.isLt]
  exact cap j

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
  rw [F4EPairs76.decode, data.pairs] at exact16
  rw [tryTau, if_pos (tags_apart fam.tag idx)]
  exact exact16

theorem before_cap (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    (tagMask fam.tag idx .T, List.ofFn (eK c)) ∈
      preRows (rowMask fam idx σ (eDir pos)) (tagMask fam.tag idx .F) (sums (eK c)) :=
  mem_preRows (e_trial c)


/-- The codeword indexed by the normalized e row, before taking its weight. -/
def eWord (_c : OptionRows fam P v h o M idx bD ρ γ σ) (j : Label) : C :=
  pos.e.val + (param ch.a (labelsBack (rowMap (back P M o) (σ (eDir pos))) j)).val

theorem alpha_e : ∀ j : Label, alpha 1 0 j = if 4 ≤ j.val then 1 else 0 := by
  decide +kernel

/-- full_weight uses the K-preserving linear part and σ(e) ∈ K.
    The four labels below 4 need not be fixed individually. -/
theorem e_weight (p : Parent C U) (br : Bridge pos ch P v h o M)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) (j : Label) :
    labelWeight j (eK c j) = (wt (eWord c j).val : ℤ) := by
  have nz : (eDir pos).val ≠ 0 := by
    change pos.e ≠ 0
    intro eq
    have h8 := pos.eight
    rw [eq] at h8
    simp [outer] at h8
  have ne : (eDir pos).val ≠ pos.f := pos.ne
  have q : qbit (eDir pos).val.val.val = 1 :=
    (by decide : ∀ x : F, x ≠ 0 → x = 1) _ (fun eq =>
      ((pos.zeroSet (eDir pos).val (eDir pos).property).mp
        ((qzero p (eDir pos).val.val).mp eq)).elim nz ne)
  have w := full_weight p br (same_diff c).original (eDir pos) nz j
  rw [q, Coincident52.fullRow, alpha_e j] at w
  exact w

theorem e_cap (heavy : Heavy71) (p : Parent C U) (br : Bridge pos ch P v h o M)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    within58 (List.ofFn (eK c)) := by
  apply within_ofFn
  intro j
  rw [e_weight p br c j]
  exact_mod_cast Coincident52.weight_cap heavy p (full_parent p pos.e pos.eight) (eWord c j)

theorem after_cap (heavy : Heavy71) (p : Parent C U) (br : Bridge pos ch P v h o M)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    (tagMask fam.tag idx .T, List.ofFn (eK c)) ∈
      eRows (rowMask fam idx σ (eDir pos)) (tagMask fam.tag idx .F) (sums (eK c)) := by
  unfold eRows
  exact List.mem_filter.mpr ⟨before_cap c, decide_eq_true (e_cap heavy p br c)⟩

/-- Direction number 2 corresponds to profile index 1. -/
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

/-- The same seven column indices survive every ordinary sweep and match
    the counts that supplied the e pair sums. -/
def Retained (c : OptionRows fam P v h o M idx bD ρ γ σ) : Prop :=
  ∃ r : Picks, (∀ t, Agrees r t (physicalRows c t)) ∧
    ∀ fuel : ℕ, ∃ H : Domains,
      refineFuel (poolsFor (ordinaryMaskAt fam idx bD σ)) fuel
        (startF (physicalRows c 0).counts) = some H ∧ Keeps H r ∧
      (∀ i, r i ∈ H i ∩ matchRegion (smallSize i) 1 (eN c i)) ∧
      ∀ t ∈ ordinaryZ, physicalRows c t ∈
        allowedRows H t (poolsFor (ordinaryMaskAt fam idx bD σ) t)

theorem retain_e (c : OptionRows fam P v h o M idx bD ρ γ σ) : Retained c := by
  obtain ⟨r,agree,run⟩ := from_f c
  refine ⟨r,agree,?_⟩
  intro fuel
  obtain ⟨H,he,keep,rows⟩ := run fuel
  refine ⟨H,he,keep,?_,rows⟩
  intro i
  have m := agree 1 i
  rw [counts_e c] at m
  exact Finset.mem_inter.mpr ⟨keep i,m⟩

structure EEntry (c : OptionRows fam P v h o M idx bD ρ γ σ) : Prop where
  strong : ∀ t, flag (tagMask fam.tag idx .F) t = 1 ↔
    (oddCoeff (List.ofFn (readNat ch (back P M o) σ (fDir pos))) t).natAbs = 6
  disjoint : apart (tagMask fam.tag idx .F) (tagMask fam.tag idx .T)
  tauCount : countBits 8 (tagMask fam.tag idx .T).val = tally fam.tag .T
  realCounts : (physicalRows c 1).counts = eN c
  realValues : (physicalRows c 1).values = List.ofFn (eK c)
  pairInput : pairSums (eN c) = some (sums (eK c))
  member : (tagMask fam.tag idx .T, List.ofFn (eK c)) ∈
    eRows (rowMask fam idx σ (eDir pos)) (tagMask fam.tag idx .F) (sums (eK c))
  retained : Retained c

theorem e_entry (heavy : Heavy71) (p : Parent C U) (br : Bridge pos ch P v h o M)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) : EEntry c :=
  ⟨strong_read c, tags_apart fam.tag idx, tag_count fam.tag idx .T, counts_e c,
    values_e c, (same_e c).pairs, after_cap heavy p br c, retain_e c⟩

theorem e_rows_of_leaf (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧
        ∃ (P : Placement pts) (v h o : Label) (M : Word 4 ≃ₗ[F] Word 4)
          (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
          (ρ γ σ : D U pos.Q →ₗ[F] Word 4) (c : OptionRows fam P v h o M idx bD ρ γ σ),
          h ∈ directions v ∧ o ∈ origins v h ∧ Bridge pos ch P v h o M ∧
          Matches pos ch P v h o M ∧ countBits 8 (tagMask fam.tag idx .T).val = nT ∧
          EEntry c := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,_,_,P,_,_,_,rows⟩ := options_of_leaf heavy cell pos leaf
  obtain ⟨v,_,_,_,_,_,_,_,_,_,h,hh,o,ho,_,_,_,_,M,br,mt,idx,bD,ρ,γ,σ,c⟩ := rows
  exact ⟨ch,fam,four,ne,nt,pts,row,P,v,h,o,M,idx,bD,ρ,γ,σ,c,hh,ho,br,mt,
    (tag_count fam.tag idx .T).trans nt, e_entry heavy (cell_iff.mp cell).1 br c⟩

#check mem_preRows
#check within_ofFn
#check tag_bit
#check tag_on
#check tags_apart
#check tag_count
#check strong_coeff
#check strong_read
#check e_signal
#check same_e
#check e_trial
#check before_cap
#check alpha_e
#check e_weight
#check e_cap
#check after_cap
#check counts_e
#check values_e
#check retain_e
#check e_entry
#check e_rows_of_leaf
#print axioms mem_preRows
#print axioms within_ofFn
#print axioms tag_bit
#print axioms tag_on
#print axioms tags_apart
#print axioms tag_count
#print axioms strong_coeff
#print axioms strong_read
#print axioms e_signal
#print axioms same_e
#print axioms e_trial
#print axioms before_cap
#print axioms alpha_e
#print axioms e_weight
#print axioms e_cap
#print axioms after_cap
#print axioms counts_e
#print axioms values_e
#print axioms retain_e
#print axioms e_entry
#print axioms e_rows_of_leaf

end
end Binary73.F4ERows81
