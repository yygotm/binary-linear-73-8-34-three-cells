import Binary73.F4ERefine82

namespace Binary73.F4Outer83
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76 F4SharedCols77 F4TypeOptions78
open F4Refine79 F4OrdinaryPool80 F4ERows81 F4ERefine82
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
theorem inputs_length : inputs.length = 143360 := by
  rw [inputs, flat_length _ _ 1024 withMasks_length, f_rows_length]

/-- PhaseBounds is already a theorem on f_rows, so its assertions do not
    require a fresh scan inside the two mask loops. -/
def runInput (fuel₁ fuel₂ : ℕ) (x : OuterInput) : List Candidate :=
  match fCounts x.k with
  | none => []
  | some nf =>
    if countBits 8 (phaseA x.k).val % 2 = 0 then
      candidates nf (poolsFor (maskAt (phaseA x.k) x.bMask x.cMask))
        x.bMask (phaseStrong x.k) fuel₁ fuel₂
    else []

/-- Keep the input and both sets of domains alongside the measured T. -/
def outerRows (fuel₁ fuel₂ : ℕ) : List (OuterInput × Candidate × ℕ) :=
  inputs.flatMap fun x =>
    (runInput fuel₁ fuel₂ x).map fun y => (x,y,countBits 8 y.tau.val)

theorem output_mem {fuel₁ fuel₂ nT : ℕ} {x : OuterInput} {y : Candidate}
    (hx : x ∈ inputs) (hy : y ∈ runInput fuel₁ fuel₂ x)
    (ht : countBits 8 y.tau.val = nT) : (x,y,nT) ∈ outerRows fuel₁ fuel₂ := by
  unfold outerRows
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_map.mpr ⟨y,hy,?_⟩⟩
  exact congrArg (fun n => (x,y,n)) ht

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

theorem f_even (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    countBits 8 (phaseA (physicalRows c 0).values).val % 2 = 0 := by
  rw [f_A c, ← countBits_spec]
  have word : (bits (rowMask fam idx σ (fDir pos)).val : Word 8) =
      truth fam idx σ (fDir pos) :=
    cube.apply_symm_apply (truth fam idx σ (fDir pos))
  rw [word]
  have parity := (same_diff c).original.shiftedEven.1
  rw [parityWeight] at parity
  change ((wt (truth fam idx σ (fDir pos)) : ℕ) : ZMod 2) = 0 at parity
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp parity)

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

/-- With these same inputs the executable call is the one in Extracted. -/
theorem actual_run (c : OptionRows fam P v h o M idx bD ρ γ σ) (fuel₁ fuel₂ : ℕ) :
    runInput fuel₁ fuel₂ (actualInput c) =
      candidates (physicalRows c 0).counts (poolsFor (ordinaryMaskAt fam idx bD σ))
        (rowMask fam idx σ (eDir pos)) (tagMask fam.tag idx .F) fuel₁ fuel₂ := by
  have nf : fCounts (actualInput c).k = some (physicalRows c 0).counts := f_counts c
  have ev : countBits 8 (phaseA (actualInput c).k).val % 2 = 0 := f_even c
  have strong : phaseStrong (actualInput c).k = tagMask fam.tag idx .F := f_strong c
  simp only [runInput, nf, if_pos ev, actual_pools c, strong] <;> rfl

/-- The actual placement and one set of column indices are fixed before
    either sweep budget. The T field is computed from the returned τ. -/
def Present (c : OptionRows fam P v h o M idx bD ρ γ σ) (nT : ℕ) : Prop :=
  ∃ r : Picks, (∀ t, Agrees r t (physicalRows c t)) ∧
    ∀ fuel₁ : ℕ, ∃ G : Domains, Keeps G r ∧
      ∀ fuel₂ : ℕ, ∃ H : Domains, Keeps H r ∧
        (actualInput c, Candidate.mk G (eN c) H (tagMask fam.tag idx .T)
          (List.ofFn (eK c)), nT) ∈ outerRows fuel₁ fuel₂

theorem preserve_output (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (member : actualInput c ∈ inputs) (ex : Extracted c) {nT : ℕ}
    (nt : countBits 8 (tagMask fam.tag idx .T).val = nT) : Present c nT := by
  obtain ⟨r,agree,run⟩ := ex
  refine ⟨r,agree,?_⟩
  intro fuel₁
  obtain ⟨G,_,kg,_,_,_,_,_,nextPass⟩ := run fuel₁
  refine ⟨G,kg,?_⟩
  intro fuel₂
  obtain ⟨H,_,kh,_,hy⟩ := nextPass fuel₂
  refine ⟨H,kh,?_⟩
  apply output_mem member
  · rw [actual_run c]
    exact hy
  · exact nt

structure OuterReady (c : OptionRows fam P v h o M idx bD ρ γ σ) (nT : ℕ) : Prop where
  listed : actualInput c ∈ inputs
  phases : PhaseBounds (physicalRows c 0).values
  nf : fCounts (physicalRows c 0).values = some (physicalRows c 0).counts
  a : phaseA (physicalRows c 0).values = rowMask fam idx σ (fDir pos)
  strong : phaseStrong (physicalRows c 0).values = tagMask fam.tag idx .F
  evenA : countBits 8 (phaseA (physicalRows c 0).values).val % 2 = 0
  run : ∀ fuel₁ fuel₂, runInput fuel₁ fuel₂ (actualInput c) =
    candidates (physicalRows c 0).counts (poolsFor (ordinaryMaskAt fam idx bD σ))
      (rowMask fam idx σ (eDir pos)) (tagMask fam.tag idx .F) fuel₁ fuel₂
  present : Present c nT

theorem ready_of_extracted (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (mt : Matches pos ch P v h o M) (entry : EEntry c) (ex : Extracted c)
    {nT : ℕ} (nt : tally fam.tag .T = nT) : OuterReady c nT := by
  have listed := actual_mem c mt
  exact ⟨listed, f_phases_bounds _ (f_generated c mt), f_counts c, f_A c, f_strong c,
    f_even c, actual_run c, preserve_output c listed ex (entry.tauCount.trans nt)⟩

theorem outer_of_leaf (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧
        ∃ (P : Placement pts) (v h o : Label) (M : Word 4 ≃ₗ[F] Word 4)
          (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
          (ρ γ σ : D U pos.Q →ₗ[F] Word 4) (c : OptionRows fam P v h o M idx bD ρ γ σ),
          h ∈ directions v ∧ o ∈ origins v h ∧ Bridge pos ch P v h o M ∧
          Matches pos ch P v h o M ∧ countBits 8 (tagMask fam.tag idx .T).val = nT ∧
          EEntry c ∧ Extracted c ∧ OuterReady c nT := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,P,v,h,o,M,idx,bD,ρ,γ,σ,c,hh,ho,br,mt,nτ,entry,ex⟩ :=
    extraction_of_leaf heavy cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,P,v,h,o,M,idx,bD,ρ,γ,σ,c,hh,ho,br,mt,nτ,
    entry,ex,ready_of_extracted c mt entry ex nt⟩

/-- Projection for a later finite test. This theorem only asserts inclusion. -/
theorem target_of_leaf (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ x ∈ inputs, ∀ fuel₁ fuel₂ : ℕ, ∃ y : Candidate,
      y ∈ runInput fuel₁ fuel₂ x ∧ countBits 8 y.tau.val = nT ∧
      (x,y,nT) ∈ outerRows fuel₁ fuel₂ := by
  obtain ⟨ch,fam,_,_,_,pts,_,P,v,h,o,M,idx,bD,ρ,γ,σ,c,_,_,_,_,nτ,_,ex,ready⟩ :=
    outer_of_leaf heavy cell pos leaf
  refine ⟨actualInput c,ready.listed,?_⟩
  obtain ⟨_,_,run⟩ := ex
  intro fuel₁ fuel₂
  obtain ⟨G,_,_,_,_,_,_,_,nextPass⟩ := run fuel₁
  obtain ⟨H,_,_,_,hy⟩ := nextPass fuel₂
  let y := Candidate.mk G (eN c) H (tagMask fam.tag idx .T) (List.ofFn (eK c))
  have hit : y ∈ runInput fuel₁ fuel₂ (actualInput c) := by
    rw [ready.run]
    exact hy
  exact ⟨y,hit,nτ,output_mem ready.listed hit nτ⟩

#check packMask_eq
#check mem_masksBC
#check masksBC_length
#check read_five
#check pools_five
#check input_mem
#check withMasks_length
#check inputs_length
#check output_mem
#check f_read
#check f_generated
#check f_indexed
#check f_counts
#check f_A
#check f_strong
#check f_even
#check actual_mem
#check actual_pools
#check actual_run
#check preserve_output
#check ready_of_extracted
#check outer_of_leaf
#check target_of_leaf
#print axioms packMask_eq
#print axioms mem_masksBC
#print axioms masksBC_length
#print axioms read_five
#print axioms pools_five
#print axioms input_mem
#print axioms withMasks_length
#print axioms inputs_length
#print axioms output_mem
#print axioms f_read
#print axioms f_generated
#print axioms f_indexed
#print axioms f_counts
#print axioms f_A
#print axioms f_strong
#print axioms f_even
#print axioms actual_mem
#print axioms actual_pools
#print axioms actual_run
#print axioms preserve_output
#print axioms ready_of_extracted
#print axioms outer_of_leaf
#print axioms target_of_leaf

end
end Binary73.F4Outer83
