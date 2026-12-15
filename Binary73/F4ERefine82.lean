import Binary73.F4ERows81

namespace Binary73.F4ERefine82
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76 F4SharedCols77 F4TypeOptions78
open F4Refine79 F4OrdinaryPool80 F4ERows81
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false



def eOptions (G : Domains) (i : Fin 7) : List ℕ :=
  (List.range (smallSize i + 1)).filter fun n =>
    decide ((G i ∩ matchRegion (smallSize i) 1 n).Nonempty)

theorem mem_eOptions (G : Domains) (i : Fin 7) (n : ℕ) :
    n ∈ eOptions G i ↔ n ≤ smallSize i ∧
      (G i ∩ matchRegion (smallSize i) 1 n).Nonempty := by
  simp only [eOptions, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact and_congr Nat.lt_succ_iff Iff.rfl

/-- product(*options), with the first list outermost. -/
def tuples : List (List ℕ) → List (List ℕ)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun n => (tuples rest).map fun ns => n :: ns

theorem cons_in_tuples (n : ℕ) (ns xs : List ℕ) (rest : List (List ℕ)) :
    n :: ns ∈ tuples (xs :: rest) ↔ n ∈ xs ∧ ns ∈ tuples rest := by
  rw [tuples]
  constructor
  · intro h
    obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,hy,eq⟩ := List.mem_map.mp ht
    cases eq
    exact ⟨ha,hy⟩
  · rintro ⟨hn,hs⟩
    exact List.mem_flatMap.mpr ⟨n,hn,List.mem_map.mpr ⟨ns,hs,rfl⟩⟩

theorem tuples_iff {n : ℕ} (opts : Fin n → List ℕ) (ns : Fin n → ℕ) :
    List.ofFn ns ∈ tuples (List.ofFn opts) ↔ ∀ i, ns i ∈ opts i := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, cons_in_tuples, ih]
    constructor
    · rintro ⟨head,tail⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact head
      · exact tail j
    · intro h
      exact ⟨h 0, fun j => h j.succ⟩

def vectors (G : Domains) : List (Fin 7 → ℕ) :=
  (tuples (List.ofFn (eOptions G))).filterMap decodeSeven

theorem mem_vectors (G : Domains) (ns : Fin 7 → ℕ) :
    ns ∈ vectors G ↔ ∀ i, ns i ∈ eOptions G i := by
  rw [vectors, List.mem_filterMap]
  constructor
  · rintro ⟨xs,hx,he⟩
    rw [(decode_spec xs ns).mp he] at hx
    exact (tuples_iff (eOptions G) ns).mp hx
  · intro h
    exact ⟨List.ofFn ns, (tuples_iff (eOptions G) ns).mpr h, decode_ofFn ns⟩

def restrictE (G : Domains) (ns : Fin 7 → ℕ) : Domains :=
  fun i => G i ∩ matchRegion (smallSize i) 1 (ns i)

/-- The domains before and after the second call are recorded separately.
    ns is always the input of pairSums and of restrictE for this record. -/
structure Candidate where
  groups : Domains
  ns : Fin 7 → ℕ
  refined : Domains
  tau : Fin 256
  ke : List ℕ

def atCounts (pool : Pools) (B strong : Fin 256) (fuel₂ : ℕ)
    (G : Domains) (ns : Fin 7 → ℕ) : List Candidate :=
  match pairSums ns with
  | none => []
  | some s =>
    match refineFuel pool fuel₂ (restrictE G ns) with
    | none => []
    | some H => (eRows B strong s).map fun w => ⟨G,ns,H,w.1,w.2⟩

def candidates (nf : Fin 7 → ℕ) (pool : Pools) (B strong : Fin 256)
    (fuel₁ fuel₂ : ℕ) : List Candidate :=
  match refineFuel pool fuel₁ (startF nf) with
  | none => []
  | some G => (vectors G).flatMap (atCounts pool B strong fuel₂ G)

/-- Failure of a guard is distinct from a zero sweep budget. -/
theorem zero_sweeps (nf : Fin 7 → ℕ) (pool : Pools) (B strong : Fin 256)
    (ns : Fin 7 → ℕ) (s : Fin 8 → ℤ) (ok : pairSums ns = some s) :
    candidates nf pool B strong 0 0 =
      (vectors (startF nf)).flatMap (atCounts pool B strong 0 (startF nf)) ∧
    atCounts pool B strong 0 (startF nf) ns =
      (eRows B strong s).map (fun w =>
        Candidate.mk (startF nf) ns (restrictE (startF nf) ns) w.1 w.2) := by
  constructor
  · rfl
  · simp only [atCounts, ok, fuel_zero]

theorem mem_candidates {nf ns : Fin 7 → ℕ} {pool : Pools} {B strong tau : Fin 256}
    {fuel₁ fuel₂ : ℕ} {G H : Domains} {s : Fin 8 → ℤ} {k : List ℕ}
    (first : refineFuel pool fuel₁ (startF nf) = some G)
    (vector : ns ∈ vectors G) (pairs : pairSums ns = some s)
    (second : refineFuel pool fuel₂ (restrictE G ns) = some H)
    (row : (tau,k) ∈ eRows B strong s) :
    Candidate.mk G ns H tau k ∈ candidates nf pool B strong fuel₁ fuel₂ := by
  simp only [candidates, first]
  apply List.mem_flatMap.mpr
  refine ⟨ns,vector,?_⟩
  simp only [atCounts, pairs, second]
  exact List.mem_map.mpr ⟨(tau,k),row,rfl⟩

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

theorem e_bound (c : OptionRows fam P v h o M idx bD ρ γ σ) (i : Fin 7) :
    eN c i ≤ smallSize i :=
  (c.original.original.original.bounds (eDir pos) i).2

theorem physical_options (c : OptionRows fam P v h o M idx bD ρ γ σ)
    {G : Domains} {r : Picks} (live : Keeps (restrictE G (eN c)) r) :
    ∀ i, eN c i ∈ eOptions G i := by
  intro i
  exact (mem_eOptions G i _).mpr ⟨e_bound c i, r i, live i⟩

theorem physical_vector (c : OptionRows fam P v h o M idx bD ρ γ σ)
    {G : Domains} {r : Picks} (live : Keeps (restrictE G (eN c)) r) :
    eN c ∈ vectors G :=
  (mem_vectors G _).mpr (physical_options c live)

/-- One r for both passes and all fuel choices. The first result G can be
    fixed before the second budget is even chosen. -/
def Extracted (c : OptionRows fam P v h o M idx bD ρ γ σ) : Prop :=
  ∃ r : Picks, (∀ t, Agrees r t (physicalRows c t)) ∧
    ∀ fuel₁ : ℕ, ∃ G : Domains,
      refineFuel (poolsFor (ordinaryMaskAt fam idx bD σ)) fuel₁
        (startF (physicalRows c 0).counts) = some G ∧
      Keeps G r ∧
      (∀ t ∈ ordinaryZ, physicalRows c t ∈
        allowedRows G t (poolsFor (ordinaryMaskAt fam idx bD σ) t)) ∧
      (∀ i, eN c i ∈ eOptions G i) ∧ eN c ∈ vectors G ∧
      pairSums (eN c) = some (sums (eK c)) ∧
      Keeps (restrictE G (eN c)) r ∧
      ∀ fuel₂ : ℕ, ∃ H : Domains,
        refineFuel (poolsFor (ordinaryMaskAt fam idx bD σ)) fuel₂
          (restrictE G (eN c)) = some H ∧
        Keeps H r ∧
        (∀ t ∈ ordinaryZ, physicalRows c t ∈
          allowedRows H t (poolsFor (ordinaryMaskAt fam idx bD σ) t)) ∧
        Candidate.mk G (eN c) H (tagMask fam.tag idx .T) (List.ofFn (eK c)) ∈
          candidates (physicalRows c 0).counts (poolsFor (ordinaryMaskAt fam idx bD σ))
            (rowMask fam idx σ (eDir pos)) (tagMask fam.tag idx .F) fuel₁ fuel₂

theorem extract_entry (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (entry : EEntry c) : Extracted c := by
  obtain ⟨r,agree,run⟩ := entry.retained
  have witness : Witness (poolsFor (ordinaryMaskAt fam idx bD σ)) (physicalRows c) r :=
    fun t ht => ⟨pair_member c t ht, agree t⟩
  refine ⟨r,agree,?_⟩
  intro fuel₁
  obtain ⟨G,first,keepG,matched,rowsG⟩ := run fuel₁
  have live : Keeps (restrictE G (eN c)) r := matched
  have vec : eN c ∈ vectors G := physical_vector c live
  refine ⟨G,first,keepG,rowsG,physical_options c live,vec,entry.pairInput,live,?_⟩
  intro fuel₂
  obtain ⟨H,second,keepH,rowsH⟩ := refine_preserves fuel₂ live witness
  exact ⟨H,second,keepH,rowsH,mem_candidates first vec entry.pairInput second entry.member⟩

/-- No EEntry, domain, count bound or pool membership as an extra hypothesis. -/
theorem extract_physical (heavy : Heavy71) (p : Parent C U) (br : Bridge pos ch P v h o M)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) : EEntry c ∧ Extracted c := by
  have entry := e_entry heavy p br c
  exact ⟨entry, extract_entry c entry⟩

theorem extraction_of_leaf (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧
        ∃ (P : Placement pts) (v h o : Label) (M : Word 4 ≃ₗ[F] Word 4)
          (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
          (ρ γ σ : D U pos.Q →ₗ[F] Word 4) (c : OptionRows fam P v h o M idx bD ρ γ σ),
          h ∈ directions v ∧ o ∈ origins v h ∧ Bridge pos ch P v h o M ∧
          Matches pos ch P v h o M ∧ countBits 8 (tagMask fam.tag idx .T).val = nT ∧
          EEntry c ∧ Extracted c := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,P,v,h,o,M,idx,bD,ρ,γ,σ,c,hh,ho,br,mt,nτ,entry⟩ :=
    e_rows_of_leaf heavy cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,P,v,h,o,M,idx,bD,ρ,γ,σ,c,hh,ho,br,mt,nτ,
    entry,extract_entry c entry⟩

#check mem_eOptions
#check cons_in_tuples
#check tuples_iff
#check mem_vectors
#check zero_sweeps
#check mem_candidates
#check e_bound
#check physical_options
#check physical_vector
#check extract_entry
#check extract_physical
#check extraction_of_leaf
#print axioms mem_eOptions
#print axioms cons_in_tuples
#print axioms tuples_iff
#print axioms mem_vectors
#print axioms zero_sweeps
#print axioms mem_candidates
#print axioms e_bound
#print axioms physical_options
#print axioms physical_vector
#print axioms extract_entry
#print axioms extract_physical
#print axioms extraction_of_leaf

end
end Binary73.F4ERefine82
