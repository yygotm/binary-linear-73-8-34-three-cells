import Binary73.F4TypeOptions78

namespace Binary73.F4Refine79
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76 F4SharedCols77 F4TypeOptions78
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false



structure RowData where
  counts : Fin 7 → ℕ
  values : List ℕ

abbrev Pools := Fin 7 → List RowData
abbrev Rows := Fin 7 → RowData
abbrev Slot (i : Fin 7) := Fin (typeOptions (smallSize i)).length
abbrev Domains := (i : Fin 7) → Finset (Slot i)
abbrev Picks := (i : Fin 7) → Slot i

/-- t indexes the seven-entry profile. The physical direction is u = t+1. -/
def ordinaryZ : List (Fin 7) := [2,3,4,5,6]

theorem ordinary_order :
    ordinaryZ.map (fun t => t.succ.val) = [3,4,5,6,7] := by decide +kernel

theorem ordinary_ne_one : ∀ t : Fin 7, t ∈ ordinaryZ → t.succ ≠ 1 := by decide +kernel

def fullDomains : Domains := fun _ => Finset.univ

def Keeps (G : Domains) (r : Picks) : Prop := ∀ i, r i ∈ G i

theorem full_keeps (r : Picks) : Keeps fullDomains r :=
  fun i => Finset.mem_univ (r i)

def Agrees (r : Picks) (t : Fin 7) (x : RowData) : Prop :=
  ∀ i, r i ∈ matchRegion (smallSize i) t (x.counts i)

def Witness (pool : Pools) (x : Rows) (r : Picks) : Prop :=
  ∀ t ∈ ordinaryZ, x t ∈ pool t ∧ Agrees r t (x t)

/-- The bitwise and of the bits and match(...), tested for nonemptiness in every block. -/
def allowedRows (G : Domains) (t : Fin 7) (xs : List RowData) : List RowData :=
  xs.filter fun x => decide (∀ i : Fin 7,
    (G i ∩ matchRegion (smallSize i) t (x.counts i)).Nonempty)

theorem mem_allowed (G : Domains) (t : Fin 7) (xs : List RowData) (x : RowData) :
    x ∈ allowedRows G t xs ↔ x ∈ xs ∧ ∀ i : Fin 7,
      (G i ∩ matchRegion (smallSize i) t (x.counts i)).Nonempty := by
  simp only [allowedRows, List.mem_filter, decide_eq_true_eq]

/-- All seven updates use the same list ys computed before any column changes.
    A disjunction over rows implements mask_union, including repeated counts. -/
def narrow (G : Domains) (t : Fin 7) (ys : List RowData) : Domains :=
  fun i => (G i).filter fun j =>
    (ys.any fun x => decide (j ∈ matchRegion (smallSize i) t (x.counts i))) = true

theorem mem_narrow (G : Domains) (t : Fin 7) (ys : List RowData) (i : Fin 7) (j : Slot i) :
    j ∈ narrow G t ys i ↔ j ∈ G i ∧
      ∃ x ∈ ys, j ∈ matchRegion (smallSize i) t (x.counts i) := by
  simp only [narrow, Finset.mem_filter, List.any_eq_true, decide_eq_true_eq]

theorem narrow_subset (G : Domains) (t : Fin 7) (ys : List RowData) (i : Fin 7) :
    narrow G t ys i ⊆ G i := by
  intro j hj
  exact ((mem_narrow G t ys i j).mp hj).1

def step (G : Domains) (t : Fin 7) (xs : List RowData) : Option Domains :=
  let ys := allowedRows G t xs
  if ys.isEmpty = true then none
  else
    let H := narrow G t ys
    if ∀ i : Fin 7, (H i).Nonempty then some H else none

variable {G : Domains} {r : Picks} {t : Fin 7} {xs : List RowData} {w : RowData}

theorem allowed_keeps (live : Keeps G r) (hw : w ∈ xs) (agree : Agrees r t w) :
    w ∈ allowedRows G t xs := by
  apply (mem_allowed G t xs w).mpr
  exact ⟨hw, fun i => ⟨r i, Finset.mem_inter.mpr ⟨live i, agree i⟩⟩⟩

theorem narrow_keeps (live : Keeps G r) (hw : w ∈ xs) (agree : Agrees r t w) :
    Keeps (narrow G t xs) r := by
  intro i
  exact (mem_narrow G t xs i (r i)).mpr ⟨live i, w, hw, agree i⟩

/-- One row witnesses all column updates. The same row is still admissible
    when tested again in the resulting domains. -/
theorem step_keeps (live : Keeps G r) (hw : w ∈ xs) (agree : Agrees r t w) :
    ∃ H : Domains, step G t xs = some H ∧ Keeps H r ∧ w ∈ allowedRows H t xs := by
  have mem := allowed_keeps live hw agree
  have keep := narrow_keeps live mem agree
  have rows : ¬ (allowedRows G t xs).isEmpty = true :=
    fun he => List.ne_nil_of_mem mem (List.isEmpty_iff.mp he)
  have cols : ∀ i : Fin 7, (narrow G t (allowedRows G t xs) i).Nonempty :=
    fun i => ⟨r i, keep i⟩
  refine ⟨narrow G t (allowedRows G t xs), ?_, keep, allowed_keeps keep hw agree⟩
  simp only [step, if_neg rows, if_pos cols]

theorem step_none (hnone : step G t xs = none) :
    ¬ ∃ (r : Picks) (w : RowData), Keeps G r ∧ w ∈ xs ∧ Agrees r t w := by
  rintro ⟨r,w,live,hw,agree⟩
  obtain ⟨H,hs,_,_⟩ := step_keeps live hw agree
  rw [hs] at hnone
  contradiction

def runDirs (pool : Pools) : List (Fin 7) → Domains → Option Domains
  | [], G => some G
  | t :: ts, G => (step G t (pool t)).bind fun B => runDirs pool ts B

def sweep (pool : Pools) (G : Domains) : Option Domains := runDirs pool ordinaryZ G

variable {pool : Pools} {x : Rows}

theorem runDirs_keeps (ts : List (Fin 7)) (live : Keeps G r)
    (ok : ∀ t ∈ ts, x t ∈ pool t ∧ Agrees r t (x t)) :
    ∃ H : Domains, runDirs pool ts G = some H ∧ Keeps H r := by
  induction ts generalizing G with
  | nil => exact ⟨G,rfl,live⟩
  | cons t ts ih =>
    obtain ⟨hw,agree⟩ := ok t List.mem_cons_self
    obtain ⟨B,hs,keep,_⟩ := step_keeps live hw agree
    have tail : ∀ u ∈ ts, x u ∈ pool u ∧ Agrees r u (x u) :=
      fun u hu => ok u (List.mem_cons_of_mem _ hu)
    have recOK : ∃ H : Domains, runDirs pool ts B = some H ∧ Keeps H r := by
      apply ih <;> assumption
    obtain ⟨H,hh,hk⟩ := recOK
    refine ⟨H,?_,hk⟩
    rw [runDirs, hs]
    exact hh

theorem sweep_keeps (live : Keeps G r) (ok : Witness pool x r) :
    ∃ H : Domains, sweep pool G = some H ∧ Keeps H r :=
  runDirs_keeps (x := x) (pool := pool) ordinaryZ live ok

/-- One unit of fuel authorizes one full sweep. Zero returns the current
    domains, even if no fixed point has been established. -/
def refineFuel (pool : Pools) : ℕ → Domains → Option Domains
  | 0, G => some G
  | n+1, G =>
    match sweep pool G with
    | none => none
    | some H => if ∀ i : Fin 7, H i = G i then some G else refineFuel pool n H

theorem fuel_zero (pool : Pools) (G : Domains) : refineFuel pool 0 G = some G := rfl

theorem fuel_keeps (fuel : ℕ) (live : Keeps G r) (ok : Witness pool x r) :
    ∃ H : Domains, refineFuel pool fuel G = some H ∧ Keeps H r := by
  induction fuel generalizing G with
  | zero => exact ⟨G,rfl,live⟩
  | succ n ih =>
    obtain ⟨B,hs,keep⟩ := sweep_keeps live ok
    simp only [refineFuel, hs]
    by_cases same : ∀ i : Fin 7, B i = G i
    · rw [if_pos same]
      exact ⟨G,rfl,live⟩
    · rw [if_neg same]
      apply ih <;> assumption

/-- Retest every original row against the final domains, including rows
    visited before the last update in a sweep. -/
theorem refine_preserves (fuel : ℕ) (live : Keeps G r) (ok : Witness pool x r) :
    ∃ H : Domains, refineFuel pool fuel G = some H ∧ Keeps H r ∧
      ∀ t ∈ ordinaryZ, x t ∈ allowedRows H t (pool t) := by
  obtain ⟨H,he,hk⟩ := fuel_keeps fuel live ok
  refine ⟨H,he,hk,?_⟩
  intro t ht
  exact allowed_keeps hk (ok t ht).1 (ok t ht).2

theorem refine_none {fuel : ℕ} (hnone : refineFuel pool fuel G = none) :
    ¬ ∃ (r : Picks) (x : Rows), Keeps G r ∧ Witness pool x r := by
  rintro ⟨r,x,live,ok⟩
  obtain ⟨H,he,_⟩ := fuel_keeps fuel live ok
  rw [he] at hnone
  contradiction

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

/-- The raw sixteen entries and their seven counts use one witness. -/
def physicalRows (c : OptionRows fam P v h o M idx bD ρ γ σ) : Rows :=
  fun t => ⟨fun i => profileOf (ascending (physicalLists c.original.original i)) t,
    List.ofFn (readNat ch (back P M o) σ (bD (bits t.succ.val)))⟩

theorem physical_indexed (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (t : Fin 7) (ht : t ∈ ordinaryZ) :
    smallCountsList (physicalRows c t).values (-1) =
      some (List.ofFn (physicalRows c t).counts) := by
  have eq := c.indexed t
  rw [if_neg (ordinary_ne_one t ht)] at eq
  exact eq

/-- The only interface to the abstract ordinary row generator. The returned
    counts and the very same sixteen entries must occur as one pair. -/
def IncludesReads (c : OptionRows fam P v h o M idx bD ρ γ σ) (pool : Pools) : Prop :=
  ∀ t ∈ ordinaryZ, ∃ ns : Fin 7 → ℕ,
    smallCountsList (physicalRows c t).values (-1) = some (List.ofFn ns) ∧
    RowData.mk ns (physicalRows c t).values ∈ pool t

theorem includes_iff (c : OptionRows fam P v h o M idx bD ρ γ σ) (pool : Pools) :
    IncludesReads c pool ↔ ∀ t ∈ ordinaryZ, physicalRows c t ∈ pool t := by
  constructor
  · intro hp t ht
    obtain ⟨ns,hn,hm⟩ := hp t ht
    have eq : ns = (physicalRows c t).counts :=
      List.ofFn_injective (Option.some.inj (hn.symm.trans (physical_indexed c t ht)))
    rw [eq] at hm
    exact hm
  · intro hp t ht
    exact ⟨(physicalRows c t).counts,physical_indexed c t ht,hp t ht⟩

/-- No row, domain, or fuel is supplied when the candidate numbers are chosen.
    Agreement holds also at the two directions not visited by refine. -/
theorem fixed_picks (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    ∃ r : Picks,
      (∀ i, (typeOptions (smallSize i)).get (r i) = actualProfile ch (back P M o) bD σ i) ∧
      ∀ t, Agrees r t (physicalRows c t) := by
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice c.matched
  refine ⟨r,fun i => (hr i).1,?_⟩
  intro t i
  change r i ∈ matchRegion (smallSize i) t
    (profileOf (ascending (physicalLists c.original.original i)) t)
  rw [ascending_profile, physical_profile c.original i]
  exact (hr i).2 t

/-- Physical preservation, with the same seven indices before and after
    every sweep. Only the row pool inclusion is left to the generator. -/
theorem physical_refine (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    ∃ r : Picks,
      (∀ i, (typeOptions (smallSize i)).get (r i) = actualProfile ch (back P M o) bD σ i) ∧
      (∀ t, Agrees r t (physicalRows c t)) ∧
      ∀ pool : Pools, IncludesReads c pool →
        ∀ G : Domains, Keeps G r → ∀ fuel : ℕ, ∃ H : Domains,
          refineFuel pool fuel G = some H ∧ Keeps H r ∧
          ∀ t ∈ ordinaryZ, physicalRows c t ∈ allowedRows H t (pool t) := by
  obtain ⟨r,eq,agree⟩ := fixed_picks c
  refine ⟨r,eq,agree,?_⟩
  intro pool hp G live fuel
  have ok : Witness pool (physicalRows c) r :=
    fun t ht => ⟨(includes_iff c pool).mp hp t ht, agree t⟩
  exact refine_preserves fuel live ok

/-- With all column indices initially available, failure rules out the
    physical row inclusion for this c. There is no converse. -/
theorem none_from_full (c : OptionRows fam P v h o M idx bD ρ γ σ) {fuel : ℕ}
    (hnone : refineFuel pool fuel fullDomains = none) : ¬ IncludesReads c pool := by
  intro hp
  obtain ⟨r,_,_,preserve⟩ := physical_refine c
  obtain ⟨H,he,_⟩ := preserve pool hp fullDomains (full_keeps r) fuel
  rw [he] at hnone
  contradiction

#check ordinary_order
#check ordinary_ne_one
#check full_keeps
#check mem_allowed
#check mem_narrow
#check narrow_subset
#check allowed_keeps
#check narrow_keeps
#check step_keeps
#check step_none
#check runDirs_keeps
#check sweep_keeps
#check fuel_zero
#check fuel_keeps
#check refine_preserves
#check refine_none
#check physical_indexed
#check includes_iff
#check fixed_picks
#check physical_refine
#check none_from_full
#print axioms ordinary_order
#print axioms ordinary_ne_one
#print axioms full_keeps
#print axioms mem_allowed
#print axioms mem_narrow
#print axioms narrow_subset
#print axioms allowed_keeps
#print axioms narrow_keeps
#print axioms step_keeps
#print axioms step_none
#print axioms runDirs_keeps
#print axioms sweep_keeps
#print axioms fuel_zero
#print axioms fuel_keeps
#print axioms refine_preserves
#print axioms refine_none
#print axioms physical_indexed
#print axioms includes_iff
#print axioms fixed_picks
#print axioms physical_refine
#print axioms none_from_full

end
end Binary73.F4Refine79
