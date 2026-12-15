import Binary73.F4Outer83

namespace Binary73.F4Blocks84
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Rows69
open F4Columns75 F4EPairs76 F4TypeOptions78 F4Refine79 F4OrdinaryPool80
open F4ERows81 F4ERefine82 F4Outer83

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

/- Addresses are positions, not distinct values. No reduction of the 143360
   entries of inputs is necessary to split the problem. -/
structure Address where
  row : Fin 140
  b : Fin 32
  d : Fin 32

def atIndex {α : Type} {n : ℕ} (xs : List α) (len : xs.length = n) (i : Fin n) : α :=
  xs.get ⟨i.val, by rw [len]; exact i.isLt⟩

theorem atIndex_mem {α : Type} {n : ℕ} (xs : List α) (len : xs.length = n) (i : Fin n) :
    atIndex xs len i ∈ xs :=
  List.mem_iff_get.mpr ⟨⟨i.val, by rw [len]; exact i.isLt⟩,rfl⟩

theorem exists_index {α : Type} {n : ℕ} {xs : List α} {x : α}
    (len : xs.length = n) (mem : x ∈ xs) : ∃ i : Fin n, atIndex xs len i = x := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
  exact ⟨⟨j.val, by rw [← len]; exact j.isLt⟩,hj⟩

def inputAt (a : Address) : OuterInput :=
  ⟨atIndex f_rows f_rows_length a.row,
   atIndex masksBC masksBC_length a.b, atIndex masksBC masksBC_length a.d⟩

theorem inputAt_mem (a : Address) : inputAt a ∈ inputs :=
  input_mem (atIndex_mem f_rows f_rows_length a.row)
    ((mem_masksBC _).mp (atIndex_mem masksBC masksBC_length a.b))
    ((mem_masksBC _).mp (atIndex_mem masksBC masksBC_length a.d))

theorem address_cover {x : OuterInput} (hx : x ∈ inputs) :
    ∃ a : Address, inputAt a = x := by
  unfold inputs at hx
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hx
  unfold withMasks at hm
  obtain ⟨b,hb,hd⟩ := List.mem_flatMap.mp hm
  have mapped : ∃ d : Fin 256, d ∈ masksBC ∧ OuterInput.mk k b d = x :=
    List.mem_map.mp hd
  obtain ⟨d,hdm,hx'⟩ := mapped
  obtain ⟨i,hi⟩ := exists_index f_rows_length hk
  obtain ⟨j,hj⟩ := exists_index masksBC_length hb
  obtain ⟨l,hl⟩ := exists_index masksBC_length hdm
  refine ⟨⟨i,j,l⟩,?_⟩
  change OuterInput.mk (atIndex f_rows f_rows_length i)
    (atIndex masksBC masksBC_length j) (atIndex masksBC masksBC_length l) = _
  rw [hi,hj,hl]
  exact hx'

/-- Rectangles in a fixed row. The two lists can also be singletons. -/
def tile (i : Fin 140) (bs ds : List (Fin 32)) : List Address :=
  bs.flatMap fun j => ds.map fun l => ⟨i,j,l⟩

theorem in_tile (a : Address) {bs ds : List (Fin 32)}
    (hb : a.b ∈ bs) (hd : a.d ∈ ds) : a ∈ tile a.row bs ds := by
  unfold tile
  exact List.mem_flatMap.mpr ⟨a.b,hb,List.mem_map.mpr ⟨a.d,hd,rfl⟩⟩

theorem split_by_row {x : OuterInput} (hx : x ∈ inputs) :
    ∃ i : Fin 140, ∃ a ∈ tile i (List.finRange 32) (List.finRange 32), inputAt a = x := by
  obtain ⟨a,ha⟩ := address_cover hx
  exact ⟨a.row,a,in_tile a (List.mem_finRange _) (List.mem_finRange _),ha⟩

/- One-sided shortcut. Trace a surviving slot backwards through a full
   sweep. For EACH visited direction some row of the ORIGINAL pool has
   the right count at this slot. Dropping its other six tests is safe. -/
theorem step_origin {G H : Domains} {t : Fin 7} {xs : List RowData}
    (eq : step G t xs = some H) (i : Fin 7) (r : Slot i) (hr : r ∈ H i) :
    r ∈ G i ∧ ∃ x ∈ xs, r ∈ matchRegion (smallSize i) t (x.counts i) := by
  have out : narrow G t (allowedRows G t xs) = H := by
    simp only [step] at eq
    split at eq
    · contradiction
    · split at eq
      · exact Option.some.inj eq
      · contradiction
  rw [← out] at hr
  obtain ⟨hg,x,hx,hm⟩ := (mem_narrow G t (allowedRows G t xs) i r).mp hr
  exact ⟨hg,x,((mem_allowed G t xs x).mp hx).1,hm⟩

theorem dirs_origin (pool : Pools) (ts : List (Fin 7)) {G H : Domains}
    (eq : runDirs pool ts G = some H) (i : Fin 7) (r : Slot i) (hr : r ∈ H i) :
    r ∈ G i ∧ ∀ t ∈ ts, ∃ x ∈ pool t, r ∈ matchRegion (smallSize i) t (x.counts i) := by
  induction ts generalizing G with
  | nil =>
    change some G = some H at eq
    have same : G = H := Option.some.inj eq
    constructor
    · rw [same]
      exact hr
    · intro t ht
      simp only [List.not_mem_nil] at ht
  | cons t ts ih =>
    rw [runDirs] at eq
    obtain ⟨B,hb,ht⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨hb',tail⟩ := ih (G := B) ht
    obtain ⟨hg,head⟩ := step_origin hb i r hb'
    refine ⟨hg,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with e | h
    · subst u
      exact head
    · exact tail u h

theorem one_sweep (pool : Pools) (G : Domains) :
    refineFuel pool 1 G = runDirs pool ordinaryZ G := by
  change refineFuel pool (0+1) G = sweep pool G
  rw [refineFuel]
  cases sweep pool G with
  | none => rfl
  | some H =>
    change (if ∀ i : Fin 7, H i = G i then some G else refineFuel pool 0 H) = some H
    by_cases h : ∀ i : Fin 7, H i = G i
    · rw [if_pos h, funext h]
    · rw [if_neg h] <;> rfl

/-- Project to e only AFTER testing f and all ordinary directions on
    the same seven-entry profile q. Repeated values are harmless. -/
def projected (nf : Fin 7 → ℕ) (pool : Pools) (i : Fin 7) : List ℕ :=
  ((typeOptions (smallSize i)).filter fun q =>
    decide (q 0 = nf i) && ordinaryZ.all fun t =>
      (pool t).any fun w => decide (q t = w.counts i)).map fun q => q 1

theorem projected_mem {nf : Fin 7 → ℕ} {pool : Pools} {G : Domains}
    (hs : refineFuel pool 1 (startF nf) = some G)
    {ns : Fin 7 → ℕ} (hv : ns ∈ vectors G) (i : Fin 7) :
    ns i ∈ projected nf pool i := by
  have opt := (mem_vectors G ns).mp hv i
  obtain ⟨_,r,hr⟩ := (mem_eOptions G i (ns i)).mp opt
  obtain ⟨hg,he⟩ := Finset.mem_inter.mp hr
  rw [one_sweep] at hs
  obtain ⟨hf,ho⟩ := dirs_origin pool ordinaryZ hs i r hg
  let q := (typeOptions (smallSize i)).get r
  have qm : q ∈ typeOptions (smallSize i) := List.mem_iff_get.mpr ⟨r,rfl⟩
  have qf : q 0 = nf i := (mem_matchRegion (smallSize i) 0 (nf i) r).mp hf
  have qe : q 1 = ns i := (mem_matchRegion (smallSize i) 1 (ns i) r).mp he
  unfold projected
  refine List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨qm,?_⟩,qe⟩
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true qf,List.all_eq_true.mpr ?_⟩
  intro t ht
  obtain ⟨w,hw,hm⟩ := ho t ht
  have qt : q t = w.counts i := (mem_matchRegion (smallSize i) t (w.counts i) r).mp hm
  exact List.any_eq_true.mpr ⟨w,hw,decide_eq_true qt⟩

def passPair (B strong : Fin 256) (ns : Fin 7 → ℕ) : Bool :=
  match pairSums ns with
  | none => true
  | some s => (eRows B strong s).all fun w =>
      decide (countBits 8 w.1.val ≠ 3 ∧ countBits 8 w.1.val ≠ 4)

def passLists (B strong : Fin 256) (opts : List (List ℕ)) : Bool :=
  ((tuples opts).filterMap decodeSeven).all (passPair B strong)

def outside34 (y : Candidate) : Prop :=
  countBits 8 y.tau.val ≠ 3 ∧ countBits 8 y.tau.val ≠ 4

theorem pair_sound {B strong : Fin 256} {ns : Fin 7 → ℕ}
    (hp : passPair B strong ns = true) {pool : Pools} {G : Domains}
    {y : Candidate} (hy : y ∈ atCounts pool B strong 0 G ns) : outside34 y := by
  cases hs : pairSums ns with
  | none => simp only [atCounts, hs, List.not_mem_nil] at hy
  | some s =>
    simp only [atCounts, hs, fuel_zero] at hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    simp only [passPair, hs] at hp
    have good := of_decide_eq_true (List.all_eq_true.mp hp w hw)
    exact good

theorem lists_sound {nf : Fin 7 → ℕ} {pool : Pools} {B strong : Fin 256}
    (hp : passLists B strong (List.ofFn (projected nf pool)) = true)
    {y : Candidate} (hy : y ∈ candidates nf pool B strong 1 0) : outside34 y := by
  cases hs : refineFuel pool 1 (startF nf) with
  | none => simp only [candidates, hs, List.not_mem_nil] at hy
  | some G =>
    simp only [candidates, hs] at hy
    obtain ⟨ns,hv,ha⟩ := List.mem_flatMap.mp hy
    have ht : List.ofFn ns ∈ tuples (List.ofFn (projected nf pool)) :=
      (tuples_iff _ ns).mpr (projected_mem hs hv)
    have hm : ns ∈ (tuples (List.ofFn (projected nf pool))).filterMap decodeSeven :=
      List.mem_filterMap.mpr ⟨List.ofFn ns,ht,decode_ofFn ns⟩
    unfold passLists at hp
    exact pair_sound (List.all_eq_true.mp hp ns hm) ha

/-- Omitting the phase parity guard only enlarges the test. The none
    branch here means failed f counts, never an exhausted sweep budget. -/
def optionsAt (x : OuterInput) : Option (List (List ℕ)) :=
  (fCounts x.k).map fun nf =>
    List.ofFn (projected nf (poolsFor (maskAt (phaseA x.k) x.bMask x.cMask)))

def testInput (x : OuterInput) : Bool :=
  match optionsAt x with
  | none => true
  | some opts => passLists x.bMask (phaseStrong x.k) opts

def Clear (a : Address) : Prop := ∀ y ∈ runInput 1 0 (inputAt a), outside34 y

theorem test_sound {x : OuterInput} (ok : testInput x = true)
    {y : Candidate} (hy : y ∈ runInput 1 0 x) : outside34 y := by
  cases hf : fCounts x.k with
  | none => simp only [runInput, hf, List.not_mem_nil] at hy
  | some nf =>
    by_cases ev : countBits 8 (phaseA x.k).val % 2 = 0
    · simp only [runInput, hf, if_pos ev] at hy
      simp only [testInput, optionsAt, hf, Option.map_some] at ok
      exact lists_sound ok hy
    · simp only [runInput, hf, if_neg ev, List.not_mem_nil] at hy

def blockOK (part : List Address) : Bool :=
  part.all fun a => testInput (inputAt a)

def BlockClear (part : List Address) : Prop := ∀ a ∈ part, Clear a

theorem block_sound {part : List Address} (ok : blockOK part = true) :
    ∀ a ∈ part, ∀ y ∈ runInput 1 0 (inputAt a),
      countBits 8 y.tau.val ≠ 3 ∧ countBits 8 y.tau.val ≠ 4 := by
  unfold blockOK at ok
  intro a ha y hy
  exact test_sound (List.all_eq_true.mp ok a ha) hy

/-- A fallback for a part on which the relaxed test is inconclusive.
    The check in `F4Initial84.part_ok` uses `blockOK`, not this definition. -/
def directOK (part : List Address) : Bool :=
  part.all fun a => (runInput 1 0 (inputAt a)).all fun y =>
    decide (countBits 8 y.tau.val ≠ 3 ∧ countBits 8 y.tau.val ≠ 4)

theorem direct_sound {part : List Address} (ok : directOK part = true) :
    BlockClear part := by
  unfold directOK at ok
  intro a ha y hy
  have good := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok a ha) y hy)
  exact good

/-- This condition may be discharged by differently sized certified parts.
    No assertion that these parts have already been proved clear. -/
def Covered : Prop := ∀ a : Address, ∃ part : List Address, a ∈ part ∧ BlockClear part

theorem cover_by_rows
    (done : ∀ i : Fin 140, BlockClear (tile i (List.finRange 32) (List.finRange 32))) :
    Covered := by
  intro a
  exact ⟨_,in_tile a (List.mem_finRange _) (List.mem_finRange _),done a.row⟩

variable {C : BinaryCode 73} {U : Submodule F C}

/-- Conditional assembly. Coverage of the tested addresses is an explicit
    premise. In particular, checking a single rectangle cannot close a leaf. -/
theorem excludes_of_cover (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) (done : Covered) :
    ¬ AtLeaf pos 4 1 3 ∧ ¬ AtLeaf pos 4 0 4 := by
  have avoid {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) : nT ≠ 3 ∧ nT ≠ 4 := by
    obtain ⟨x,hx,out⟩ := target_of_leaf heavy cell pos leaf
    obtain ⟨y,hy,ht,_⟩ := out 1 0
    obtain ⟨a,ha⟩ := address_cover hx
    obtain ⟨part,mem,proof⟩ := done a
    rw [← ha] at hy
    have good := proof a mem y hy
    unfold outside34 at good
    rw [ht] at good
    exact good
  exact ⟨fun leaf => (avoid leaf).1 rfl, fun leaf => (avoid leaf).2 rfl⟩

#check atIndex_mem
#check exists_index
#check inputAt_mem
#check address_cover
#check in_tile
#check split_by_row
#check step_origin
#check dirs_origin
#check one_sweep
#check projected_mem
#check pair_sound
#check lists_sound
#check test_sound
#check block_sound
#check direct_sound
#check cover_by_rows
#check excludes_of_cover
#print axioms atIndex_mem
#print axioms exists_index
#print axioms inputAt_mem
#print axioms address_cover
#print axioms in_tile
#print axioms split_by_row
#print axioms step_origin
#print axioms dirs_origin
#print axioms one_sweep
#print axioms projected_mem
#print axioms pair_sound
#print axioms lists_sound
#print axioms test_sound
#print axioms block_sound
#print axioms direct_sound
#print axioms cover_by_rows
#print axioms excludes_of_cover

end Binary73.F4Blocks84
