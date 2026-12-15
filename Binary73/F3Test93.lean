import Binary73.F3Cache93

namespace Binary73.F3T5
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F3Rows93
open F3Columns93 F3EPairs93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93
open F3ERows93 F3Outer93 F3Cache93

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/- Only the Cartesian product of seven sets of e counts is needed.
   It is an overestimate; each component retains its actual column index. -/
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

def domainBits (nf : Fin 7 → ℕ) (mask : Fin 7 → Fin 256) (i : Fin 7) : ℕ :=
  bucket i 0 (nf i) &&& dirBits i 2 (mask 2) &&& dirBits i 3 (mask 3) &&&
    dirBits i 4 (mask 4) &&& dirBits i 5 (mask 5) &&& dirBits i 6 (mask 6)

def emptySlot (ds : Fin 7 → ℕ) : Bool :=
  (List.finRange 7).any fun i => decide (ds i = 0)

def eChoices (ds : Fin 7 → ℕ) (i : Fin 7) : List ℕ :=
  (List.range (smallSize i + 1)).filter fun n => decide ((ds i &&& bucket i 1 n) ≠ 0)

def eVectors (ds : Fin 7 → ℕ) : List (Fin 7 → ℕ) :=
  (tuples (List.ofFn (eChoices ds))).filterMap decodeSeven


theorem joint_hit (x : Rows) (mask : Fin 7 → Fin 256) (r : Picks)
    (agree : ∀ t, Agrees r t (x t))
    (rows : ∀ t ∈ ordinaryZ, x t ∈ poolsFor mask t) (i : Fin 7) :
    (domainBits (x 0).counts mask i).testBit (r i).val = true ∧
      (bucket i 1 ((x 1).counts i)).testBit (r i).val = true := by
  have here (t : Fin 7) := (mem_matchRegion (smallSize i) t ((x t).counts i) (r i)).mp (agree t i)
  have fbit := bucket_hit i 0 _ (r i) (here 0)
  have ebit := bucket_hit i 1 _ (r i) (here 1)
  have hit (t : Fin 7) (ht : t ∈ ordinaryZ) :
      (dirBits i t (mask t)).testBit (r i).val = true := by
    have hw := rows t ht
    rw [pool_at mask t ht] at hw
    exact dir_hit i t (mask t) (r i) hw (here t)
  refine ⟨?_,ebit⟩
  have h2 := hit 2 (by decide)
  have h3 := hit 3 (by decide)
  have h4 := hit 4 (by decide)
  have h5 := hit 5 (by decide)
  have h6 := hit 6 (by decide)
  simp [domainBits,Nat.testBit_and,fbit,h2,h3,h4,h5,h6]

theorem vector_kept (x : Rows) (mask : Fin 7 → Fin 256) (r : Picks)
    (agree : ∀ t, Agrees r t (x t))
    (rows : ∀ t ∈ ordinaryZ, x t ∈ poolsFor mask t)
    (bound : ∀ i, (x 1).counts i ≤ smallSize i) :
    emptySlot (domainBits (x 0).counts mask) ≠ true ∧
    (x 1).counts ∈ eVectors (domainBits (x 0).counts mask) := by
  constructor
  · intro h
    unfold emptySlot at h
    obtain ⟨i,_,hz⟩ := List.any_eq_true.mp h
    have hit := (joint_hit x mask r agree rows i).1
    rw [of_decide_eq_true hz] at hit
    simp at hit
  · unfold eVectors
    apply List.mem_filterMap.mpr
    refine ⟨List.ofFn (x 1).counts,(tuples_iff _ (x 1).counts).mpr ?_,decode_ofFn _⟩
    intro i
    obtain ⟨h1,h2⟩ := joint_hit x mask r agree rows i
    have bit : (domainBits (x 0).counts mask i &&& bucket i 1 ((x 1).counts i)).testBit
        (r i).val = true := by
      rw [Nat.testBit_and,h1,h2] <;> rfl
    unfold eChoices
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (bound i)),decide_eq_true ?_⟩
    intro hz
    rw [hz] at bit
    simp at bit

def tauFor (strong : Fin 256) : Fin 256 := strong ^^^ 255

theorem all_weak (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (noE : tally tag .E = 0) :
    tauFor (tagMask tag idx .F) = tagMask tag idx .T := by
  have flip : ∀ m : Fin 256, ∀ t : Fin 8,
      flag (tauFor m) t = (if flag m t = 1 then 0 else 1) := by decide +kernel
  apply cube.injective
  funext t
  change flag (tauFor (tagMask tag idx .F)) t = flag (tagMask tag idx .T) t
  have ne : tag (idx t) ≠ .E := by
    intro eq
    unfold tally at noE
    have mem : idx t ∈ Finset.univ.filter (fun i => tag i = .E) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (idx t),eq⟩
    rw [Finset.card_eq_zero.mp noE] at mem
    exact Finset.notMem_empty _ mem
  rw [flip,tag_bit,tag_bit]
  generalize he : tag (idx t) = y at ne ⊢
  cases y with
  | F => decide
  | E => exact (ne rfl).elim
  | T => decide

/-- A rejected real row would have to fail either inversion or compatibility. -/
def rejectPair (b strong : Fin 256) (ns : Fin 7 → ℕ) : Bool :=
  match pairSums ns with
  | none => true
  | some s => decide (tryTau b strong s (tauFor strong) = none)

def rejectKey (nf : Fin 7 → ℕ) (a b d strong : Fin 256) : Bool :=
  let ds := domainBits nf (maskAt a b d)
  emptySlot ds || (eVectors ds).all (rejectPair b strong)

theorem reject_impossible {b strong : Fin 256} {ns : Fin 7 → ℕ}
    {s : Fin 8 → ℤ} {k : List ℕ} (ok : rejectPair b strong ns = true)
    (pairs : pairSums ns = some s) (trial : tryTau b strong s (tauFor strong) = some k) :
    False := by
  unfold rejectPair at ok
  rw [pairs] at ok
  have h : tryTau b strong s (tauFor strong) = none := of_decide_eq_true ok
  rw [trial] at h
  cases h

theorem reject_sound {nf ns : Fin 7 → ℕ} {a b d strong : Fin 256}
    {s : Fin 8 → ℤ} {k : List ℕ}
    (ok : rejectKey nf a b d strong = true)
    (live : emptySlot (domainBits nf (maskAt a b d)) ≠ true)
    (member : ns ∈ eVectors (domainBits nf (maskAt a b d)))
    (pairs : pairSums ns = some s) (trial : tryTau b strong s (tauFor strong) = some k) :
    False := by
  unfold rejectKey at ok
  have allSafe := (Bool.or_eq_true_iff.mp ok).resolve_left live
  exact reject_impossible (List.all_eq_true.mp allSafe ns member) pairs trial

/- Check the projection of the entire generated list. The key includes all
   seven f counts in their original order and both masks. -/
abbrev Key := List ℕ × Fin 256 × Fin 256

def keyOf (k : List ℕ) : Key :=
  ((smallCountsList k 1).getD [], phaseA k, phaseStrong k)

def keys : List Key := [
  ([3,3,2,3,2,3,2], 106, 21),
  ([3,1,2,3,2,1,2], 166, 21),
  ([3,3,2,1,2,1,2], 154, 21),
  ([3,1,2,1,2,3,2], 86, 21),
  ([3,3,2,3,3,2,2], 108, 19),
  ([3,1,2,3,3,2,2], 160, 19),
  ([3,3,2,1,1,2,2], 156, 19),
  ([3,1,2,1,1,2,2], 80, 19),
  ([3,2,3,3,3,2,2], 172, 19),
  ([3,2,1,3,3,2,2], 96, 19),
  ([3,2,3,1,1,2,2], 92, 19),
  ([3,2,1,1,1,2,2], 144, 19),
  ([3,3,2,3,3,2,2], 156, 35),
  ([3,1,2,3,3,2,2], 80, 35),
  ([3,3,2,1,1,2,2], 108, 35),
  ([3,1,2,1,1,2,2], 160, 35),
  ([3,2,3,3,3,2,2], 92, 35),
  ([3,2,1,3,3,2,2], 144, 35),
  ([3,2,3,1,1,2,2], 172, 35),
  ([3,2,1,1,1,2,2], 96, 35)]

theorem key_table : (f_rows.map keyOf).dedup = keys := by decide +kernel
theorem key_length : keys.length = 20 := by decide +kernel

def atIndex {α : Type} {n : ℕ} (xs : List α) (len : xs.length = n) (i : Fin n) : α :=
  xs.get ⟨i.val, by rw [len]; exact i.isLt⟩

theorem atIndex_mem {α : Type} {n : ℕ} (xs : List α) (len : xs.length = n) (i : Fin n) :
    atIndex xs len i ∈ xs :=
  List.mem_iff_get.mpr ⟨⟨i.val, by rw [len]; exact i.isLt⟩,rfl⟩

theorem exists_index {α : Type} {n : ℕ} {xs : List α} {x : α}
    (len : xs.length = n) (mem : x ∈ xs) : ∃ i : Fin n, atIndex xs len i = x := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
  exact ⟨⟨j.val, by rw [← len]; exact j.isLt⟩,hj⟩


def atMask (i : Fin 32) := atIndex masksBC masksBC_length i
def atRow (i : Fin 20) := atIndex keys key_length i

def runList (b d : Fin 256) (ns : List ℕ) (a strong : Fin 256) : Bool :=
  match decodeSeven ns with
  | none => false
  | some nf => rejectKey nf a b d strong

def runKey (b d : Fin 256) (q : Key) : Bool := runList b d q.1 q.2.1 q.2.2

def checkAt (r : Fin 20) (b d : Fin 32) := runKey (atMask b) (atMask d) (atRow r)
def All305 : Prop := ∀ r b d, checkAt r b d = true

theorem apply_table (ok : All305) {k : List ℕ} {b d : Fin 256} {nf : Fin 7 → ℕ}
    (hk : k ∈ f_rows) (hb : b ∈ masksBC) (hd : d ∈ masksBC)
    (hn : smallCountsList k 1 = some (List.ofFn nf)) :
    rejectKey nf (phaseA k) b d (phaseStrong k) = true := by
  have mem : keyOf k ∈ keys := by
    rw [← key_table,List.mem_dedup]
    exact List.mem_map.mpr ⟨k,hk,rfl⟩
  obtain ⟨r,hr⟩ := exists_index key_length mem
  obtain ⟨u,hu⟩ := exists_index masksBC_length hb
  obtain ⟨w,hw⟩ := exists_index masksBC_length hd
  have pass : runKey (atIndex masksBC masksBC_length u) (atIndex masksBC masksBC_length w)
      (atIndex keys key_length r) = true := ok r u w
  rw [hr,hu,hw] at pass
  unfold keyOf at pass
  rw [hn] at pass
  change runList b d (List.ofFn nf) (phaseA k) (phaseStrong k) = true at pass
  unfold runList at pass
  rw [decode_ofFn] at pass
  exact pass


#check joint_hit
#check vector_kept
#check all_weak
#check reject_impossible
#check reject_sound
#check key_table
#check key_length
#check apply_table
#print axioms joint_hit
#print axioms vector_kept
#print axioms all_weak
#print axioms reject_impossible
#print axioms reject_sound
#print axioms key_table
#print axioms key_length
#print axioms apply_table

end Binary73.F3T5
