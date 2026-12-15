import Binary73.F4Blocks84

namespace Binary73.F4Gate86
open F4Rows69 F4OrdinaryPool80 F4ERefine82 F4Outer83 F4Blocks84

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- The second rejection is conditional on successful f counts. -/
inductive Gate where
  | noCounts
  | oddA
  | ready (ns : List ℕ) (a strong : Fin 256)
  deriving DecidableEq

def rowK (r : Fin 140) : List ℕ := atIndex f_rows f_rows_length r

def gateOf (k : List ℕ) : Gate :=
  match fCounts k with
  | none => .noCounts
  | some nf =>
    if countBits 8 (phaseA k).val % 2 = 0
    then .ready (List.ofFn nf) (phaseA k) (phaseStrong k)
    else .oddA

def actual (r : Fin 140) : Gate := gateOf (rowK r)

def live : Gate → Bool
  | .ready _ _ _ => true
  | _ => false

theorem noCounts_iff (k : List ℕ) : gateOf k = .noCounts ↔ fCounts k = none := by
  cases h : fCounts k with
  | none => simp [gateOf, h]
  | some nf =>
    by_cases p : countBits 8 (phaseA k).val % 2 = 0 <;> simp [gateOf, h, p]

theorem oddA_iff (k : List ℕ) : gateOf k = .oddA ↔
    (∃ nf, fCounts k = some nf) ∧ countBits 8 (phaseA k).val % 2 ≠ 0 := by
  cases h : fCounts k with
  | none => simp [gateOf, h]
  | some nf =>
    by_cases p : countBits 8 (phaseA k).val % 2 = 0 <;> simp [gateOf, h, p]

/-- No reference to a mask list is needed for the two empty cases. -/
theorem noCounts_empty {k : List ℕ} (h : fCounts k = none) (b d : Fin 256) :
    runInput 1 0 ⟨k,b,d⟩ = [] := by
  simp only [runInput, h]

theorem oddA_empty {k : List ℕ} (h : countBits 8 (phaseA k).val % 2 ≠ 0)
    (b d : Fin 256) : runInput 1 0 ⟨k,b,d⟩ = [] := by
  cases hn : fCounts k <;> simp only [runInput, hn, if_neg h]

/-- This reconstructs the whole list of candidates, not just its length. -/
def replay (b d : Fin 256) : Gate → List Candidate
  | .noCounts => []
  | .oddA => []
  | .ready ns a strong =>
    match decodeSeven ns with
    | none => []
    | some nf => candidates nf (poolsFor (maskAt a b d)) b strong 1 0

theorem run_gate (k : List ℕ) (b d : Fin 256) :
    runInput 1 0 ⟨k,b,d⟩ = replay b d (gateOf k) := by
  cases h : fCounts k with
  | none => simp only [runInput, gateOf, h, replay]
  | some nf =>
    by_cases p : countBits 8 (phaseA k).val % 2 = 0
    · simp only [runInput, gateOf, h, if_pos p, replay, decode_ofFn]
    · simp only [runInput, gateOf, h, if_neg p, replay]

def atMask (i : Fin 32) := atIndex masksBC masksBC_length i

theorem run_row (r : Fin 140) (b d : Fin 32) :
    runInput 1 0 (inputAt ⟨r,b,d⟩) = replay (atMask b) (atMask d) (actual r) :=
  run_gate (rowK r) (atMask b) (atMask d)

theorem run_same {r s : Fin 140} (h : actual r = actual s) (b d : Fin 32) :
    runInput 1 0 (inputAt ⟨r,b,d⟩) = runInput 1 0 (inputAt ⟨s,b,d⟩) := by
  rw [run_row r, run_row s, h]

theorem clear_same {r s : Fin 140} (h : actual r = actual s) (b d : Fin 32) :
    Clear ⟨r,b,d⟩ ↔ Clear ⟨s,b,d⟩ := by
  unfold Clear
  rw [run_same h b d]

/-- Preserve the lists, in their original order and with repetitions.
    The relaxed test ignores the parity guard, so a live key is required. -/
theorem read_ready {k : List ℕ} {ns : List ℕ} {a strong : Fin 256}
    (h : gateOf k = .ready ns a strong) :
    fCounts k = decodeSeven ns ∧ phaseA k = a ∧ phaseStrong k = strong := by
  cases hn : fCounts k with
  | none => simp [gateOf, hn] at h
  | some nf =>
    by_cases p : countBits 8 (phaseA k).val % 2 = 0
    · simp only [gateOf, hn, if_pos p] at h
      obtain ⟨eqn,eqa,eqs⟩ := Gate.ready.inj h
      rw [← eqn, decode_ofFn]
      exact ⟨rfl,eqa,eqs⟩
    · simp [gateOf, hn, p] at h

theorem same_ready {k l : List ℕ} {ns : List ℕ} {a strong : Fin 256}
    (hk : gateOf k = .ready ns a strong) (hl : gateOf l = .ready ns a strong)
    (b d : Fin 256) :
    optionsAt ⟨k,b,d⟩ = optionsAt ⟨l,b,d⟩ ∧ testInput ⟨k,b,d⟩ = testInput ⟨l,b,d⟩ := by
  obtain ⟨fk,ak,sk⟩ := read_ready hk
  obtain ⟨fl,al,sl⟩ := read_ready hl
  constructor
  · simp only [optionsAt, fk, fl, ak, al]
  · simp only [testInput, optionsAt, fk, fl, ak, al, sk, sl]

theorem share_projection {r s : Fin 140} (eq : actual r = actual s)
    (ok : live (actual r) = true) (b d : Fin 32) :
    optionsAt (inputAt ⟨r,b,d⟩) = optionsAt (inputAt ⟨s,b,d⟩) ∧
    testInput (inputAt ⟨r,b,d⟩) = testInput (inputAt ⟨s,b,d⟩) := by
  cases h : actual r with
  | noCounts => simp [h, live] at ok
  | oddA => simp [h, live] at ok
  | ready ns a strong =>
    exact same_ready (k := rowK r) (l := rowK s) h (eq.symm.trans h) (atMask b) (atMask d)

theorem rejected_empty {r : Fin 140} (h : live (actual r) = false)
    (b d : Fin 32) : runInput 1 0 (inputAt ⟨r,b,d⟩) = [] := by
  rw [run_row]
  cases he : actual r with
  | noCounts => rfl
  | oddA => rfl
  | ready _ _ _ => simp [he, live] at h

def Whole (r : Fin 140) : Prop := ∀ b d : Fin 32, Clear ⟨r,b,d⟩

theorem rejected_whole {r : Fin 140} (h : live (actual r) = false) : Whole r := by
  intro b d y hy
  rw [rejected_empty h b d] at hy
  simp only [List.not_mem_nil] at hy

theorem whole_block {r : Fin 140} (done : Whole r) (bs ds : List (Fin 32)) :
    BlockClear (tile r bs ds) := by
  intro a ha
  unfold tile at ha
  obtain ⟨b,_,hm⟩ := List.mem_flatMap.mp ha
  have hit : ∃ d : Fin 32, d ∈ ds ∧ Address.mk r b d = a := List.mem_map.mp hm
  obtain ⟨d,_,eq⟩ := hit
  rw [← eq]
  exact done b d

/- Proposed finite data. The four independent band checks compare every
   actual gate with its entry. No evaluation of an individual B,C pair. -/
def catalog : List (Fin 140 × Gate) := [
  (0, .ready [3,3,3,3,3,3,2] 232 23),
  (1, .ready [3,1,1,3,3,1,2] 36 23),
  (2, .ready [3,3,3,1,1,1,2] 24 23),
  (3, .ready [3,1,1,1,1,3,2] 212 23),
  (8, .ready [3,3,3,3,3,2,3] 228 27),
  (9, .ready [3,1,1,3,3,2,1] 40 27),
  (10, .ready [3,3,3,1,1,2,1] 20 27),
  (11, .ready [3,1,1,1,1,2,3] 216 27),
  (20, .ready [3,3,3,3,3,2,3] 216 39),
  (21, .ready [3,1,1,3,3,2,1] 20 39),
  (22, .ready [3,3,3,1,1,2,1] 40 39),
  (23, .ready [3,1,1,1,1,2,3] 228 39),
  (24, .ready [3,3,3,3,3,3,2] 212 43),
  (25, .ready [3,1,1,3,3,1,2] 24 43),
  (26, .ready [3,3,3,1,1,1,2] 36 43),
  (27, .ready [3,1,1,1,1,3,2] 232 43),
  (30, .ready [2,3,2,0,2,1,2] 210 85),
  (31, .ready [2,1,2,0,2,3,2] 30 85),
  (34, .ready [3,2,2,0,1,2,2] 180 51),
  (35, .ready [3,2,2,0,1,2,2] 120 51),
  (40, .ready [4,2,2,3,3,2,2] 12 51),
  (41, .ready [4,2,2,3,3,2,2] 192 51),
  (42, .ready [4,2,2,1,1,2,2] 252 51),
  (43, .ready [4,2,2,1,1,2,2] 48 51),
  (58, .ready [3,3,2,0,1,1,2] 90 85),
  (59, .ready [3,1,2,0,1,3,2] 150 85),
  (62, .ready [3,3,2,0,1,1,2] 60 51),
  (63, .ready [3,1,2,0,1,3,2] 240 51),
  (66, .ready [3,2,3,0,1,2,1] 60 51),
  (67, .ready [3,2,1,0,1,2,3] 240 51),
  (68, .ready [4,3,3,3,3,2,2] 204 51),
  (69, .ready [4,1,1,3,3,2,2] 0 51),
  (70, .ready [4,3,3,1,1,2,2] 60 51),
  (71, .ready [4,1,1,1,1,2,2] 240 51),
  (90, .ready [4,3,3,0,0,1,1] 60 51),
  (91, .ready [4,1,1,0,0,3,3] 240 51),
  (134, .ready [4,2,2,0,0,2,2] 60 51),
  (139, .ready [4,2,2,0,0,2,2] 240 51)]

/-- Codes 0..37 select a key, 38 marks a missing count. -/
def codes : List ℕ := [
  0,1,2,3,0,1,2,3,4,5,6,7,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,38,38,16,17,38,38,18,
  19,38,38,19,18,20,21,22,23,20,21,22,23,20,21,22,23,20,21,22,23,38,38,24,25,38,38,26,27,38,38,28,29,30,31,
  32,33,30,31,32,33,30,31,32,33,30,31,32,33,38,38,38,38,38,38,34,35,38,38,34,35,38,38,34,35,38,38,34,35,38,
  38,34,35,38,38,34,35,38,38,38,38,38,38,36,37,38,38,36,37,38,38,36,37,38,38,36,37,38,38,36,37,38,38,36,37]

def entry (r : Fin 140) : Fin 140 × Gate :=
  (catalog[(codes[r.val]?).getD 38]?).getD (r,.noCounts)

def table (r : Fin 140) : Gate := (entry r).2
def leader (r : Fin 140) : Fin 140 := (entry r).1
def reps : List (Fin 140) := catalog.map Prod.fst

def band (j : ℕ) : List (Fin 140) :=
  (List.finRange 140).filter fun r => decide (r.val / 35 = j)

def checkBand (j : ℕ) : Bool :=
  (band j).all fun r => decide (actual r = table r)

theorem checked_at {j : ℕ} (ok : checkBand j = true)
    {r : Fin 140} (hr : r ∈ band j) : actual r = table r :=
  of_decide_eq_true (List.all_eq_true.mp ok r hr)

theorem clear_in_band {j : ℕ} (ok : checkBand j = true)
    {r : Fin 140} (hr : r ∈ band j) (h : live (table r) = false) : Whole r := by
  apply rejected_whole
  rw [checked_at ok hr]
  exact h

#check noCounts_iff
#check oddA_iff
#check noCounts_empty
#check oddA_empty
#check run_gate
#check run_row
#check run_same
#check clear_same
#check read_ready
#check same_ready
#check share_projection
#check rejected_empty
#check rejected_whole
#check whole_block
#check checked_at
#check clear_in_band
#print axioms noCounts_iff
#print axioms oddA_iff
#print axioms noCounts_empty
#print axioms oddA_empty
#print axioms run_gate
#print axioms run_row
#print axioms run_same
#print axioms clear_same
#print axioms read_ready
#print axioms same_ready
#print axioms share_projection
#print axioms rejected_empty
#print axioms rejected_whole
#print axioms whole_block
#print axioms checked_at
#print axioms clear_in_band

end Binary73.F4Gate86
