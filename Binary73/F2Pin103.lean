import Binary73.F2Check103
import Binary73.F2Roots101

namespace Binary73.F2E6
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open F2E2 (Key packed readKey boxFor)
open F3T4 (accepts narrowBox narrow_holds seven seven_exact rewrap)
open F3T5 (domainBits)
open F4T1 (Box Holds)

theorem actual_holds {x : Rows} {picks : Picks} {r : Fin 8} {a b c : Fin 256}
    (data : Joint r a b c x picks) :
    Holds (boxFor (readKey a b c x)) (rewrap x) := by
  have pool (t : Fin 7) (ht : t ∈ ordinaryZ) : x t ∈ poolsFor (maskAt a b c) t := by
    rw [pool_at _ t ht]
    exact data.ordinaryRows t ht
  have hb := narrow_holds (rs := x) (mask := maskAt a b c) (r := picks) data.columns pool
  simp only [boxFor,readKey,packed,seven_exact]
  exact hb


/-- H = direction 4, hence index 3 among the seven nonzero directions.
    A split keeps the counts of a single surviving H row, in order. -/
def choices (q : Key) : List (List ℕ) :=
  let mask := maskAt q.1.1 q.2.1.1 q.2.2
  let ds := domainBits (seven q.1.2.1) mask
  ((ordinaryPool (mask 3)).filter (accepts ds (seven q.2.1.2.1) 3)).map
    fun w => List.ofFn w.counts

def restrictH (ds ns : Fin 7 → ℕ) (i : Fin 7) : ℕ :=
  ds i &&& bucket i 3 (ns i)

def pinned (q : Key) (ns : List ℕ) : Box :=
  let mask := maskAt q.1.1 q.2.1.1 q.2.2
  let ds := restrictH (domainBits (seven q.1.2.1) mask) (seven ns)
  narrowBox q.1.2.2 q.2.1.2.2 ds (seven q.2.1.2.1) mask

theorem restricted_rows {rs : Rows} {mask : Fin 7 → Fin 256} {r : Picks}
    (agree : ∀ t, Agrees r t (rs t))
    (pool : ∀ t ∈ ordinaryZ, rs t ∈ poolsFor mask t) :
    accepts (domainBits (rs 0).counts mask) (rs 1).counts 3 (rs 3) = true ∧
    Holds (narrowBox (rs 0).values (rs 1).values
      (restrictH (domainBits (rs 0).counts mask) (rs 3).counts)
      (rs 1).counts mask) (rewrap rs) := by
  have rows (t : Fin 7) (ht : t ∈ ordinaryZ) : rs t ∈ ordinaryPool (mask t) := by
    have q := pool t ht
    rw [pool_at mask t ht] at q
    exact q
  have hit (i t : Fin 7) : (bucket i t ((rs t).counts i)).testBit (r i).val = true :=
    bucket_hit i t _ (r i) ((mem_matchRegion (smallSize i) t ((rs t).counts i) (r i)).mp (agree t i))
  have dirB (i t : Fin 7) (ht : t ∈ ordinaryZ) :
      (dirBits i t (mask t)).testBit (r i).val = true :=
    dir_hit i t _ (r i) (rows t ht) ((mem_matchRegion (smallSize i) t ((rs t).counts i) (r i)).mp (agree t i))
  have dsB (i : Fin 7) : (domainBits (rs 0).counts mask i).testBit (r i).val = true := by
    simp [domainBits,Nat.testBit_and,hit i 0,dirB i 2 (by decide),dirB i 3 (by decide),
      dirB i 4 (by decide),dirB i 5 (by decide),dirB i 6 (by decide)]
  constructor
  · unfold accepts
    apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    intro hz
    have test := congrArg (fun n : ℕ => n.testBit (r i).val) hz
    simp [Nat.testBit_and,dsB i,hit i 1,hit i 3] at test
  intro u
  cases u using Fin.cases with
  | zero => exact List.mem_singleton.mpr rfl
  | succ t =>
    change (rs t).values ∈ (if t = 0 then [(rs 0).values] else if t = 1 then
        [(rs 1).values] else ((ordinaryPool (mask t)).filter
        (accepts (restrictH (domainBits (rs 0).counts mask) (rs 3).counts) (rs 1).counts t)).map RowData.values)
    by_cases a : t = 0
    · subst t; rw [if_pos rfl]; exact List.mem_singleton.mpr rfl
    rw [if_neg a]
    by_cases b : t = 1
    · subst t; rw [if_pos rfl]; exact List.mem_singleton.mpr rfl
    rw [if_neg b]
    have ht := (by decide : ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → j ∈ ordinaryZ) t a b
    refine List.mem_map.mpr ⟨rs t,List.mem_filter.mpr ⟨rows t ht,?_⟩,rfl⟩
    unfold accepts
    apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    intro hz
    have test := congrArg (fun n : ℕ => n.testBit (r i).val) hz
    simp [restrictH,Nat.testBit_and,dsB i,hit i 1,hit i 3,hit i t] at test


theorem actual_split {x : Rows} {picks : Picks} {r : Fin 8} {a b c : Fin 256}
    (data : Joint r a b c x picks) :
    ∃ ns ∈ choices (readKey a b c x), Holds (pinned (readKey a b c x) ns) (rewrap x) := by
  have pool (t : Fin 7) (ht : t ∈ ordinaryZ) : x t ∈ poolsFor (maskAt a b c) t := by
    rw [pool_at _ t ht]
    exact data.ordinaryRows t ht
  obtain ⟨ok,hb⟩ := restricted_rows (rs := x) (mask := maskAt a b c) (r := picks) data.columns pool
  refine ⟨List.ofFn (x 3).counts,?_,?_⟩
  · simp only [choices,readKey,packed,seven_exact]
    exact List.mem_map.mpr ⟨x 3,List.mem_filter.mpr ⟨data.ordinaryRows 3 (by decide),ok⟩,rfl⟩
  · simp only [pinned,readKey,packed,seven_exact]
    exact hb

theorem retained {x : Rows} {picks : Picks} {r : Fin 8} {a b c : Fin 256}
    (data : Joint r a b c x picks) (ok : Checked r) :
    readKey a b c x ∈ survivors ∧ Holds (boxFor (readKey a b c x)) (rewrap x) ∧
      ∃ ns ∈ choices (readKey a b c x), Holds (pinned (readKey a b c x) ns) (rewrap x) :=
  ⟨listed data ok, actual_holds data, actual_split data⟩

#check actual_holds
#check restricted_rows
#check actual_split
#check retained
#print axioms actual_holds
#print axioms restricted_rows
#print axioms actual_split
#print axioms retained

end Binary73.F2E6
