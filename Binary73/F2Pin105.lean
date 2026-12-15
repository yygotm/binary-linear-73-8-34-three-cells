import Binary73.F2Check105
import Binary73.F2Pin103

namespace Binary73.F2E4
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

open F2E6 (choices pinned restricted_rows)
open F2E2 (Key packed readKey boxFor)
open F3T4 (accepts narrowBox narrow_holds seven seven_exact rewrap)
open F3T5 (domainBits)
open F4T1 (Box Holds)

theorem actual_holds {x : Rows} {picks : Picks} {r s w : Fin 8} {a b c : Fin 256}
    (data : Joint r s w a b c x picks) :
    Holds (boxFor (readKey a b c x)) (rewrap x) := by
  have pool (t : Fin 7) (ht : t ∈ ordinaryZ) : x t ∈ poolsFor (maskAt a b c) t := by
    rw [pool_at _ t ht]
    exact data.ordinaryRows t ht
  have hb := narrow_holds (rs := x) (mask := maskAt a b c) (r := picks) data.columns pool
  simp only [boxFor,readKey,packed,seven_exact]
  exact hb


theorem actual_split {x : Rows} {picks : Picks} {r s w : Fin 8} {a b c : Fin 256}
    (data : Joint r s w a b c x picks) :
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

theorem retained {keys : List Key} {x : Rows} {picks : Picks} {r s w : Fin 8} {a b c : Fin 256}
    (data : Joint r s w a b c x picks) (ok : Checked keys r s w) :
    readKey a b c x ∈ keys ∧ Holds (boxFor (readKey a b c x)) (rewrap x) ∧
      ∃ ns ∈ choices (readKey a b c x), Holds (pinned (readKey a b c x) ns) (rewrap x) :=
  ⟨listed data ok, actual_holds data, actual_split data⟩


#check actual_holds
#check actual_split
#check retained
#print axioms actual_holds
#print axioms actual_split
#print axioms retained

end Binary73.F2E4
