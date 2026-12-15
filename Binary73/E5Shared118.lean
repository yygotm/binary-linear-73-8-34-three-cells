import Binary73.F2Pin103
import Binary73.E5Rows118
import Binary73.F2Check100
import Binary73.F2Rows101
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F3Cache93
import Binary73.F3Columns93
import Binary73.F3Outer93
import Binary73.F3TypeOptions93
import Binary73.F3Refine93
import Binary73.F3OrdinaryPool93
import Binary73.F3Frame94
import Binary73.F3Roots94
import Binary73.F4Bounds89

namespace Binary73.E5T3
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

variable {s h w : Fin 8} {a b c : Fin 256} {x : Binary73.F3Refine93.Rows} {picks : Binary73.F3Refine93.Picks}

theorem shared_bit (data : Binary73.E5T3.Joint s h w a b c x picks) (i : Fin 7) :
    (Binary73.F2E1.baseBits (x 0).counts (x 1).counts a b i).testBit (picks i).val = true ∧
    (Binary73.F2E1.allBits (x 0).counts (x 1).counts a b c i).testBit (picks i).val = true := by
  have here (t : Fin 7) := (Binary73.F3TypeOptions93.mem_matchRegion (Binary73.F3Columns93.smallSize i) t ((x t).counts i) (picks i)).mp
    (data.columns t i)
  have fbit := Binary73.F3Cache93.bucket_hit i 0 _ (picks i) (here 0)
  have ebit := Binary73.F3Cache93.bucket_hit i 1 _ (picks i) (here 1)
  have hit (t : Fin 7) (ht : t ∈ Binary73.F3Refine93.ordinaryZ) :
      (Binary73.F3Cache93.dirBits i t (Binary73.F3Outer93.maskAt a b c t)).testBit (picks i).val = true :=
    Binary73.F3Cache93.dir_hit i t _ (picks i) (data.ordinaryRows t ht) (here t)
  have h2 := hit 2 (by decide)
  have h3 := hit 3 (by decide)
  have h4 := hit 4 (by decide)
  have h5 := hit 5 (by decide)
  have h6 := hit 6 (by decide)
  change (Binary73.F3Cache93.dirBits i 2 (a ^^^ b)).testBit (picks i).val = true at h2
  change (Binary73.F3Cache93.dirBits i 3 c).testBit (picks i).val = true at h3
  change (Binary73.F3Cache93.dirBits i 4 (a ^^^ c)).testBit (picks i).val = true at h4
  change (Binary73.F3Cache93.dirBits i 5 (b ^^^ c)).testBit (picks i).val = true at h5
  change (Binary73.F3Cache93.dirBits i 6 ((a ^^^ b) ^^^ c)).testBit (picks i).val = true at h6
  simp [Binary73.F2E1.baseBits,Binary73.F2E1.allBits,Nat.testBit_and,fbit,ebit,h2,h3,h4,h5,h6]

theorem actual_holds (data : Binary73.E5T3.Joint s h w a b c x picks) :
    Binary73.F4T1.Holds (Binary73.F2E2.boxFor (Binary73.F2E2.readKey a b c x)) (Binary73.F3T4.rewrap x) := by
  have pool (t : Fin 7) (ht : t ∈ Binary73.F3Refine93.ordinaryZ) : x t ∈ Binary73.F3OrdinaryPool93.poolsFor (Binary73.F3Outer93.maskAt a b c) t := by
    rw [Binary73.F3OrdinaryPool93.pool_at _ t ht]
    exact data.ordinaryRows t ht
  have hb := Binary73.F3T4.narrow_holds (rs := x) (mask := Binary73.F3Outer93.maskAt a b c) (r := picks) data.columns pool
  simp only [Binary73.F2E2.boxFor,Binary73.F2E2.readKey,Binary73.F2E2.packed,Binary73.F3T4.seven_exact]
  exact hb

theorem actual_split (data : Binary73.E5T3.Joint s h w a b c x picks) :
    ∃ ns ∈ Binary73.F2E6.choices (Binary73.F2E2.readKey a b c x), Binary73.F4T1.Holds (Binary73.F2E6.pinned (Binary73.F2E2.readKey a b c x) ns) (Binary73.F3T4.rewrap x) := by
  have pool (t : Fin 7) (ht : t ∈ Binary73.F3Refine93.ordinaryZ) : x t ∈ Binary73.F3OrdinaryPool93.poolsFor (Binary73.F3Outer93.maskAt a b c) t := by
    rw [Binary73.F3OrdinaryPool93.pool_at _ t ht]
    exact data.ordinaryRows t ht
  obtain ⟨ok,hb⟩ := Binary73.F2E6.restricted_rows (rs := x) (mask := Binary73.F3Outer93.maskAt a b c) (r := picks) data.columns pool
  refine ⟨List.ofFn (x 3).counts,?_,?_⟩
  · simp only [Binary73.F2E6.choices,Binary73.F2E2.readKey,Binary73.F2E2.packed,Binary73.F3T4.seven_exact]
    exact List.mem_map.mpr ⟨x 3,List.mem_filter.mpr ⟨data.ordinaryRows 3 (by decide),ok⟩,rfl⟩
  · simp only [Binary73.F2E6.pinned,Binary73.F2E2.readKey,Binary73.F2E2.packed,Binary73.F3T4.seven_exact]
    exact hb

#check Binary73.E5T3.shared_bit
#check Binary73.E5T3.actual_holds
#check Binary73.E5T3.actual_split

#print axioms Binary73.E5T3.shared_bit
#print axioms Binary73.E5T3.actual_holds
#print axioms Binary73.E5T3.actual_split

end Binary73.E5T3
