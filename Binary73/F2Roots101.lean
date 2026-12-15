import Binary73.F2Check101
import Binary73.F2Frame101
import Binary73.F3Roots94
import Binary73.F3Cut96

namespace Binary73.F2E2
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

open F3T4 (narrowBox narrow_holds seven seven_exact rewrap)
open F3T5 (domainBits)
open F4T1 (Box Frame Holds weightAt one_shape)
open F3T3 (Exterior)
open F3T2 (fails no_fail)

/-- The same two count vectors and five masks are used for all ordinary rows. -/
def boxFor (q : Key) : Box :=
  let mask := maskAt q.1.1 q.2.1.1 q.2.2
  narrowBox q.1.2.2 q.2.1.2.2 (domainBits (seven q.1.2.1) mask) (seven q.2.1.2.1) mask

theorem actual_holds {x : Rows} {picks : Picks} {r s h : Fin 8} {a b c : Fin 256}
    (data : Joint r s h a b c x picks) :
    Holds (boxFor (readKey a b c x)) (rewrap x) := by
  have pool (t : Fin 7) (ht : t ∈ ordinaryZ) : x t ∈ poolsFor (maskAt a b c) t := by
    rw [pool_at _ t ht]
    exact data.ordinaryRows t ht
  have hb := narrow_holds (rs := x) (mask := maskAt a b c) (r := picks) data.columns pool
  simp only [boxFor,readKey,packed,seven_exact]
  exact hb

def tight : List Key := [
  (lineF,lineB0,0), (lineF,lineB0,60), (lineF,lineB60,0), (lineF,lineB60,60)]

/-- The other four pass only the independent projections. The H row is absent. -/
theorem narrow_list : ∀ q ∈ survivors, q ∈ tight ∨ boxFor q 4 = [] := by
  intro q h
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · left; decide +kernel
  · left; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · left; decide +kernel
  · left; decide +kernel
  · right; decide +kernel
  · right; decide +kernel

theorem retained {x : Rows} {picks : Picks} {r s h : Fin 8} {a b c : Fin 256}
    (data : Joint r s h a b c x picks) (ok : Checked r s h) :
    readKey a b c x ∈ tight ∧ Holds (boxFor (readKey a b c x)) (rewrap x) := by
  have hb := actual_holds data
  refine ⟨?_,hb⟩
  rcases narrow_list _ (listed data ok) with inside|empty
  · exact inside
  · have mem := hb 4
    rw [empty] at mem
    simp at mem

theorem singleton_boxes (q : Key) (hq : q ∈ tight) :
    ∀ u : Fin 8, (boxFor q u).length = 1 := by
  simp only [tight,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel

/-- The chosen word is (1,0) in this section. Its actual weight is read
    from the very same f row as the products and the plane. -/
def atF (q : Key) (s : Fin 7) : Bool :=
  fails (boxFor q) (1,0) (weightAt 1 q.1.2.2 0) s

theorem roots00 : ∀ s : Fin 7, atF (lineF,lineB0,0) s = true := by decide +kernel
theorem roots01 : ∀ s : Fin 7, atF (lineF,lineB0,60) s = true := by decide +kernel
theorem roots10 : ∀ s : Fin 7, atF (lineF,lineB60,0) s = true := by decide +kernel
theorem roots11 : ∀ s : Fin 7, atF (lineF,lineB60,60) s = true := by decide +kernel

theorem all_roots (q : Key) (hq : q ∈ tight) (s : Fin 7) : atF q s = true := by
  simp only [tight,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact roots00 s
  · exact roots01 s
  · exact roots10 s
  · exact roots11 s

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}

theorem reject_frame (heavy : Heavy71) (p : Parent C U)
    {x : Rows} {a b c : Fin 256} (W : Frame pos ch (rewrap x)) (ext : Exterior W)
    (keep : readKey a b c x ∈ tight ∧ Holds (boxFor (readKey a b c x)) (rewrap x)) : False := by
  obtain ⟨s,hs⟩ := one_shape p W
  have safe := no_fail heavy p W ext keep.2 s hs (1,0)
    (show (1 : Fin 8) ≠ 0 by decide)
  rw [W.readW] at safe
  exact safe (all_roots _ keep.1 s)

#check actual_holds
#check narrow_list
#check retained
#check singleton_boxes
#check roots00
#check roots01
#check roots10
#check roots11
#check all_roots
#check reject_frame
#print axioms actual_holds
#print axioms narrow_list
#print axioms retained
#print axioms singleton_boxes
#print axioms roots00
#print axioms roots01
#print axioms roots10
#print axioms roots11
#print axioms all_roots
#print axioms reject_frame

end
end Binary73.F2E2
