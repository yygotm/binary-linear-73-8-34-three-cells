import Binary73.F3Pair98
import Binary73.F3Trace98
import Binary73.F3Roots95

namespace Binary73.F3T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Std93 F3Bridge93 F3Rows93 F3Point93 F3Diff93 F3Columns93 F3EPairs93
open F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3ERows93 F3Outer93 F3Cache93
open F3T5 (atIndex exists_index atRow atMask keyOf Key domainBits emptySlot eVectors)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open F3T4 (Entry baseline realEntry atK row_link)

open F4T1 (Frame weightAt Holds one_shape)
open F3T4 (narrow_holds boxOf seven_exact rewrap)
open F3T3 (Exterior)

open F3T2 (fails no_fail)

/-- A single offset in f+U, or the fixed pair at offsets 0 and 4.
    Both weights and all auxiliary sums come from this same entry. -/
def testRoot (q : Entry) (s : Fin 7) : Option Label → Bool
  | some a => fails (boxOf q) (1,a) (weightAt 1 q.kf a) s
  | none => pairFails (boxOf q) 0 4 (weightAt 1 q.kf 0) (weightAt 1 q.kf 4) s

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}



theorem actual_holds (c : OptionRows fam P v h o M idx bD ρ γ σ) (keep : Retained c) :
    Holds (boxOf (realEntry c)) (rewrap (physicalRows c)) := by
  obtain ⟨r,_,agree⟩ := keep.columns
  let mask := maskAt (realEntry c).a (realEntry c).b (realEntry c).d
  have cover := narrow_holds (rs := physicalRows c) (mask := mask) (r := r)
    agree keep.ordinaryRows
  simp only [boxOf,realEntry,seven_exact]
  exact cover

theorem reject_frame (heavy : Heavy71) (p : Parent C U)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) (keep : Retained c)
    (W : Frame pos ch (rewrap (physicalRows c))) (ext : Exterior W)
    (pass : ∀ s : Fin 7, ∃ w : Option Label, testRoot (realEntry c) s w = true) : False := by
  obtain ⟨s,hs⟩ := one_shape p W
  obtain ⟨w,yes⟩ := pass s
  cases w with
  | none =>
    have safe := no_pair_fail heavy p W ext (actual_holds c keep) s hs 0 4
    rw [W.readW,W.readW] at safe
    exact safe yes
  | some a =>
    have safe := no_fail heavy p W ext (actual_holds c keep) s hs (1,a)
      (show (1 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe yes

#check actual_holds
#check reject_frame
#print axioms actual_holds
#print axioms reject_frame

end
end Binary73.F3T0
