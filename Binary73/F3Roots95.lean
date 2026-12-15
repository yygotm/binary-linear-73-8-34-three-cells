import Binary73.F3Cut95
import Binary73.F3Trace95
import Binary73.F3Roots94

namespace Binary73.F3T3
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Std93 F3Bridge93 F3Rows93 F3Point93 F3Diff93 F3Columns93 F3EPairs93
open F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3ERows93 F3Outer93 F3Cache93
open F3T5 (atIndex exists_index atRow atMask keyOf Key domainBits emptySlot eVectors)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open F3T4 (Entry baseline realEntry atK row_link)

open F4T1 (Frame weightAt Holds one_shape oldAt)
open F3T4 (narrow_holds boxOf seven_exact rewrap makeFrame)
open Coincident52 (dir)

/-- Only three ordered tests. For a repeated offset this counts the
    same upper/lower bound twice. -/
def testRoot (q : Entry) (s : Fin 7) : Bool :=
  ([0,2,3] : List Label).any fun b =>
    fails (boxOf q) 0 b (weightAt 1 q.kf 0) (weightAt 1 q.kf b) s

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

theorem actual_exterior (p : Parent C U) (br : Bridge pos ch P v h o M)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    Exterior (makeFrame p br c) := by
  intro j hj
  have d2 : dir bD 2 = pos.e := congrArg Subtype.val (same_diff c).original.original.second
  change (dir bD 2).val.val j +
    (param ch.a (oldAt (back P M o) σ bD 2 0)).val.val j = 1
  rw [d2,F6Upper57.outer_kills_U hj,add_zero,F6Upper57.e_bit p pos hj]

/-- Same c, same root, same columns. The finite checks may select
    different partners for different shapes. -/
theorem reject_frame (heavy : Heavy71) (p : Parent C U)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) (keep : Retained c)
    (W : Frame pos ch (rewrap (physicalRows c))) (ext : Exterior W)
    (pass : ∀ s : Fin 7, testRoot (realEntry c) s = true) : False := by
  obtain ⟨s,hs⟩ := one_shape p W
  have ok := pass s
  unfold testRoot at ok
  obtain ⟨b,hb,yes⟩ := List.any_eq_true.mp ok
  have low : b.val < 4 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl <;> decide
  have safe := no_fail heavy p W ext (actual_holds c keep) s hs 0 b (by decide) low
  rw [W.readW,W.readW] at safe
  exact safe yes

#check actual_holds
#check actual_exterior
#check reject_frame
#print axioms actual_holds
#print axioms actual_exterior
#print axioms reject_frame

end
end Binary73.F3T3
