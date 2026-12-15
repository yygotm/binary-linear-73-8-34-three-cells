import Binary73.F3Cut96
import Binary73.F3Trace97
import Binary73.F3Roots95

namespace Binary73.F3T1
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

/-- A single shift for the whole configuration, with the least index at a tie. -/
def FirstPeak (q : Entry) (a : Label) : Prop :=
  ∀ t : Label, weightAt 2 q.ke t ≤ weightAt 2 q.ke a ∧
    (weightAt 2 q.ke t = weightAt 2 q.ke a → a.val ≤ t.val)

instance (q : Entry) (a : Label) : Decidable (FirstPeak q a) := by
  unfold FirstPeak
  infer_instance

/-- Same box and same shape for both alternatives. Each test concerns one word. -/
def wins (q : Entry) (a : Label) (s : Fin 7) : Bool :=
  fails (boxOf q) (2,a) (weightAt 2 q.ke a) s ||
  fails (boxOf q) (1,0) (weightAt 1 q.kf 0) s

def Certificate (q : Entry) (a : Label) : Prop :=
  FirstPeak q a ∧ ∀ s : Fin 7, wins q a s = true

instance (q : Entry) (a : Label) : Decidable (Certificate q a) := by
  unfold Certificate
  infer_instance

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
    (pass : ∃ a : Label, Certificate (realEntry c) a) : False := by
  obtain ⟨s,hs⟩ := one_shape p W
  obtain ⟨a,cert⟩ := pass
  unfold Certificate at cert
  have ok := cert.2 s
  unfold wins at ok
  rcases Bool.or_eq_true_iff.mp ok with yes | yes
  · have safe := no_fail heavy p W ext (actual_holds c keep) s hs (2,a)
      (show (2 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe yes
  · have safe := no_fail heavy p W ext (actual_holds c keep) s hs (1,0)
      (show (1 : Fin 8) ≠ 0 by decide)
    rw [W.readW] at safe
    exact safe yes

#check actual_holds
#check reject_frame
#print axioms actual_holds
#print axioms reject_frame

end
end Binary73.F3T1
