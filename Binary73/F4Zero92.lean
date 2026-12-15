import Binary73.F4Cut91

namespace Binary73.F4T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76 F4SharedCols77 F4TypeOptions78
open F4Refine79 F4OrdinaryPool80 F4ERows81 F4ERefine82 F4Outer83
open Coincident52 (rad nZero qrad card_rad rad_weight_sum dir dir_inj dir_xor)
open Leaf62056 (k pairPi pairTerm tau tauTerm pi_identity)
open scoped BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open F4Blocks84 F4Gate86 F4Scale86 F4Cache87 F4Reps87

open F4T1 (Ix plus low Frame weightAt Box Holds least least_le lowW lowW_le
  shape translate_sum joint_cut demand demand_le bonus radCost cost_le
  narrowBox not_violates violates peak
  Trace trace_of_extracted makeFrame boxFor leader_values guarded_all_at)
open F4T2 (cut mixed_pair spread spread_ge floorSum floor_le highW)


theorem zero_mask : ∀ t : Fin 256, countBits 8 t.val = 0 ↔ t = 0 := by
  decide +kernel

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}

/-- One and the same choice of physical rows, columns, frame and
    radical. No numerical table or prior exclusion is assumed here. -/
theorem zero_of_leaf (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) (leaf : AtLeaf pos 4 4 0) :
    ∃ (ch : Chart C U) (fam : Family pos ch) (pts : Fin 8 → Word 4)
      (P : Placement pts) (v h o : Label) (M : Word 4 ≃ₗ[F] Word 4)
      (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
      (ρ γ σ : D U pos.Q →ₗ[F] Word 4) (c : OptionRows fam P v h o M idx bD ρ γ σ)
      (W : Frame pos ch (physicalRows c)),
      tagMask fam.tag idx .T = 0 ∧ EEntry c ∧ OuterReady c 0 ∧ Trace c W := by
  obtain ⟨ch,fam,_,_,_,pts,_,P,v,h,o,M,idx,bD,ρ,γ,σ,c,_,_,br,_,nt,entry,ex,ready⟩ :=
    outer_of_leaf heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  exact ⟨ch,fam,pts,P,v,h,o,M,idx,bD,ρ,γ,σ,c,makeFrame p br c,
    (zero_mask _).mp nt,entry,ready,trace_of_extracted p br c entry ex⟩

variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}


/-- The actual zero mask is fed to the decoder with the original counts. -/
theorem zero_trial (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (entry : EEntry c) (z : tagMask fam.tag idx .T = 0) :
    tryTau (actualInput c).bMask (tagMask fam.tag idx .F) (sums (eK c)) 0 =
      some (physicalRows c 1).values := by
  have trial : tryTau (actualInput c).bMask (tagMask fam.tag idx .F) (sums (eK c))
      (tagMask fam.tag idx .T) = some (physicalRows c 1).values := by
    rw [entry.realValues]; exact e_trial c
  rw [z] at trial
  exact trial

#check zero_mask
#check zero_of_leaf
#check zero_trial
#print axioms zero_mask
#print axioms zero_of_leaf
#print axioms zero_trial

end
end Binary73.F4T0
