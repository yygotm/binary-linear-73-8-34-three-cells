import Binary73.F3Test93

namespace Binary73.F3T5
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Std93 F3Bridge93 F3Rows93 F3Point93 F3Diff93 F3EPairs93
open F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3ERows93 F3Outer93
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}


/-- Keep a single actual profile index at each column type. The actual
    seven e counts are still present after the five row projections. -/
theorem keep_actual (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    let mask := maskAt (phaseA (physicalRows c 0).values)
      (rowMask fam idx σ (eDir pos)) (rowMask fam idx σ (bD (bits 4)))
    let ds := domainBits (physicalRows c 0).counts mask
    emptySlot ds ≠ true ∧ eN c ∈ eVectors ds := by
  let mask := maskAt (phaseA (physicalRows c 0).values)
    (rowMask fam idx σ (eDir pos)) (rowMask fam idx σ (bD (bits 4)))
  have eq : poolsFor mask = poolsFor (ordinaryMaskAt fam idx bD σ) := actual_pools c
  have rows : ∀ t ∈ ordinaryZ, physicalRows c t ∈ poolsFor mask t := by
    rw [eq]
    exact pair_member c
  have le : ∀ i, (physicalRows c 1).counts i ≤ F3Columns93.smallSize i := by
    rw [counts_e c]
    exact e_bound c
  obtain ⟨r,_,agree⟩ := fixed_picks c
  obtain ⟨live,member⟩ := vector_kept (physicalRows c) mask r agree rows le
  rw [counts_e c] at member
  exact ⟨live,member⟩

theorem actual_contradiction (ok : All305) (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (mt : Matches pos ch P v h o M) (ne : tally fam.tag .E = 0) : False := by
  have hb : rowMask fam idx σ (eDir pos) ∈ masksBC :=
    (mem_masksBC _).mpr (same_diff c).original.validB
  have hd : rowMask fam idx σ (bD (bits 4)) ∈ masksBC :=
    (mem_masksBC _).mpr (same_diff c).original.validC
  have chk := apply_table ok (f_generated c mt) hb hd (f_indexed c)
  rw [f_strong c] at chk
  have trial : tryTau (rowMask fam idx σ (eDir pos)) (tagMask fam.tag idx .F)
      (sums (eK c)) (tauFor (tagMask fam.tag idx .F)) = some (List.ofFn (eK c)) := by
    rw [all_weak fam.tag idx ne]
    exact e_trial c
  obtain ⟨live,member⟩ := keep_actual c
  exact reject_sound chk live member (same_e c).pairs trial

theorem conditional305 (ok : All305) (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 3 0 5 := by
  intro leaf
  obtain ⟨ch,fam,_,ne,_,pts,_,_,_,P,_,_,_,rows⟩ := options_of_leaf heavy cell pos leaf
  obtain ⟨v,_,_,_,_,_,_,_,_,_,h,_,o,_,_,_,_,_,M,_,mt,idx,bD,ρ,γ,σ,c⟩ := rows
  exact actual_contradiction ok c mt ne

#check keep_actual
#check actual_contradiction
#check conditional305
#print axioms keep_actual
#print axioms actual_contradiction
#print axioms conditional305

end
end Binary73.F3T5
