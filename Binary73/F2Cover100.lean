import Binary73.F2Rows100

namespace Binary73.F2E1
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}
variable {fam : Family pos ch} {idx : Fin 8 ≃ Fin 8} {G : Word 4 ≃ᵃ[F] Word 4}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {σ : D U pos.Q →ₗ[F] Word 4}

theorem mask_order (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (σ : D U pos.Q →ₗ[F] Word 4) (first : bD (bits 1) = fDir pos)
    (second : bD (bits 2) = eDir pos) :
    ordinaryZ.map (ordinaryMaskAt fam idx bD σ) =
      fiveMasks (rowMask fam idx σ (fDir pos)) (rowMask fam idx σ (eDir pos))
        (rowMask fam idx σ (bD (bits 4))) := by
  have d3 : (bits 3 : Word 3) = bits 1 + bits 2 := by decide
  have d5 : (bits 5 : Word 3) = bits 1 + bits 4 := by decide
  have d6 : (bits 6 : Word 3) = bits 2 + bits 4 := by decide
  have d7 : (bits 7 : Word 3) = bits 1 + bits 2 + bits 4 := by decide
  change [rowMask fam idx σ (bD (bits 3)), rowMask fam idx σ (bD (bits 4)),
    rowMask fam idx σ (bD (bits 5)), rowMask fam idx σ (bD (bits 6)),
    rowMask fam idx σ (bD (bits 7))] = _
  simp only [d3, d5, d6, d7, map_add, rowMask_add, first, second, fiveMasks]



theorem five_pools (p : Parent C U) (fam : Family pos ch) (st : Stable ch G)
    (dual : ∀ t, DualMatch G t (idx t)) (inK : ∀ z, σ z ∈ oldK ch)
    (first : bD (bits 1) = fDir pos) (second : bD (bits 2) = eDir pos)
    (t : Fin 7) (ht : t ∈ ordinaryZ) :
    realRows (pos := pos) ch G bD σ t ∈ ordinaryPool
      (maskAt (rowMask fam idx σ (fDir pos)) (rowMask fam idx σ (eDir pos))
        (rowMask fam idx σ (bD (bits 4))) t) := by
  rw [read_five _ _ _ _ (mask_order fam idx σ first second) t ht,mem_ordinaryPool]
  let z := bD (bits t.succ.val)
  obtain ⟨n0,n1,n2⟩ := (by decide +kernel : ∀ j : Fin 8, 3 ≤ j.val →
    (bits j.val : Word 3) ≠ 0 ∧ (bits j.val : Word 3) ≠ bits 1 ∧
    (bits j.val : Word 3) ≠ bits 2) t.succ (ordinary_index t ht)
  have nz : z.val ≠ 0 := fun he =>
    n0 (bD.injective ((Subtype.ext he : z = 0).trans (map_zero bD).symm))
  have nf : z.val ≠ pos.f := fun he =>
    n1 (bD.injective ((Subtype.ext he : z = fDir pos).trans first.symm))
  have ne : z.val ≠ pos.e := fun he =>
    n2 (bD.injective ((Subtype.ext he : z = eDir pos).trans second.symm))
  have total := read_total p fam G σ z nz
  rw [targetMass,if_neg nf,if_neg ne] at total
  change (∑ j, (readNat ch G σ z j : ℤ)) = 4 at total
  have hd := invert_exact (observed p fam dual σ z nz)
  rw [ordinary_signal fam idx σ z ne nf] at hd
  have phys := stable_physical_counts (pos := pos) p st inK z nz
  rw [alphaSign,if_neg nf] at phys
  exact ⟨(ordinary_coverage (readNat ch G σ z) (rowMask fam idx σ z)
    (by exact_mod_cast total) hd).member,(list_of_row _ _).trans phys⟩

/-- The position, chart, seven physical rows and column choices are kept.
    This theorem imports no table of candidate signatures for the leaf. -/
theorem coverage215 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) (leaf : AtLeaf pos 2 1 5) :
    ∃ (ch : Chart C U) (fam : Family pos ch) (r s : Fin 8)
      (G : Word 4 ≃ᵃ[F] Word 4) (idx : Fin 8 ≃ Fin 8)
      (b : Word 3 ≃ₗ[F] D U pos.Q) (σ : D U pos.Q →ₗ[F] Word 4) (picks : Picks),
      Shape r s ∧ Stable ch G ∧ (∀ t, DualMatch G t (idx t)) ∧
      (∀ t, fam.tag (idx t) = pattern r s t) ∧
      b (bits 1) = fDir pos ∧ b (bits 2) = eDir pos ∧ (∀ z, σ z ∈ oldK ch) ∧
      Joint r s (rowMask fam idx σ (fDir pos)) (rowMask fam idx σ (eDir pos))
        (rowMask fam idx σ (b (bits 4))) (realRows (pos := pos) ch G b σ) picks := by
  obtain ⟨ch,fam,two,one,_⟩ := leaf
  have p := (cell_iff.mp cell).1
  obtain ⟨r,s,G,idx,shape,st,dual,tags⟩ := charts p fam two one
  obtain ⟨_,b,bf,be⟩ := direction_basis cell pos
  obtain ⟨σ,sk,ma,mb,mc⟩ := gauge_three p fam st bf be dual
  obtain ⟨picks,hp⟩ := picks_exist heavy cell pos st b σ
  obtain ⟨hf,he⟩ := distinguished p fam st dual sk tags ma mb
  refine ⟨ch,fam,r,s,G,idx,b,σ,picks,shape,st,dual,tags,bf,be,sk,⟨?_,?_,mc,
    five_pools p fam st dual sk bf be,hp⟩⟩
  · change (rowMask fam idx σ (fDir pos), List.ofFn (physicalCount ch G σ (b (bits 1)))) ∈ fList r
    rw [bf]
    exact hf
  · change (rowMask fam idx σ (eDir pos), List.ofFn (physicalCount ch G σ (b (bits 2)))) ∈ eList r s
    rw [be]
    exact he

#check mask_order
#check five_pools
#check coverage215
#print axioms mask_order
#print axioms five_pools
#print axioms coverage215

end
end Binary73.F2E1
