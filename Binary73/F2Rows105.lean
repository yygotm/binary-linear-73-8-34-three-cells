import Binary73.F2Chart105
import Binary73.F2Frame101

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


def signsE (r s w : Fin 8) (b : Fin 256) (t : Fin 8) : ℤ :=
  (if t = 0 ∨ t = r then 1 else if t = s ∨ t = w then 5 else -3) * maskSigns b t

theorem factors (r s w t : Fin 8) :
    fFactor (pattern r s w t) = (if t = 0 ∨ t = r then -3 else 1) ∧
    eFactor (pattern r s w t) = (if t = 0 ∨ t = r then 1 else if t = s ∨ t = w then 5 else -3) := by
  unfold pattern
  split_ifs <;> exact ⟨rfl,rfl⟩

theorem bothT {r s w : Fin 8} (sh : Binary73.F2E2.Shape r s w) (b : Fin 256) :
    s ≠ w ∧ ∀ t : Fin 8, t = s ∨ t = w →
      pattern r s w t = .T ∧ signsE r s w b t = 5 * maskSigns b t := by
  have strong : s ≠ w ∧ ¬ (s = 0 ∨ s = r) ∧ ¬ (w = 0 ∨ w = r) := by
    rcases sh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  refine ⟨strong.1, ?_⟩
  intro t ht
  have weak : ¬ (t = 0 ∨ t = r) := by
    rcases ht with rfl|rfl
    · exact strong.2.1
    · exact strong.2.2
  constructor
  · rw [pattern,if_neg weak,if_pos ht]
  · rw [signsE,if_neg weak,if_pos ht]

structure Joint (r s w : Fin 8) (a b c : Fin 256) (x : Rows) (pickCol : Picks) : Prop where
  first : Binary73.F2E2.packed a (x 0) ∈ Binary73.F2E2.fList r
  second : b ∈ masksBC
  bounded : ∀ i, (x 1).counts i ≤ smallSize i
  decoded : F3EPairs93.decode (x 1).counts (signsE r s w b) = some (x 1).values
  third : c ∈ masksBC
  ordinaryRows : ∀ t ∈ ordinaryZ, x t ∈ ordinaryPool (maskAt a b c t)
  columns : ∀ t, Agrees pickCol t (x t)

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}
variable {fam : Family pos ch} {idx : Fin 8 ≃ Fin 8} {G : Word 4 ≃ᵃ[F] Word 4}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {σ : D U pos.Q →ₗ[F] Word 4}


theorem distinguished (p : Parent C U) (fam : Family pos ch) (st : Binary73.F2E1.Stable ch G)
    (dual : ∀ t, DualMatch G t (idx t)) (inK : ∀ z, σ z ∈ oldK ch)
    {r s w : Fin 8} (tags : ∀ t, fam.tag (idx t) = pattern r s w t)
    (ma : rowMask fam idx σ (fDir pos) ∈ masksBC) :
    (rowMask fam idx σ (fDir pos), List.ofFn (physicalCount ch G σ (fDir pos)), List.ofFn (readNat ch G σ (fDir pos))) ∈ Binary73.F2E2.fList r ∧
    F3EPairs93.decode (physicalCount ch G σ (eDir pos)) (signsE r s w (rowMask fam idx σ (eDir pos))) =
      some (List.ofFn (readNat ch G σ (eDir pos))) := by
  have nz : pos.e ≠ 0 := by
    intro eq
    have h := pos.eight
    rw [eq] at h
    simp [outer] at h
  have sf : signal fam idx σ (fDir pos) = Binary73.F2E1.signsF r (rowMask fam idx σ (fDir pos)) := by
    funext t
    rw [signal,factor,if_pos (show (fDir pos).val = pos.f from rfl),tags t,
      (factors r s w t).1,Binary73.F2E1.signsF,maskSigns,decode_row_bit]
  have se : signal fam idx σ (eDir pos) = signsE r s w (rowMask fam idx σ (eDir pos)) := by
    funext t
    rw [signal,factor,if_neg (show (eDir pos).val ≠ pos.f from pos.ne),
      if_pos (show (eDir pos).val = pos.e from rfl),tags t,(factors r s w t).2,
      signsE,maskSigns,decode_row_bit]
  have a := Binary73.F2E1.observed p fam dual σ (fDir pos) pos.fn
  have b := Binary73.F2E1.observed p fam dual σ (eDir pos) nz
  rw [sf] at a
  rw [se] at b
  have fm : (∑ j, (readNat ch G σ (fDir pos) j : ℤ)) = 8 := by
    have h := read_total p fam G σ (fDir pos) pos.fn
    rw [targetMass,if_pos (show (fDir pos).val = pos.f from rfl)] at h
    exact h
  have em : (∑ j, (readNat ch G σ (eDir pos) j : ℤ)) = 20 := by
    have h := read_total p fam G σ (eDir pos) nz
    rw [targetMass,if_neg (show (eDir pos).val ≠ pos.f from pos.ne),
      if_pos (show (eDir pos).val = pos.e from rfl)] at h
    exact h
  have fc := Binary73.F2E1.stable_physical_counts (pos := pos) p st inK (fDir pos) pos.fn
  rw [alphaSign,if_pos (show (fDir pos).val = pos.f from rfl)] at fc
  have ec := Binary73.F2E1.stable_physical_nFour (pos := pos) p st inK (eDir pos) nz
  rw [alphaSign,if_neg (show (eDir pos).val ≠ pos.f from pos.ne)] at ec
  exact ⟨Binary73.F2E2.signatures_mem (S := Binary73.F2E1.signsF r) ma (by exact_mod_cast fm) a fc,
    decode_exact (pair_spectrum _ _ em ec) (invert_exact b)⟩

/-- The position, chart, seven physical rows and column choices are kept.
    This theorem imports no table of candidate signatures for the leaf. -/
theorem coverage242 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) (leaf : AtLeaf pos 2 4 2) :
    ∃ (ch : Chart C U) (fam : Family pos ch) (r s w : Fin 8)
      (G : Word 4 ≃ᵃ[F] Word 4) (idx : Fin 8 ≃ Fin 8)
      (b : Word 3 ≃ₗ[F] D U pos.Q) (σ : D U pos.Q →ₗ[F] Word 4) (picks : Picks),
      Binary73.F2E2.Shape r s w ∧ Binary73.F2E1.Stable ch G ∧ (∀ t, DualMatch G t (idx t)) ∧
      (∀ t, fam.tag (idx t) = pattern r s w t) ∧
      b (bits 1) = fDir pos ∧ b (bits 2) = eDir pos ∧ (∀ z, σ z ∈ oldK ch) ∧
      Joint r s w (rowMask fam idx σ (fDir pos)) (rowMask fam idx σ (eDir pos))
        (rowMask fam idx σ (b (bits 4))) (Binary73.F2E1.realRows (pos := pos) ch G b σ) picks := by
  obtain ⟨ch,fam,two,_,twoT⟩ := leaf
  have p := (cell_iff.mp cell).1
  obtain ⟨r,s,w,G,idx,shape,st,dual,tags⟩ := charts p fam two twoT
  obtain ⟨_,b,bf,be⟩ := direction_basis cell pos
  obtain ⟨σ,sk,ma,mb,mc⟩ := Binary73.F2E1.gauge_three p fam st bf be dual
  obtain ⟨picks,hp⟩ := Binary73.F2E1.picks_exist heavy cell pos st b σ
  obtain ⟨hf,he⟩ := distinguished p fam st dual sk tags ma
  refine ⟨ch,fam,r,s,w,G,idx,b,σ,picks,shape,st,dual,tags,bf,be,sk,⟨?_,mb,?_,?_,mc,
    Binary73.F2E1.five_pools p fam st dual sk bf be,hp⟩⟩
  · change (rowMask fam idx σ (fDir pos), List.ofFn (physicalCount ch G σ (b (bits 1))), List.ofFn (readNat ch G σ (b (bits 1)))) ∈ Binary73.F2E2.fList r
    rw [bf]
    exact hf
  · intro i
    exact (Binary73.F2E1.stable_count_bounds (pos := pos) p st σ (b (bits 2)) i).2
  · change F3EPairs93.decode (physicalCount ch G σ (b (bits 2)))
        (signsE r s w (rowMask fam idx σ (eDir pos))) =
        some (List.ofFn (readNat ch G σ (b (bits 2))))
    rw [be]
    exact he



#check bothT
#check factors
#check distinguished
#check coverage242
#print axioms bothT
#print axioms factors
#print axioms distinguished
#print axioms coverage242

end
end Binary73.F2E4
