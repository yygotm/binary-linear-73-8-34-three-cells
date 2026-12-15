import Binary73.F2Chart102
import Binary73.F2Frame101
import Binary73.Profile52

namespace Binary73.F2E3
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

open F2E2 (Line packed fList signatures signatures_mem Setup makeFrame)
open F2E1 (Stable gauge_three signsF observed stable_physical_counts realRows picks_exist five_pools)

def signsE (r s h w : Fin 8) (b : Fin 256) (t : Fin 8) : ℤ :=
  (if t = 0 ∨ t = r then 1 else if t = s ∨ t = h ∨ t = w then -3 else 5) * maskSigns b t

theorem factors (r s h w t : Fin 8) :
    fFactor (pattern r s h w t) = (if t = 0 ∨ t = r then -3 else 1) ∧
    eFactor (pattern r s h w t) = (if t = 0 ∨ t = r then 1 else if t = s ∨ t = h ∨ t = w then -3 else 5) := by
  unfold pattern
  split_ifs <;> exact ⟨rfl,rfl⟩

def passes (l : Line) : Bool :=
  (List.finRange 16).all fun i => decide (F4T1.weightAt 2 l.2.2 i ≤ 58)

def eList (r s h w : Fin 8) := (signatures 20 (-1) (signsE r s h w)).filter passes

structure Joint (r s h w : Fin 8) (a b c : Fin 256) (x : Rows) (pickCol : Picks) : Prop where
  first : packed a (x 0) ∈ fList r
  second : packed b (x 1) ∈ eList r s h w
  third : c ∈ masksBC
  ordinaryRows : ∀ t ∈ ordinaryZ, x t ∈ ordinaryPool (maskAt a b c t)
  columns : ∀ t, Agrees pickCol t (x t)

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}
variable {fam : Family pos ch} {idx : Fin 8 ≃ Fin 8} {G : Word 4 ≃ᵃ[F] Word 4}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {σ : D U pos.Q →ₗ[F] Word 4}


theorem distinguished (p : Parent C U) (fam : Family pos ch) (st : Stable ch G)
    (dual : ∀ t, DualMatch G t (idx t)) (inK : ∀ z, σ z ∈ oldK ch)
    {r s h w : Fin 8} (tags : ∀ t, fam.tag (idx t) = pattern r s h w t)
    (ma : rowMask fam idx σ (fDir pos) ∈ masksBC)
    (mb : rowMask fam idx σ (eDir pos) ∈ masksBC) :
    (rowMask fam idx σ (fDir pos), List.ofFn (physicalCount ch G σ (fDir pos)), List.ofFn (readNat ch G σ (fDir pos))) ∈ fList r ∧
    (rowMask fam idx σ (eDir pos), List.ofFn (physicalCount ch G σ (eDir pos)), List.ofFn (readNat ch G σ (eDir pos))) ∈ signatures 20 (-1) (signsE r s h w) := by
  have nz : pos.e ≠ 0 := by
    intro eq
    have h := pos.eight
    rw [eq] at h
    simp [outer] at h
  have sf : signal fam idx σ (fDir pos) = signsF r (rowMask fam idx σ (fDir pos)) := by
    funext t
    rw [signal,factor,if_pos (show (fDir pos).val = pos.f from rfl),tags t,
      (factors r s h w t).1,signsF,maskSigns,decode_row_bit]
  have se : signal fam idx σ (eDir pos) = signsE r s h w (rowMask fam idx σ (eDir pos)) := by
    funext t
    rw [signal,factor,if_neg (show (eDir pos).val ≠ pos.f from pos.ne),
      if_pos (show (eDir pos).val = pos.e from rfl),tags t,(factors r s h w t).2,
      signsE,maskSigns,decode_row_bit]
  have a := observed p fam dual σ (fDir pos) pos.fn
  have b := observed p fam dual σ (eDir pos) nz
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
  have fc := stable_physical_counts (pos := pos) p st inK (fDir pos) pos.fn
  have ec := stable_physical_counts (pos := pos) p st inK (eDir pos) nz
  rw [alphaSign,if_pos (show (fDir pos).val = pos.f from rfl)] at fc
  rw [alphaSign,if_neg (show (eDir pos).val ≠ pos.f from pos.ne)] at ec
  exact ⟨signatures_mem (S := signsF r) ma (by exact_mod_cast fm) a fc,
    signatures_mem (S := signsE r s h w) mb (by exact_mod_cast em) b ec⟩

/-- The position, chart, seven physical rows and column choices are kept.
    This theorem imports no table of candidate signatures for the leaf. -/
theorem coverage233 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) (leaf : AtLeaf pos 2 3 3) :
    ∃ (ch : Chart C U) (fam : Family pos ch) (r s h w : Fin 8)
      (G : Word 4 ≃ᵃ[F] Word 4) (idx : Fin 8 ≃ Fin 8)
      (b : Word 3 ≃ₗ[F] D U pos.Q) (σ : D U pos.Q →ₗ[F] Word 4) (picks : Picks),
      Shape r s h w ∧ Stable ch G ∧ (∀ t, DualMatch G t (idx t)) ∧
      (∀ t, fam.tag (idx t) = pattern r s h w t) ∧
      b (bits 1) = fDir pos ∧ b (bits 2) = eDir pos ∧ (∀ z, σ z ∈ oldK ch) ∧
      Joint r s h w (rowMask fam idx σ (fDir pos)) (rowMask fam idx σ (eDir pos))
        (rowMask fam idx σ (b (bits 4))) (realRows (pos := pos) ch G b σ) picks := by
  obtain ⟨ch,fam,two,three,_⟩ := leaf
  have p := (cell_iff.mp cell).1
  obtain ⟨r,s,h,w,G,idx,shape,st,dual,tags⟩ := charts p fam two three
  obtain ⟨_,b,bf,be⟩ := direction_basis cell pos
  obtain ⟨σ,sk,ma,mb,mc⟩ := gauge_three p fam st bf be dual
  obtain ⟨picks,hp⟩ := picks_exist heavy cell pos st b σ
  obtain ⟨hf,he⟩ := distinguished p fam st dual sk tags ma mb
  have data : Setup pos ch G b σ := ⟨st,bf,be,sk⟩
  let W := makeFrame p data
  have cap : passes (packed (rowMask fam idx σ (eDir pos))
      (realRows (pos := pos) ch G b σ 1)) = true := by
    apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    have hwt : (wt (W.word (2,i)).val : ℤ) ≤ 58 := by
      exact_mod_cast Coincident52.weight_cap heavy p (full_parent p pos.e pos.eight) (W.word (2,i))
    rw [W.readW] at hwt
    exact hwt
  refine ⟨ch,fam,r,s,h,w,G,idx,b,σ,picks,shape,st,dual,tags,bf,be,sk,⟨?_,?_,mc,
    five_pools p fam st dual sk bf be,hp⟩⟩
  · change (rowMask fam idx σ (fDir pos), List.ofFn (physicalCount ch G σ (b (bits 1))), List.ofFn (readNat ch G σ (b (bits 1)))) ∈ fList r
    rw [bf]
    exact hf
  · refine List.mem_filter.mpr ⟨?_,cap⟩
    change (rowMask fam idx σ (eDir pos), List.ofFn (physicalCount ch G σ (b (bits 2))), List.ofFn (readNat ch G σ (b (bits 2)))) ∈ signatures 20 (-1) (signsE r s h w)
    rw [be]
    exact he



#check factors
#check distinguished
#check coverage233
#print axioms factors
#print axioms distinguished
#print axioms coverage233

end
end Binary73.F2E3
