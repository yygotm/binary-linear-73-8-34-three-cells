import Binary73.F2Chart101
import Binary73.F2Cover100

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

open F2E1 (Stable gauge_three signsF observed stable_physical_counts realRows picks_exist five_pools)

/- A row record keeps its mask, seven counts, and all sixteen entries.
   The same record is read again for the radical test. -/
abbrev Line := Fin 256 × List ℕ × List ℕ

def signsE (r s h : Fin 8) (b : Fin 256) (t : Fin 8) : ℤ :=
  (if t = 0 ∨ t = r then 1 else if t = s ∨ t = h then -3 else 5) * maskSigns b t

theorem factors (r s h t : Fin 8) :
    fFactor (pattern r s h t) = (if t = 0 ∨ t = r then -3 else 1) ∧
    eFactor (pattern r s h t) = (if t = 0 ∨ t = r then 1 else if t = s ∨ t = h then -3 else 5) := by
  unfold pattern
  split_ifs <;> exact ⟨rfl,rfl⟩

def rowsAt (total : ℕ) (a : ℤ) (b : Fin 256) (S : Fin 8 → ℤ) : List Line :=
  match invertDiff S with
  | none => []
  | some d =>
    if l1 d ≤ total ∧ (total - l1 d) % 2 = 0 then
      (unitLists ((total - l1 d) / 2)).filterMap fun xs =>
        let k := assemble d xs
        (smallCounts k a).map fun ns => (b,ns,List.ofFn k)
    else []

def signatures (total : ℕ) (a : ℤ) (S : Fin 256 → Fin 8 → ℤ) : List Line :=
  masksBC.flatMap fun b => rowsAt total a b (S b)

def fList (r : Fin 8) := signatures 8 1 (signsF r)
def eList (r s h : Fin 8) := signatures 20 (-1) (signsE r s h)

theorem signatures_mem {k : Label → ℕ} {total : ℕ} {a : ℤ}
    {b : Fin 256} {n : Fin 7 → ℕ} {S : Fin 256 → Fin 8 → ℤ}
    (mask : b ∈ masksBC) (mass : (∑ j, k j) = total) (odd : HasOdd k (S b))
    (counts : smallCounts k a = some (List.ofFn n)) :
    (b,List.ofFn n,List.ofFn k) ∈ signatures total a S := by
  have bal := (pair_mass k).trans mass
  have ok : l1 (difference k) ≤ total ∧ (total - l1 (difference k)) % 2 = 0 := by omega
  have rem : (∑ x, extra k x) = (total - l1 (difference k)) / 2 := by omega
  have len := (units_length k).trans rem
  refine List.mem_flatMap.mpr ⟨b,mask,?_⟩
  simp only [rowsAt,invert_exact odd,if_pos ok]
  refine List.mem_filterMap.mpr ⟨unitsOf k,?_,?_⟩
  · rw [← len]
    exact units_mem k
  · simp only [assemble_exact,counts] <;> rfl

def packed (a : Fin 256) (w : RowData) : Line := (a,List.ofFn w.counts,w.values)

structure Joint (r s h : Fin 8) (a b c : Fin 256) (x : Rows) (pickCol : Picks) : Prop where
  first : packed a (x 0) ∈ fList r
  second : packed b (x 1) ∈ eList r s h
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
    {r s h : Fin 8} (tags : ∀ t, fam.tag (idx t) = pattern r s h t)
    (ma : rowMask fam idx σ (fDir pos) ∈ masksBC)
    (mb : rowMask fam idx σ (eDir pos) ∈ masksBC) :
    (rowMask fam idx σ (fDir pos), List.ofFn (physicalCount ch G σ (fDir pos)), List.ofFn (readNat ch G σ (fDir pos))) ∈ fList r ∧
    (rowMask fam idx σ (eDir pos), List.ofFn (physicalCount ch G σ (eDir pos)), List.ofFn (readNat ch G σ (eDir pos))) ∈ eList r s h := by
  have nz : pos.e ≠ 0 := by
    intro eq
    have h := pos.eight
    rw [eq] at h
    simp [outer] at h
  have sf : signal fam idx σ (fDir pos) = signsF r (rowMask fam idx σ (fDir pos)) := by
    funext t
    rw [signal,factor,if_pos (show (fDir pos).val = pos.f from rfl),tags t,
      (factors r s h t).1,signsF,maskSigns,decode_row_bit]
  have se : signal fam idx σ (eDir pos) = signsE r s h (rowMask fam idx σ (eDir pos)) := by
    funext t
    rw [signal,factor,if_neg (show (eDir pos).val ≠ pos.f from pos.ne),
      if_pos (show (eDir pos).val = pos.e from rfl),tags t,(factors r s h t).2,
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
    signatures_mem (S := signsE r s h) mb (by exact_mod_cast em) b ec⟩

/-- The position, chart, seven physical rows and column choices are kept.
    This theorem imports no table of candidate signatures for the leaf. -/
theorem coverage224 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) (leaf : AtLeaf pos 2 2 4) :
    ∃ (ch : Chart C U) (fam : Family pos ch) (r s h : Fin 8)
      (G : Word 4 ≃ᵃ[F] Word 4) (idx : Fin 8 ≃ Fin 8)
      (b : Word 3 ≃ₗ[F] D U pos.Q) (σ : D U pos.Q →ₗ[F] Word 4) (picks : Picks),
      Shape r s h ∧ Stable ch G ∧ (∀ t, DualMatch G t (idx t)) ∧
      (∀ t, fam.tag (idx t) = pattern r s h t) ∧
      b (bits 1) = fDir pos ∧ b (bits 2) = eDir pos ∧ (∀ z, σ z ∈ oldK ch) ∧
      Joint r s h (rowMask fam idx σ (fDir pos)) (rowMask fam idx σ (eDir pos))
        (rowMask fam idx σ (b (bits 4))) (realRows (pos := pos) ch G b σ) picks := by
  obtain ⟨ch,fam,two,etwo,_⟩ := leaf
  have p := (cell_iff.mp cell).1
  obtain ⟨r,s,h,G,idx,shape,st,dual,tags⟩ := charts p fam two etwo
  obtain ⟨_,b,bf,be⟩ := direction_basis cell pos
  obtain ⟨σ,sk,ma,mb,mc⟩ := gauge_three p fam st bf be dual
  obtain ⟨picks,hp⟩ := picks_exist heavy cell pos st b σ
  obtain ⟨hf,he⟩ := distinguished p fam st dual sk tags ma mb
  refine ⟨ch,fam,r,s,h,G,idx,b,σ,picks,shape,st,dual,tags,bf,be,sk,⟨?_,?_,mc,
    five_pools p fam st dual sk bf be,hp⟩⟩
  · change (rowMask fam idx σ (fDir pos), List.ofFn (physicalCount ch G σ (b (bits 1))), List.ofFn (readNat ch G σ (b (bits 1)))) ∈ fList r
    rw [bf]
    exact hf
  · change (rowMask fam idx σ (eDir pos), List.ofFn (physicalCount ch G σ (b (bits 2))), List.ofFn (readNat ch G σ (b (bits 2)))) ∈ eList r s h
    rw [be]
    exact he


#check factors
#check signatures_mem
#check distinguished
#check coverage224
#print axioms factors
#print axioms signatures_mem
#print axioms distinguished
#print axioms coverage224

end
end Binary73.F2E2
