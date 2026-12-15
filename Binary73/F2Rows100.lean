import Binary73.F2Spectral100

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

/- Finite signatures of the two distinguished rows. A signature carries
   its own mask and all seven counts. No weight ceiling is imposed. -/
abbrev Sig := Fin 256 × List ℕ

def signsF (r : Fin 8) (a : Fin 256) (t : Fin 8) : ℤ :=
  (if t = 0 ∨ t = r then -3 else 1) * maskSigns a t

def signsE (r s : Fin 8) (b : Fin 256) (t : Fin 8) : ℤ :=
  (if t = 0 ∨ t = r then 1 else if t = s then -3 else 5) * maskSigns b t

theorem factors (r s t : Fin 8) :
    fFactor (pattern r s t) = (if t = 0 ∨ t = r then -3 else 1) ∧
    eFactor (pattern r s t) = (if t = 0 ∨ t = r then 1 else if t = s then -3 else 5) := by
  unfold pattern
  split_ifs <;> exact ⟨rfl,rfl⟩

def countsAt (total : ℕ) (a : ℤ) (S : Fin 8 → ℤ) : List (List ℕ) :=
  match invertDiff S with
  | none => []
  | some d =>
    if l1 d ≤ total ∧ (total - l1 d) % 2 = 0 then
      (unitLists ((total - l1 d) / 2)).filterMap fun xs => smallCounts (assemble d xs) a
    else []

def signatures (total : ℕ) (a : ℤ) (S : Fin 256 → Fin 8 → ℤ) : List Sig :=
  masksBC.flatMap fun b => (countsAt total a (S b)).map fun ns => (b,ns)

def fList (r : Fin 8) := signatures 8 1 (signsF r)
def eList (r s : Fin 8) := signatures 20 (-1) (signsE r s)

theorem signatures_mem {k : Label → ℕ} {total : ℕ} {a : ℤ}
    {b : Fin 256} {n : Fin 7 → ℕ} {S : Fin 256 → Fin 8 → ℤ}
    (mask : b ∈ masksBC) (mass : (∑ j, k j) = total) (odd : HasOdd k (S b))
    (counts : smallCounts k a = some (List.ofFn n)) :
    (b,List.ofFn n) ∈ signatures total a S := by
  have bal := (pair_mass k).trans mass
  have ok : l1 (difference k) ≤ total ∧ (total - l1 (difference k)) % 2 = 0 := by omega
  have rem : (∑ x, extra k x) = (total - l1 (difference k)) / 2 := by omega
  have len := (units_length k).trans rem
  refine List.mem_flatMap.mpr ⟨b,mask,List.mem_map.mpr ⟨List.ofFn n,?_,rfl⟩⟩
  simp only [countsAt,invert_exact odd,if_pos ok]
  refine List.mem_filterMap.mpr ⟨unitsOf k,?_,?_⟩
  · rw [← len]
    exact units_mem k
  · rw [assemble_exact]
    exact counts

/-- One fixed profile for each block, simultaneous in all seven directions.
    The actual ordinary rows retain both the 16 entries and their counts. -/
structure Joint (r s : Fin 8) (a b c : Fin 256) (x : Rows) (pickCol : Picks) : Prop where
  first : (a,List.ofFn (x 0).counts) ∈ fList r
  second : (b,List.ofFn (x 1).counts) ∈ eList r s
  third : c ∈ masksBC
  ordinaryRows : ∀ t ∈ ordinaryZ, x t ∈ ordinaryPool (maskAt a b c t)
  columns : ∀ t, Agrees pickCol t (x t)

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}
variable {fam : Family pos ch} {idx : Fin 8 ≃ Fin 8} {G : Word 4 ≃ᵃ[F] Word 4}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {σ : D U pos.Q →ₗ[F] Word 4}


def realRows {pos : Position C U} (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4) (bD : Word 3 ≃ₗ[F] D U pos.Q)
    (σ : D U pos.Q →ₗ[F] Word 4) (t : Fin 7) : RowData :=
  ⟨physicalCount ch G σ (bD (bits t.succ.val)),List.ofFn (readNat ch G σ (bD (bits t.succ.val)))⟩

theorem picks_exist (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) (st : Stable ch G) (b : Word 3 ≃ₗ[F] D U pos.Q)
    (shift : D U pos.Q →ₗ[F] Word 4) :
    ∃ picks : Picks, ∀ t, Agrees picks t (realRows (pos := pos) ch G b shift t) := by
  have p := (cell_iff.mp cell).1
  have inj := column_injective heavy p pos
  obtain ⟨y,spans⟩ := complement_direction cell pos
  have atI (i : Fin 7) : ∃ r : Slot i, ∀ t : Fin 7,
      r ∈ matchRegion (smallSize i) t (physicalCount ch G shift (b (bits t.succ.val)) i) := by
    have sz := stable_sites_card p st i
    let xs := pointList ch G b shift i sz
    have mult2 (q : Fin 8) : xs.count q ≤ 2 :=
      ordered_multiplicity inj pos ch G b shift i
        ((sitesOf ch G i).equivFinOfCardEq sz) y spans q
    have mem : profileOf xs ∈ typeOptions (smallSize i) :=
      typeOptions_mem (pointList_length ch G b shift i sz) mult2
    obtain ⟨r,_,hr⟩ := match_witness mem
    refine ⟨r,fun t => ?_⟩
    have eq : profileOf xs t = physicalCount ch G shift (b (bits t.succ.val)) i :=
      (profileOf_apply xs t).trans (pointList_reads ch G b shift i sz t.succ)
    rw [← eq]
    exact hr t
  choose picks good using atI
  exact ⟨picks,fun t i => good i t⟩

theorem observed (p : Parent C U) (fam : Family pos ch) (dual : ∀ t, DualMatch G t (idx t))
    (σ : D U pos.Q →ₗ[F] Word 4) (z : D U pos.Q) (nz : z.val ≠ 0) :
    HasOdd (readNat ch G σ z) (signal fam idx σ z) := by
  intro t
  change hat (readRow ch G σ z) (oddLabel t) = -2 * signal fam idx σ z t
  rw [read_odd p fam G idx σ z nz t (dual t) (sign_table p fam (idx t)), signal, mul_assoc]

theorem distinguished (p : Parent C U) (fam : Family pos ch) (st : Stable ch G)
    (dual : ∀ t, DualMatch G t (idx t)) (inK : ∀ z, σ z ∈ oldK ch)
    {r s : Fin 8} (tags : ∀ t, fam.tag (idx t) = pattern r s t)
    (ma : rowMask fam idx σ (fDir pos) ∈ masksBC)
    (mb : rowMask fam idx σ (eDir pos) ∈ masksBC) :
    (rowMask fam idx σ (fDir pos), List.ofFn (physicalCount ch G σ (fDir pos))) ∈ fList r ∧
    (rowMask fam idx σ (eDir pos), List.ofFn (physicalCount ch G σ (eDir pos))) ∈ eList r s := by
  have nz : pos.e ≠ 0 := by
    intro eq
    have h := pos.eight
    rw [eq] at h
    simp [outer] at h
  have sf : signal fam idx σ (fDir pos) = signsF r (rowMask fam idx σ (fDir pos)) := by
    funext t
    rw [signal,factor,if_pos (show (fDir pos).val = pos.f from rfl),tags t,
      (factors r s t).1,signsF,maskSigns,decode_row_bit]
  have se : signal fam idx σ (eDir pos) = signsE r s (rowMask fam idx σ (eDir pos)) := by
    funext t
    rw [signal,factor,if_neg (show (eDir pos).val ≠ pos.f from pos.ne),
      if_pos (show (eDir pos).val = pos.e from rfl),tags t,(factors r s t).2,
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
    signatures_mem (S := signsE r s) mb (by exact_mod_cast em) b ec⟩

#check factors
#check signatures_mem
#check picks_exist
#check observed
#check distinguished
#print axioms factors
#print axioms signatures_mem
#print axioms picks_exist
#print axioms observed
#print axioms distinguished

end
end Binary73.F2E1
