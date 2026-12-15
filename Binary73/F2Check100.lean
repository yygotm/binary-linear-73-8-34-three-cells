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

/- Intersections are over ONE candidate number per physical small block.
   Different directions may use relaxed count projections, which only
   enlarges the set being tested. -/

def baseBits (nf ne : Fin 7 → ℕ) (a b : Fin 256) (i : Fin 7) : ℕ :=
  bucket i 0 (nf i) &&& bucket i 1 (ne i) &&& dirBits i 2 (a ^^^ b)

def allBits (nf ne : Fin 7 → ℕ) (a b c : Fin 256) (i : Fin 7) : ℕ :=
  baseBits nf ne a b i &&& dirBits i 3 c &&& dirBits i 4 (a ^^^ c) &&&
    dirBits i 5 (b ^^^ c) &&& dirBits i 6 ((a ^^^ b) ^^^ c)

def missing (v : Fin 7 → ℕ) : Bool :=
  (List.finRange 7).any fun i => decide (v i = 0)

def compareRows (nf ne : Fin 7 → ℕ) (a b : Fin 256) : Bool :=
  missing (baseBits nf ne a b) || masksBC.all fun c => missing (allBits nf ne a b c)

def conflict (f e : Sig) : Bool :=
  match decodeSeven f.2, decodeSeven e.2 with
  | some nf, some ne => compareRows nf ne f.1 e.1
  | _, _ => false

def groupOK (es fs : List Sig) : Bool :=
  fs.all fun f => es.all (conflict f)

def Cleared (r s : Fin 8) : Prop :=
  ∀ f ∈ fList r, ∀ e ∈ eList r s, conflict f e = true

variable {r s : Fin 8} {a b c : Fin 256} {x : Rows} {picks : Picks}

theorem shared_bit (data : Joint r s a b c x picks) (i : Fin 7) :
    (baseBits (x 0).counts (x 1).counts a b i).testBit (picks i).val = true ∧
    (allBits (x 0).counts (x 1).counts a b c i).testBit (picks i).val = true := by
  have here (t : Fin 7) := (mem_matchRegion (smallSize i) t ((x t).counts i) (picks i)).mp
    (data.columns t i)
  have fbit := bucket_hit i 0 _ (picks i) (here 0)
  have ebit := bucket_hit i 1 _ (picks i) (here 1)
  have hit (t : Fin 7) (ht : t ∈ ordinaryZ) :
      (dirBits i t (maskAt a b c t)).testBit (picks i).val = true :=
    dir_hit i t _ (picks i) (data.ordinaryRows t ht) (here t)
  have h2 := hit 2 (by decide)
  have h3 := hit 3 (by decide)
  have h4 := hit 4 (by decide)
  have h5 := hit 5 (by decide)
  have h6 := hit 6 (by decide)
  change (dirBits i 2 (a ^^^ b)).testBit (picks i).val = true at h2
  change (dirBits i 3 c).testBit (picks i).val = true at h3
  change (dirBits i 4 (a ^^^ c)).testBit (picks i).val = true at h4
  change (dirBits i 5 (b ^^^ c)).testBit (picks i).val = true at h5
  change (dirBits i 6 ((a ^^^ b) ^^^ c)).testBit (picks i).val = true at h6
  simp [baseBits,allBits,Nat.testBit_and,fbit,ebit,h2,h3,h4,h5,h6]

theorem has_bit {v : Fin 7 → ℕ} (r : Picks)
    (h : ∀ i, (v i).testBit (r i).val = true) : missing v ≠ true := by
  intro eq
  unfold missing at eq
  obtain ⟨i,_,bad⟩ := List.any_eq_true.mp eq
  have bit := h i
  rw [of_decide_eq_true bad] at bit
  simp at bit

theorem conflict_sound (data : Joint r s a b c x picks) (ok : Cleared r s) : False := by
  have h := ok _ data.first _ data.second
  simp only [conflict,decode_ofFn] at h
  have bad : compareRows (x 0).counts (x 1).counts a b = true := h
  unfold compareRows at bad
  have start : missing (baseBits (x 0).counts (x 1).counts a b) ≠ true :=
    has_bit picks (fun i => (shared_bit data i).1)
  have last := (Bool.or_eq_true_iff.mp bad).resolve_left start
  exact has_bit (v := allBits (x 0).counts (x 1).counts a b c) picks (fun i => (shared_bit data i).2) (List.all_eq_true.mp last c data.third)

theorem assemble_groups {r s : Fin 8} {fs : List (List Sig)} {es : List Sig}
    (hf : fList r = fs.flatten) (he : eList r s = es)
    (h : ∀ chunk ∈ fs, groupOK es chunk = true) : Cleared r s := by
  unfold groupOK at h
  intro f h1 e h2
  rw [hf] at h1
  rw [he] at h2
  obtain ⟨chunk,mem,inside⟩ := List.mem_flatten.mp h1
  exact List.all_eq_true.mp (List.all_eq_true.mp (h chunk mem) f inside) e h2

#check shared_bit
#check has_bit
#check conflict_sound
#check assemble_groups
#print axioms shared_bit
#print axioms has_bit
#print axioms conflict_sound
#print axioms assemble_groups

end Binary73.F2E1
