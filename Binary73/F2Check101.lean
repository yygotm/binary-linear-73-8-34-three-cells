import Binary73.F2Rows101
import Binary73.F2Check100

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

open F2E1 (baseBits allBits missing has_bit)

/- These eight records are an intermediate overestimate. The final check
   still requires one simultaneous choice per ordinary direction. -/
abbrev Key := Line × Line × Fin 256
def lineF : Line := (60,[4,3,3,3,3,2,2],[3,1,0,0,2,0,0,0,2,0,0,0,0,0,0,0])
def lineB0 : Line := (0,[2,2,2,2,2,0,4],[0,4,1,1,2,0,0,4,2,0,4,0,0,2,0,0])
def lineB60 : Line := (60,[2,1,1,1,1,0,4],[0,2,1,1,2,0,4,0,2,0,0,4,0,4,0,0])
def survivors : List Key := [
  (lineF,lineB0,0), (lineF,lineB0,60), (lineF,lineB0,204), (lineF,lineB0,240),
  (lineF,lineB60,0), (lineF,lineB60,60), (lineF,lineB60,204), (lineF,lineB60,240)]

def compareRows (nf ne : Fin 7 → ℕ) (f e : Line) : Bool :=
  missing (baseBits nf ne f.1 e.1) || masksBC.all fun c =>
    missing (allBits nf ne f.1 e.1 c) || decide ((f,e,c) ∈ survivors)

def screen (f e : Line) : Bool :=
  match decodeSeven f.2.1, decodeSeven e.2.1 with
  | some nf, some ne => compareRows nf ne f e
  | _, _ => false

def groupOK (es fs : List Line) : Bool :=
  fs.all fun f => es.all (screen f)

def Checked (r s h : Fin 8) : Prop :=
  ∀ f ∈ fList r, ∀ e ∈ eList r s h, screen f e = true

variable {r s h : Fin 8} {a b c : Fin 256} {x : Rows} {picks : Picks}

theorem shared_bit (data : Joint r s h a b c x picks) (i : Fin 7) :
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

def readKey (a b c : Fin 256) (x : Rows) : Key := (packed a (x 0),packed b (x 1),c)

theorem listed (data : Joint r s h a b c x picks) (ok : Checked r s h) :
    readKey a b c x ∈ survivors := by
  have pass := ok _ data.first _ data.second
  simp only [screen,packed,decode_ofFn] at pass
  have cmp : compareRows (x 0).counts (x 1).counts (packed a (x 0)) (packed b (x 1)) = true := pass
  unfold compareRows at cmp
  have start : missing (baseBits (x 0).counts (x 1).counts a b) ≠ true :=
    has_bit picks (fun i => (shared_bit data i).1)
  have cols : missing (allBits (x 0).counts (x 1).counts a b c) ≠ true :=
    has_bit picks (fun i => (shared_bit data i).2)
  have allC := (Bool.or_eq_true_iff.mp cmp).resolve_left start
  have step := List.all_eq_true.mp allC c data.third
  exact of_decide_eq_true ((Bool.or_eq_true_iff.mp step).resolve_left cols)

theorem assemble_groups {r s h : Fin 8} {fs : List (List Line)} {es : List Line}
    (hf : fList r = fs.flatten) (he : eList r s h = es)
    (good : ∀ chunk ∈ fs, groupOK es chunk = true) : Checked r s h := by
  unfold groupOK at good
  intro f h1 e h2
  rw [hf] at h1
  rw [he] at h2
  obtain ⟨chunk,mem,inside⟩ := List.mem_flatten.mp h1
  exact List.all_eq_true.mp (List.all_eq_true.mp (good chunk mem) f inside) e h2


#check shared_bit
#check listed
#check assemble_groups
#print axioms shared_bit
#print axioms listed
#print axioms assemble_groups

end Binary73.F2E2
