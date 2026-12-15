import Binary73.F2Rows103
import Binary73.F2KeysA103
import Binary73.F2KeysB103
import Binary73.F2KeysC103
import Binary73.F2KeysD103
import Binary73.F3Test93

namespace Binary73.F2E6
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

open F2E2 (Key Line fList packed readKey)
open F3T5 (domainBits emptySlot eVectors vector_kept)

def blocks : List (List Key) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,block33,block34,block35,block36,block37,block38,block39,block40]
def survivors : List Key := blocks.flatten

def checkTrial (r : Fin 8) (f : Line) (b c : Fin 256) (ns : Fin 7 → ℕ) : Bool :=
  match F3EPairs93.decode ns (signsE r b) with
  | none => true
  | some ke => decide ((f,(b,List.ofFn ns,ke),c) ∈ survivors)

def checkKey (r : Fin 8) (f : Line) (nf : Fin 7 → ℕ) (b c : Fin 256) : Bool :=
  let ds := domainBits nf (maskAt f.1 b c)
  emptySlot ds || (eVectors ds).all (checkTrial r f b c)

def screen (r : Fin 8) (f : Line) : Bool :=
  match decodeSeven f.2.1 with
  | none => false
  | some nf => masksBC.all fun b => masksBC.all (checkKey r f nf b)

def Checked (r : Fin 8) : Prop := ∀ f ∈ fList r, screen r f = true

set_option backward.isDefEq.respectTransparency true in
theorem trial_kept {r : Fin 8} {f : Line} {b c : Fin 256}
    {ns : Fin 7 → ℕ} {ke : List ℕ} (ok : checkTrial r f b c ns = true)
    (trial : F3EPairs93.decode ns (signsE r b) = some ke) :
    (f,(b,List.ofFn ns,ke),c) ∈ survivors := by
  unfold checkTrial at ok
  rw [trial] at ok
  exact of_decide_eq_true ok

theorem kept {r : Fin 8} {f : Line} {b c : Fin 256} {nf ns : Fin 7 → ℕ}
    (ok : screen r f = true) (readF : decodeSeven f.2.1 = some nf)
    (mb : b ∈ masksBC) (mc : c ∈ masksBC)
    (live : emptySlot (domainBits nf (maskAt f.1 b c)) ≠ true)
    (mem : ns ∈ eVectors (domainBits nf (maskAt f.1 b c))) :
    checkTrial r f b c ns = true := by
  have allB : (masksBC.all fun j => masksBC.all (checkKey r f nf j)) = true := by
    unfold screen at ok
    rw [readF] at ok
    exact ok
  have one := List.all_eq_true.mp (List.all_eq_true.mp allB b mb) c mc
  unfold checkKey at one
  have test := (Bool.or_eq_true_iff.mp one).resolve_left live
  exact List.all_eq_true.mp test ns mem

theorem listed {r : Fin 8} {a b c : Fin 256} {x : Rows} {picks : Picks}
    (data : Joint r a b c x picks) (ok : Checked r) :
    readKey a b c x ∈ survivors := by
  have pool (t : Fin 7) (ht : t ∈ ordinaryZ) : x t ∈ poolsFor (maskAt a b c) t := by
    rw [pool_at _ t ht]
    exact data.ordinaryRows t ht
  obtain ⟨live,mem⟩ := vector_kept x (maskAt a b c) picks data.columns pool data.bounded
  have pass := kept (f := packed a (x 0)) (nf := (x 0).counts) (ns := (x 1).counts)
    (ok _ data.first) (decode_ofFn _) data.second data.third live mem
  exact trial_kept pass data.decoded

theorem assemble_groups {r : Fin 8} {fs : List (List Line)}
    (hf : fList r = fs.flatten) (good : ∀ chunk ∈ fs, chunk.all (screen r) = true) :
    Checked r := by
  intro f h
  rw [hf] at h
  obtain ⟨chunk,mem,inside⟩ := List.mem_flatten.mp h
  exact List.all_eq_true.mp (good chunk mem) f inside

/-- Keep dense four-row checks in four separate kernel reductions. -/
theorem four (r : Fin 8) (fs : List Line)
    (a : (fs.take 1).all (screen r) = true)
    (b : ((fs.drop 1).take 1).all (screen r) = true)
    (c : ((fs.drop 2).take 1).all (screen r) = true)
    (d : (fs.drop 3).all (screen r) = true) :
    fs.all (screen r) = true := by
  have split (xs : List Line) (h : (xs.take 1).all (screen r) = true)
      (k : (xs.drop 1).all (screen r) = true) : xs.all (screen r) = true := by
    calc
      _ = (xs.take 1 ++ xs.drop 1).all (screen r) := by rw [List.take_append_drop]
      _ = true := by rw [List.all_append,h,k] <;> rfl
  apply split fs a
  apply split (fs.drop 1) b
  rw [List.drop_drop]
  apply split (fs.drop 2) c
  rw [List.drop_drop]
  exact d

#check four
#print axioms four
#check trial_kept
#check kept
#check listed
#check assemble_groups
#print axioms trial_kept
#print axioms kept
#print axioms listed
#print axioms assemble_groups

end Binary73.F2E6
