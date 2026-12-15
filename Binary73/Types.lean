import Binary58.Characters
import BinaryD26.Shortening

namespace Binary73
open BinaryBasics CodeArithmetic Binary58
open scoped BigOperators

def EvenCode {n : ℕ} (C : BinaryCode n) : Prop := ∀ x : C, 2 ∣ wt x.val
def Projective {n : ℕ} (C : BinaryCode n) : Prop := full C ∧ Function.Injective (column C)

def Heavy71 : Prop := ∀ D : BinaryCode 71, rank D = 7 → EvenCode D →
  Projective D → HasMinDistanceAtLeast D 34 → (∃ z : D, wt z.val = 34) →
  ∃ c : D, 62 ≤ wt c.val

def bits {k : ℕ} (a : ℕ) : Word k := fun i => if a.testBit i.val then 1 else 0
def pack8 (x : Word 8) : ℕ := ∑ i, (x i).val * 2^i.val
private theorem pack_bits : ∀ a : Fin 256, pack8 (bits a.val) = a.val := by decide +kernel
noncomputable def cube : Fin 256 ≃ Word 8 := Equiv.ofBijective (fun a : Fin 256 => bits a.val)
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
    intro a b h
    exact Fin.ext ((pack_bits a).symm.trans ((congrArg pack8 h).trans (pack_bits b))), by
    simp [Word, F, ZMod.card]⟩)

abbrev Encoder := Word 8 →ₗ[F] Word 73

-- Flag basis in order 4,8,2,1; the resulting four-space consists of labels 0..15.
def flagMask : Fin 4 → Nat := ![4,12,14,15]
def inFlag (g : Encoder) (r : Fin 4) (j : Fin 73) : Bool :=
  (List.range 4).any fun i => (flagMask r).testBit i && decide (g (bits (2^i)) j ≠ 0)
def flagSize (g : Encoder) (r : Fin 4) := (List.finRange 73).countP (inFlag g r)
noncomputable def outerWeight (g : Encoder) (a : Fin 256) :=
  (List.finRange 73).countP fun j => !(inFlag g 3 j) && decide (g (cube a) j ≠ 0)
noncomputable def weights (g : Encoder) (a : Fin 256) := wt (g (cube a))
def countW (w : Fin 256 → Nat) (m : Nat) :=
  (List.finRange 16).countP fun u => w (u.castLE (by decide)) == m
def deltaW (w : Fin 256 → Nat) := (List.finRange 256).countP fun a => w a % 4 == 0
-- Overlap parity from weights. For the actual encoder, XOR is addition of messages.
def polBit (w : Fin 256 → Nat) (a b : Fin 256) : Bool :=
  ((w a + w b - w (a ^^^ b)) / 2) % 2 == 1
def radicalLabels (w : Fin 256 → Nat) : List (Fin 256) :=
  ((List.finRange 16).map (Fin.castLE (show 16 ≤ 256 by decide))).filter fun k =>
    (List.finRange 16).all fun u => !(polBit w k (u.castLE (by decide)))
def sOne (w : Fin 256 → Nat) : Prop :=
  (((List.finRange 256).map fun a => (radicalLabels w).map (polBit w a)).eraseDups).length = 2

structure CellAt (g : Encoder) (d : Nat) : Prop where
  injective : Function.Injective g
  even : ∀ a, 2 ∣ weights g a
  flag : ∀ i, flagSize g i = (![34,51,60,65] : Fin 4 → Nat) i
  typeA : countW (weights g) 34 = 12 ∧ countW (weights g) 36 = 2 ∧ countW (weights g) 40 = 1
  outside : ∀ a, outerWeight g a ≠ 3
  delta : deltaW (weights g) = 144
  s : sOne (weights g)
  distance : HasMinDistanceAtLeast g.range d

def CellS1Statement := ∀ g : Encoder, CellAt g 34 → False

theorem cube_xor : ∀ a b : Fin 256, cube (a ^^^ b) = cube a + cube b := by
  intro a b
  funext i
  change (if (a ^^^ b).val.testBit i.val then (1:F) else 0) =
    (if a.val.testBit i.val then 1 else 0) + (if b.val.testBit i.val then 1 else 0)
  rw [Fin.xor_val_of_two_pow (w:=8), Nat.testBit_xor]
  cases a.val.testBit i.val <;> cases b.val.testBit i.val <;> decide

end Binary73
