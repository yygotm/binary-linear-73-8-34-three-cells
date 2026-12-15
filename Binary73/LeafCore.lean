import Binary73.BitRows

namespace Binary73.Boundary
open BinaryBasics Binary58 CodeArithmetic
def radix := 2^73
structure Row where
  packed : Nat
  c : Nat
  w : Nat
  deriving DecidableEq

-- The low 73 bits encode generator row zero. The low bit of a is its coefficient.
def combine : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, p, a => (if a.testBit 0 then p % radix else 0) ^^^ combine n (p / radix) (a/2)

def carries (C : BinaryCode 73) : Nat → Nat → Prop
  | 0, _ => True
  | n+1, p => bits (p % radix) ∈ C ∧ carries C n (p / radix)

theorem combine_mem (C : BinaryCode 73) (n p a : Nat) (h : carries C n p) :
    bits (combine n p a) ∈ C := by
  induction n generalizing p a with
  | zero =>
    change (bits 0 : Word 73) ∈ C
    rw [show (bits 0 : Word 73) = 0 by funext i; simp [bits]]
    exact C.zero_mem
  | succ n ih =>
    rw [combine, bits_xor]
    apply C.add_mem _ (ih _ _ h.2)
    cases a.testBit 0
    · change (bits 0 : Word 73) ∈ C
      rw [show (bits 0 : Word 73) = 0 by funext i; simp [bits]]
      exact C.zero_mem
    · exact h.1

def ok (r : Row) : Bool :=
  decide (32 ≤ r.c ∧ r.c < 48 ∧ 0 < r.w ∧ r.w < 34) &&
    (countBits 73 (combine 7 r.packed r.c) == r.w)

theorem excludes (r : Row) (hr : ok r = true) (C : BinaryCode 73)
    (h : carries C 7 r.packed) (hd : HasMinDistanceAtLeast C 34) : False := by
  obtain ⟨⟨_,_,hp,hl⟩,eq⟩ := (show (32 ≤ r.c ∧ r.c < 48 ∧ 0 < r.w ∧ r.w < 34) ∧
      countBits 73 (combine 7 r.packed r.c) = r.w by simpa [ok] using hr)
  let b := combine 7 r.packed r.c
  have hw : wt (bits b : Word 73) = r.w := (countBits_spec 73 b).trans eq
  have ne : (bits b : Word 73) ≠ 0 := by
    intro hz
    rw [hz] at hw
    simp [wt] at hw
    omega
  have bound := hd _ (combine_mem C 7 r.packed r.c h) ne
  change 34 ≤ wt (bits b : Word 73) at bound
  omega
end Binary73.Boundary
