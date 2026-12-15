import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace BinaryBasics
abbrev Word (n : ℕ) := Fin n → ZMod 2
abbrev BinaryCode (n : ℕ) := Submodule (ZMod 2) (Word n)
def IsSelfOrthogonal {n : ℕ} (C : BinaryCode n) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, (∑ i : Fin n, x i * y i) = 0
def HasMinDistanceAtLeast {n : ℕ} (C : BinaryCode n) (d : ℕ) : Prop :=
  ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x

theorem distance_iff {n d : ℕ} (C : BinaryCode n) :
    HasMinDistanceAtLeast C d ↔
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  constructor
  · intro h x hx y hy hxy
    rw [hammingDist_eq_hammingNorm]
    exact h _ (C.add_mem (C.neg_mem hx) hy) (by
      intro he
      apply hxy
      have hh := congrArg (fun z => x + z) he
      simpa [← add_assoc] using hh.symm)
  · intro h x hx hne
    simpa using h x hx 0 C.zero_mem hne
end BinaryBasics
