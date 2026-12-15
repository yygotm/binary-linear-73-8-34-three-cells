import Binary73.LeafCore
import Mathlib.Logic.Equiv.Basic
namespace Binary73.Boundary
open BinaryBasics Binary58 CodeArithmetic
open scoped BigOperators

/-- Row k of a packed certificate. The first coordinate occupies the low bit. -/
def blockAt : Nat → Nat → Nat
  | p, 0 => p % radix
  | p, i+1 => blockAt (p/radix) i

def decoded (p : Nat) (i : Fin 7) : Word 73 := bits (blockAt p i.val)
def col {n k : Nat} (X : Fin k → Word n) (j : Fin n) : Word k := fun i => X i j

theorem carries_iff_rows (C : BinaryCode 73) (n p : Nat) :
    carries C n p ↔ ∀ i : Fin n, bits (blockAt p i.val) ∈ C := by
  induction n generalizing p with
  | zero => simp [carries]
  | succ n ih =>
    change (_ ∧ carries C n (p/radix)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h, t⟩ i
      exact Fin.cases h (fun j => t j) i
    · intro h
      exact ⟨h 0, fun j => h j.succ⟩

/-- σ maps original positions to the positions of the sorted certificate. -/
def pull {n : Nat} (σ : Equiv.Perm (Fin n)) : Word n →ₗ[F] Word n where
  toFun x j := x (σ j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem wt_pull {n} (σ : Equiv.Perm (Fin n)) (x : Word n) : wt (pull σ x) = wt x := by
  change hammingNorm _ = hammingNorm _
  rw [norm_eq_sum, norm_eq_sum]
  exact Equiv.sum_comp σ (fun j => (x j).val)

theorem distance_comap {n d} {C : BinaryCode n} (σ : Equiv.Perm (Fin n))
    (hd : HasMinDistanceAtLeast C d) : HasMinDistanceAtLeast (C.comap (pull σ)) d := by
  intro x hx hn
  change d ≤ wt x
  rw [← wt_pull σ x]
  apply hd _ hx
  intro hz
  apply hn
  funext j
  have hj := congrFun hz (σ.symm j)
  simpa [pull] using hj

def SameColumns {n k : Nat} (X Y : Fin k → Word n) : Prop :=
  ∀ v : Word k, Fintype.card {j // col X j = v} = Fintype.card {j // col Y j = v}

/-- Match equal seven-bit column labels separately, with their actual multiplicities. -/
theorem perm_of_sameColumns {n k : Nat} {X Y : Fin k → Word n} (h : SameColumns X Y) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, col Y (σ j) = col X j := by
  classical
  let fibres (v : Word k) := Fintype.equivOfCardEq (h v)
  exact ⟨Equiv.ofFiberEquiv fibres, Equiv.ofFiberEquiv_map fibres⟩

theorem realise_row {C : BinaryCode 73} (X : Fin 7 → Word 73) (hx : ∀ i, X i ∈ C)
    {r : Row} (h : SameColumns X (decoded r.packed)) :
    ∃ σ : Equiv.Perm (Fin 73),
      (∀ j, col (decoded r.packed) (σ j) = col X j) ∧
      carries (C.comap (pull σ)) 7 r.packed := by
  obtain ⟨σ, he⟩ := perm_of_sameColumns h
  refine ⟨σ, he, (carries_iff_rows _ _ _).2 fun i => ?_⟩
  change pull σ (decoded r.packed i) ∈ C
  have hi : pull σ (decoded r.packed i) = X i := by
    funext j
    exact congrFun (he j) i
  rw [hi]
  exact hx i

end Binary73.Boundary
