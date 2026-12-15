import Binary73.Types
import CodeArithmetic.Weight
namespace Binary73
open BinaryBasics Binary58 CodeArithmetic
open scoped BigOperators

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, b => (if b.testBit 0 then 1 else 0) + countBits n (b / 2)

theorem countBits_spec (n b : Nat) : wt (bits b : Word n) = countBits n b := by
  change hammingNorm (bits b : Word n) = _
  rw [norm_eq_sum]
  induction n generalizing b with
  | zero => simp [countBits]
  | succ n ih =>
    rw [Fin.sum_univ_succ, countBits, ← ih (b/2)]
    simp only [bits, Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
    by_cases h : b.testBit 0 = true <;> simp [h] <;> decide

theorem bits_xor {n} (a b : Nat) : (bits (a ^^^ b) : Word n) = bits a + bits b := by
  funext i
  change (if (a ^^^ b).testBit i.val then (1:F) else 0) = (if a.testBit i.val then (1:F) else 0) + (if b.testBit i.val then (1:F) else 0)
  rw [Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

def pick (b : F) (m : Nat) := if b=0 then 0 else m

theorem pick_add (a b : F) (m : Nat) : pick (a+b) m = pick a m ^^^ pick b m := by
  have casesF : ∀ z : F, z=0 ∨ z=1 := by decide
  rcases casesF a with rfl|rfl <;> rcases casesF b with rfl|rfl <;>
    simp [pick, (by decide : (1:F)+1=0)]

def maskSum {k} (rows : List (Fin k × Nat)) (x : Word k) : Nat :=
  match rows with
  | [] => 0
  | (i,r)::rs => pick (x i) r ^^^ maskSum rs x

theorem maskSum_zero {k} (rs : List (Fin k × Nat)) : maskSum rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons h t ih => simp [maskSum,pick,ih]

theorem maskSum_add {k} (rs : List (Fin k × Nat)) (x y : Word k) :
    maskSum rs (x+y) = maskSum rs x ^^^ maskSum rs y := by
  induction rs with
  | nil => simp [maskSum]
  | cons h t ih =>
    simp only [maskSum, Pi.add_apply, pick_add, ih]
    ac_rfl

def rowEncoder {k n} (rs : List (Fin k × Nat)) : Word k →ₗ[F] Word n where
  toFun x := bits (maskSum rs x)
  map_add' x y := by rw [maskSum_add,bits_xor]
  map_smul' r x := by
    have h : r=0 ∨ r=1 := (by decide : ∀ r : F, r=0 ∨ r=1) r
    rcases h with rfl | rfl
    · rw [zero_smul, maskSum_zero, RingHom.id_apply, zero_smul]
      funext i
      simp [bits]
    · simp

end Binary73
