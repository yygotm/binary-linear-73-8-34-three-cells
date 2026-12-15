import Binary73.TypeBC.BridgeFin



namespace Binary73.TypeBC.Bridge
open CodeArithmetic


def gOf (a : Fin 10 → F) : Nat :=
  (a 0).val + 2 * (a 1).val + 4 * (a 2).val + 8 * (a 3).val + 16 * (a 4).val + 32 * (a 5).val +
  64 * (a 6).val + 128 * (a 7).val + 256 * (a 8).val + 512 * (a 9).val


def FE (a : Fin 10 → F) (x : Nat) : F :=
  (if x.testBit 0 then a 0 else 0) + (if x.testBit 1 then a 1 else 0) +
  (if x.testBit 2 then a 2 else 0) + (if x.testBit 3 then a 3 else 0) +
  (if x.testBit 0 && x.testBit 1 then a 4 else 0) +
  (if x.testBit 0 && x.testBit 2 then a 5 else 0) +
  (if x.testBit 0 && x.testBit 3 then a 6 else 0) +
  (if x.testBit 1 && x.testBit 2 then a 7 else 0) +
  (if x.testBit 1 && x.testBit 3 then a 8 else 0) +
  (if x.testBit 2 && x.testBit 3 then a 9 else 0)

theorem gOf_lt : ∀ a : Fin 10 → F, gOf a < 1024 := by decide +kernel

theorem FE_eq : ∀ a : Fin 10 → F, ∀ x : Fin 16, FE a x.val = ((formQ (gOf a) x.val : Nat) : F) := by
  decide +kernel

end Binary73.TypeBC.Bridge
