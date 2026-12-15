import Binary73.TypeBC.Data.C2.HeavyDelivery.PreparedReplay

namespace Binary73.TypeBC.Replay.Prepared
open Binary73.TypeBC.Replay

/-- Each gap counts inactive positions before the next active position. -/
def gapMask : List Nat → Nat
  | [] => 0
  | g :: rest => (2 * gapMask rest + 1) * 2 ^ g

def pick (f : Nat → Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, 0 :: rest => f x ||| pick f xs rest
  | _ :: xs, (g+1) :: rest => pick f xs (g :: rest)

theorem pick_eq (f : Nat → Nat) (xs gaps : List Nat) :
    pick f xs gaps = orBits f xs (gapMask gaps) := by
  induction xs generalizing gaps with
  | nil => rfl
  | cons x xs ih =>
    cases gaps with
    | nil =>
      have hz : pick f xs [] = 0 := by cases xs <;> rfl
      simpa [pick, orBits, gapMask, hz] using ih []
    | cons g rest =>
      cases g with
      | zero =>
        have hm : gapMask (0::rest) = 2 * gapMask rest + 1 := by simp [gapMask]
        rw [pick, orBits, hm]
        have hmod : (2 * gapMask rest + 1) % 2 = 1 := by omega
        have hdiv : (2 * gapMask rest + 1) / 2 = gapMask rest := by omega
        simp [ih, hmod, hdiv]
      | succ g =>
        have hm : gapMask ((g+1)::rest) = 2 * gapMask (g::rest) := by
          simp [gapMask, Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc]
        rw [pick, orBits, hm]
        have hmod : (2 * gapMask (g::rest)) % 2 = 0 := by omega
        have hdiv : (2 * gapMask (g::rest)) / 2 = gapMask (g::rest) := by omega
        simp [ih, hmod, hdiv]

def sparsePair (d : CData) (row : Bool) (i j : Nat) (gaps : List Nat) : Nat :=
  if row then pick (fun key => allMeet (rowTerms d i j key)) (rowL d (i - 15)) gaps
  else pick (fun P => allMeet (colTerms d i j P)) (colL d i) gaps

theorem sparsePair_eq (d : CData) (row : Bool) (i j A U : Nat) (gaps : List Nat)
    (ha : gapMask gaps = A) (hu : sparsePair d row i j gaps = U) :
    pairMask d row i j A = U := by
  cases row <;> simpa [sparsePair, pairMask, pick_eq, ha] using hu

#print axioms sparsePair_eq
end Binary73.TypeBC.Replay.Prepared
