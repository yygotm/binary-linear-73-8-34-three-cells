import Binary73.TypeBC.Pipe



namespace Binary73.TypeBC.Small.B0a
open Model Refine Vec VecW VecProof Pipe

def K : Case := caseB0 1 58

def DS : List (List Nat) := [[0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]]
def D0 : List Nat := [0, 1, 2, 3, 4]
def D1 : List Nat := [0, 1, 2, 3, 4]

theorem hub : K.ub ≤ 400 := by decide
theorem hq (z : Nat) : ∀ u, K.q u z < 2 := fun _ => by show _ % 2 < 2; exact Nat.mod_lt _ (by omega)
theorem full_eq : lams.map (fun j => List.range (K.m (j+1) + 1)) = D0 :: D1 :: DS := by decide +kernel
theorem dom_ok : DomOK K 0 (D0 :: D1 :: DS) := domB_ok K 0 _ (by decide +kernel)
theorem bd_ok : 16 + sumM K 0 (D0 :: D1 :: DS) < 256 := by decide +kernel


def pi (p : Nat) : Nat := dotp p 2 + 2 * dotp p 5 + 4 * dotp p 9
theorem hpi : ∀ p < 16, pi p < 8 := by decide +kernel
theorem hcell : ∀ a < 8, count16 (fun p => pi p == a) ≤ 2 := by decide +kernel

end Binary73.TypeBC.Small.B0a
