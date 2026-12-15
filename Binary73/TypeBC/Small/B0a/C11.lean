import Binary73.TypeBC.Small.B0a.Common



set_option Elab.async false

namespace Binary73.TypeBC.Small.B0a.C11
open Model Refine Vec VecW VecProof Pipe Binary73.TypeBC.Small.B0a

def MASK : Nat := 5300581634563686996184838267983823001826760398148356192222747849209413646


theorem j_0_0 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 0 0))) (sumM K 2 DS) (pth2 0 0) =
    0 := by
  decide +kernel


theorem j_0_1 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 0 1))) (sumM K 2 DS) (pth2 0 1) =
    0 := by
  decide +kernel


theorem j_0_2 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 0 2))) (sumM K 2 DS) (pth2 0 2) =
    0 := by
  decide +kernel


theorem j_0_3 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 0 3))) (sumM K 2 DS) (pth2 0 3) =
    0 := by
  decide +kernel


theorem j_0_4 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 0 4))) (sumM K 2 DS) (pth2 0 4) =
    0 := by
  decide +kernel


theorem j_1_0 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 1 0))) (sumM K 2 DS) (pth2 1 0) =
    0 := by
  decide +kernel


theorem j_1_1 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 1 1))) (sumM K 2 DS) (pth2 1 1) =
    5300581634563686996184838267983823001826760398148356192222747746128625666 := by
  decide +kernel


theorem j_1_2 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 1 2))) (sumM K 2 DS) (pth2 1 2) =
    5300581634563686996184838267983823001826760398148356192222747677409411074 := by
  decide +kernel


theorem j_1_3 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 1 3))) (sumM K 2 DS) (pth2 1 3) =
    5300581634563686996184838267983823001826760398148356192222747643050196994 := by
  decide +kernel


theorem j_1_4 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 1 4))) (sumM K 2 DS) (pth2 1 4) =
    0 := by
  decide +kernel


theorem j_2_0 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 2 0))) (sumM K 2 DS) (pth2 2 0) =
    0 := by
  decide +kernel


theorem j_2_1 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 2 1))) (sumM K 2 DS) (pth2 2 1) =
    5300581634563686996184838267983823001826760398148356192222747677409148932 := by
  decide +kernel


theorem j_2_2 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 2 2))) (sumM K 2 DS) (pth2 2 2) =
    5300581634563686996184838267983823001826760398148356192222747849208102916 := by
  decide +kernel


theorem j_2_3 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 2 3))) (sumM K 2 DS) (pth2 2 3) =
    5300581634563686996184838267983823001826760398148356192222747677409935364 := by
  decide +kernel


theorem j_2_4 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 2 4))) (sumM K 2 DS) (pth2 2 4) =
    0 := by
  decide +kernel


theorem j_3_0 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 3 0))) (sumM K 2 DS) (pth2 3 0) =
    0 := by
  decide +kernel


theorem j_3_1 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 3 1))) (sumM K 2 DS) (pth2 3 1) =
    5300581634563686996184838267983823001826760398148356192222747643049410568 := by
  decide +kernel


theorem j_3_2 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 3 2))) (sumM K 2 DS) (pth2 3 2) =
    5300581634563686996184838267983823001826760398148356192222747677409411080 := by
  decide +kernel


theorem j_3_3 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 3 3))) (sumM K 2 DS) (pth2 3 3) =
    5300581634563686996184838267983823001826760398148356192222747746129412104 := by
  decide +kernel


theorem j_3_4 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 3 4))) (sumM K 2 DS) (pth2 3 4) =
    0 := by
  decide +kernel


theorem j_4_0 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 4 0))) (sumM K 2 DS) (pth2 4 0) =
    0 := by
  decide +kernel


theorem j_4_1 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 4 1))) (sumM K 2 DS) (pth2 4 1) =
    0 := by
  decide +kernel


theorem j_4_2 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 4 2))) (sumM K 2 DS) (pth2 4 2) =
    0 := by
  decide +kernel


theorem j_4_3 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 4 3))) (sumM K 2 DS) (pth2 4 3) =
    0 := by
  decide +kernel


theorem j_4_4 : dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 4 4))) (sumM K 2 DS) (pth2 4 4) =
    0 := by
  decide +kernel

theorem hjob : ∀ v0 ∈ D0, ∀ v1 ∈ D1, prune2 K 11 0 (acc1 K 11 v0) (sumM K 1 (D1 :: DS)) = true →
    prune2 K 11 1 (acc2 K 11 v0 v1) (sumM K 2 DS) = true →
    Nat.lor (dfsW K 11 2 DS (pkL (vecOf (acc2 K 11 v0 v1))) (sumM K 2 DS) (pth2 v0 v1)) MASK = MASK := by
  intro v0 hv0 v1 hv1 hp1 hp2
  simp only [D0, D1, List.mem_cons, List.not_mem_nil, or_false] at hv0 hv1
  rcases hv0 with rfl | rfl | rfl | rfl | rfl <;> rcases hv1 with rfl | rfl | rfl | rfl | rfl
  · rw [j_0_0]; decide +kernel
  · rw [j_0_1]; decide +kernel
  · rw [j_0_2]; decide +kernel
  · rw [j_0_3]; decide +kernel
  · rw [j_0_4]; decide +kernel
  · rw [j_1_0]; decide +kernel
  · rw [j_1_1]; decide +kernel
  · rw [j_1_2]; decide +kernel
  · rw [j_1_3]; decide +kernel
  · rw [j_1_4]; decide +kernel
  · rw [j_2_0]; decide +kernel
  · rw [j_2_1]; decide +kernel
  · rw [j_2_2]; decide +kernel
  · rw [j_2_3]; decide +kernel
  · rw [j_2_4]; decide +kernel
  · rw [j_3_0]; decide +kernel
  · rw [j_3_1]; decide +kernel
  · rw [j_3_2]; decide +kernel
  · rw [j_3_3]; decide +kernel
  · rw [j_3_4]; decide +kernel
  · rw [j_4_0]; decide +kernel
  · rw [j_4_1]; decide +kernel
  · rw [j_4_2]; decide +kernel
  · rw [j_4_3]; decide +kernel
  · rw [j_4_4]; decide +kernel

theorem bits (P : Nat → Nat) (hv : Valid K P) : ∀ j < 15, MASK.testBit (17 * j + tval (P (j+1)) 11) = true := by
  have hmem := mem_dom K P hv 11 (by omega) (by omega) (fun j => List.range (K.m (j+1) + 1))
    (fun j hj => List.mem_range.mpr (by have := tval_le_card (P (j+1)) 11; rw [hv.1 j hj] at this; omega))
  rw [full_eq] at hmem
  have h := colBits K 11 (hq 11) hub D0 D1 DS (by decide) dom_ok bd_ok MASK hjob _ hmem
  intro j hj
  have := h j hj
  rwa [colOf_getD P 11 j hj] at this

end Binary73.TypeBC.Small.B0a.C11
