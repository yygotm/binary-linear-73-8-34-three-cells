import Binary73.F4Initial91

namespace Binary73.F4T2

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem pass_58_0 : bandOK 58 0 = true := by
  have a : piece 58 [0] ((List.finRange 32).drop 8) = true := by decide +kernel
  have rest : piece 58 [1,2,3] (List.finRange 32) = true := by decide +kernel
  have splitB : ∀ j : Fin 32, j ∈ quarter 0 → j = 0 ∨ j ∈ [1,2,3] := by decide +kernel
  have splitD : ∀ d : Fin 32, d ∈ firstD ∨ d ∈ (List.finRange 32).drop 8 := by decide +kernel
  unfold bandOK piece
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro d hd
  rcases splitB j hj with rfl | h
  · rcases splitD d with left | right
    · exact initial_at 0 d (by decide) left
    · exact piece_at a (List.mem_singleton.mpr rfl) right
  · exact piece_at rest h hd

theorem pass_58_1 : bandOK 58 1 = true := by decide +kernel

theorem pass_58_2 : bandOK 58 2 = true := by decide +kernel

theorem pass_58_3 : bandOK 58 3 = true := by decide +kernel

theorem pass_58_4 : bandOK 58 4 = true := by decide +kernel

theorem pass_58_5 : bandOK 58 5 = true := by decide +kernel

theorem pass_58_6 : bandOK 58 6 = true := by decide +kernel

theorem pass_58_7 : bandOK 58 7 = true := by
  have a : piece 58 [30] ((List.finRange 32).drop 8) = true := by decide +kernel
  have rest : piece 58 [28,29,31] (List.finRange 32) = true := by decide +kernel
  have splitB : ∀ j : Fin 32, j ∈ quarter 7 → j = 30 ∨ j ∈ [28,29,31] := by decide +kernel
  have splitD : ∀ d : Fin 32, d ∈ firstD ∨ d ∈ (List.finRange 32).drop 8 := by decide +kernel
  unfold bandOK piece
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro d hd
  rcases splitB j hj with rfl | h
  · rcases splitD d with left | right
    · exact initial_at 30 d (by decide) left
    · exact piece_at a (List.mem_singleton.mpr rfl) right
  · exact piece_at rest h hd

theorem row_58 : ByRow 58 :=
  combine pass_58_0 pass_58_1 pass_58_2 pass_58_3 pass_58_4 pass_58_5 pass_58_6 pass_58_7

theorem pass_59_0 : bandOK 59 0 = true := by decide +kernel

theorem pass_59_1 : bandOK 59 1 = true := by decide +kernel

theorem pass_59_2 : bandOK 59 2 = true := by decide +kernel

theorem pass_59_3 : bandOK 59 3 = true := by decide +kernel

theorem pass_59_4 : bandOK 59 4 = true := by decide +kernel

theorem pass_59_5 : bandOK 59 5 = true := by decide +kernel

theorem pass_59_6 : bandOK 59 6 = true := by decide +kernel

theorem pass_59_7 : bandOK 59 7 = true := by decide +kernel

theorem row_59 : ByRow 59 :=
  combine pass_59_0 pass_59_1 pass_59_2 pass_59_3 pass_59_4 pass_59_5 pass_59_6 pass_59_7


#check row_58
#check row_59
#print axioms row_58
#print axioms row_59

end Binary73.F4T2
