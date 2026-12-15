import Binary73.F4Initial89

namespace Binary73.F4T1

set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem pass_70_0 : bandOK 70 0 = true := by
  have a : piece 70 [0] ((List.finRange 32).drop 8) = true := by decide +kernel
  have b : piece 70 [1,2,3] (List.finRange 32) = true := by decide +kernel
  have splitB : quarter 0 = [0,1,2,3] := by decide +kernel
  have splitD : ∀ d : Fin 32, d ∈ firstD ∨ d ∈ (List.finRange 32).drop 8 := by decide +kernel
  unfold bandOK piece
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro d hd
  rw [splitB] at hi
  rcases List.mem_cons.mp hi with rfl | rest
  · rcases splitD d with left | right
    · exact initial_at d left
    · exact piece_at a (List.mem_singleton.mpr rfl) right
  · exact piece_at b rest hd

theorem pass_70_1 : bandOK 70 1 = true := by decide +kernel

theorem pass_70_2 : bandOK 70 2 = true := by decide +kernel

theorem pass_70_3 : bandOK 70 3 = true := by decide +kernel

theorem pass_70_4 : bandOK 70 4 = true := by decide +kernel

theorem pass_70_5 : bandOK 70 5 = true := by decide +kernel

theorem pass_70_6 : bandOK 70 6 = true := by decide +kernel

theorem pass_70_7 : bandOK 70 7 = true := by decide +kernel

theorem row_70 : ByRow 70 :=
  combine pass_70_0 pass_70_1 pass_70_2 pass_70_3 pass_70_4 pass_70_5 pass_70_6 pass_70_7

#check row_70
#print axioms row_70

end Binary73.F4T1
