import Binary73.TypeBC.Data.B2.D

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

theorem aR_8_0 : aR d 8 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_1 : aR d 8 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_2 : aR d 8 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_3 : aR d 8 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_4 : aR d 8 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_5 : aR d 8 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_6 : aR d 8 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_7 : aR d 8 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_8 : aR d 8 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_9 : aR d 8 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_10 : aR d 8 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_11 : aR d 8 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_12 : aR d 8 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_13 : aR d 8 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 8)) := by decide +kernel
theorem aR_8_14 : aR d 8 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 8)) := by decide +kernel

end Binary73.TypeBC.Data.B2
