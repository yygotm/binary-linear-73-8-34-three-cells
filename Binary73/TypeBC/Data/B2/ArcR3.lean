import Binary73.TypeBC.Data.B2.D

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

theorem aR_3_0 : aR d 3 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_1 : aR d 3 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_2 : aR d 3 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_3 : aR d 3 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_4 : aR d 3 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_5 : aR d 3 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_6 : aR d 3 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_7 : aR d 3 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_8 : aR d 3 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_9 : aR d 3 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_10 : aR d 3 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_11 : aR d 3 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_12 : aR d 3 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_13 : aR d 3 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 3)) := by decide +kernel
theorem aR_3_14 : aR d 3 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 3)) := by decide +kernel

end Binary73.TypeBC.Data.B2
