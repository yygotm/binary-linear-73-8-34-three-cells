import Binary73.TypeBC.Data.B2.D

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

theorem aR_9_0 : aR d 9 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_1 : aR d 9 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_2 : aR d 9 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_3 : aR d 9 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_4 : aR d 9 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_5 : aR d 9 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_6 : aR d 9 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_7 : aR d 9 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_8 : aR d 9 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_9 : aR d 9 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_10 : aR d 9 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_11 : aR d 9 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_12 : aR d 9 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_13 : aR d 9 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 9)) := by decide +kernel
theorem aR_9_14 : aR d 9 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 9)) := by decide +kernel

end Binary73.TypeBC.Data.B2
