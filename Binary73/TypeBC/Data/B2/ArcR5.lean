import Binary73.TypeBC.Data.B2.D

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

theorem aR_5_0 : aR d 5 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_1 : aR d 5 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_2 : aR d 5 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_3 : aR d 5 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_4 : aR d 5 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_5 : aR d 5 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_6 : aR d 5 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_7 : aR d 5 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_8 : aR d 5 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_9 : aR d 5 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_10 : aR d 5 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_11 : aR d 5 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_12 : aR d 5 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_13 : aR d 5 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 5)) := by decide +kernel
theorem aR_5_14 : aR d 5 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 5)) := by decide +kernel

end Binary73.TypeBC.Data.B2
