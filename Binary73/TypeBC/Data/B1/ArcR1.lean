import Binary73.TypeBC.Data.B1.D

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

theorem aR_1_0 : aR d 1 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_1 : aR d 1 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_2 : aR d 1 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_3 : aR d 1 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_4 : aR d 1 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_5 : aR d 1 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_6 : aR d 1 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_7 : aR d 1 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_8 : aR d 1 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_9 : aR d 1 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_10 : aR d 1 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_11 : aR d 1 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_12 : aR d 1 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_13 : aR d 1 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 1)) := by decide +kernel
theorem aR_1_14 : aR d 1 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 1)) := by decide +kernel

end Binary73.TypeBC.Data.B1
