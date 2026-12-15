import Binary73.TypeBC.Data.B1.D

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

theorem aR_4_0 : aR d 4 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_1 : aR d 4 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_2 : aR d 4 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_3 : aR d 4 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_4 : aR d 4 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_5 : aR d 4 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_6 : aR d 4 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_7 : aR d 4 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_8 : aR d 4 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_9 : aR d 4 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_10 : aR d 4 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_11 : aR d 4 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_12 : aR d 4 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_13 : aR d 4 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 4)) := by decide +kernel
theorem aR_4_14 : aR d 4 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 4)) := by decide +kernel

end Binary73.TypeBC.Data.B1
