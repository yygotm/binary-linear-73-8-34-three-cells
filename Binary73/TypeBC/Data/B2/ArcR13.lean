import Binary73.TypeBC.Data.B2.D

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

theorem aR_13_0 : aR d 13 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_1 : aR d 13 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_2 : aR d 13 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_3 : aR d 13 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_4 : aR d 13 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_5 : aR d 13 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_6 : aR d 13 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_7 : aR d 13 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_8 : aR d 13 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_9 : aR d 13 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_10 : aR d 13 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_11 : aR d 13 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_12 : aR d 13 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_13 : aR d 13 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 13)) := by decide +kernel
theorem aR_13_14 : aR d 13 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 13)) := by decide +kernel

end Binary73.TypeBC.Data.B2
