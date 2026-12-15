import Binary73.TypeBC.Data.C1.D

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

theorem aR_6_0 : aR d 6 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_1 : aR d 6 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_2 : aR d 6 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_3 : aR d 6 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_4 : aR d 6 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_5 : aR d 6 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_6 : aR d 6 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_7 : aR d 6 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_8 : aR d 6 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_9 : aR d 6 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_10 : aR d 6 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_11 : aR d 6 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_12 : aR d 6 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_13 : aR d 6 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 6)) := by decide +kernel
theorem aR_6_14 : aR d 6 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 6)) := by decide +kernel

end Binary73.TypeBC.Data.C1
