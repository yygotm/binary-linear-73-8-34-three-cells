import Binary73.TypeBC.Data.C1.D

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

theorem aR_10_0 : aR d 10 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_1 : aR d 10 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_2 : aR d 10 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_3 : aR d 10 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_4 : aR d 10 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_5 : aR d 10 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_6 : aR d 10 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_7 : aR d 10 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_8 : aR d 10 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_9 : aR d 10 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_10 : aR d 10 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_11 : aR d 10 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_12 : aR d 10 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_13 : aR d 10 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 10)) := by decide +kernel
theorem aR_10_14 : aR d 10 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 10)) := by decide +kernel

end Binary73.TypeBC.Data.C1
