import Binary73.TypeBC.Data.C1.D

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

theorem aR_2_0 : aR d 2 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_1 : aR d 2 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_2 : aR d 2 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_3 : aR d 2 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_4 : aR d 2 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_5 : aR d 2 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_6 : aR d 2 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_7 : aR d 2 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_8 : aR d 2 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_9 : aR d 2 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_10 : aR d 2 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_11 : aR d 2 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_12 : aR d 2 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_13 : aR d 2 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 2)) := by decide +kernel
theorem aR_2_14 : aR d 2 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 2)) := by decide +kernel

end Binary73.TypeBC.Data.C1
