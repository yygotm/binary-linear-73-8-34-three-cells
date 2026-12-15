import Binary73.TypeBC.Data.B2.D

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

theorem aR_0_0 : aR d 0 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_1 : aR d 0 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_2 : aR d 0 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_3 : aR d 0 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_4 : aR d 0 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_5 : aR d 0 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_6 : aR d 0 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_7 : aR d 0 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_8 : aR d 0 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_9 : aR d 0 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_10 : aR d 0 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_11 : aR d 0 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_12 : aR d 0 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_13 : aR d 0 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 0)) := by decide +kernel
theorem aR_0_14 : aR d 0 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 0)) := by decide +kernel

end Binary73.TypeBC.Data.B2
