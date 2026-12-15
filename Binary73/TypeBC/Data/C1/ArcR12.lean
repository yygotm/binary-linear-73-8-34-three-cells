import Binary73.TypeBC.Data.C1.D

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

theorem aR_12_0 : aR d 12 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_1 : aR d 12 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_2 : aR d 12 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_3 : aR d 12 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_4 : aR d 12 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_5 : aR d 12 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_6 : aR d 12 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_7 : aR d 12 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_8 : aR d 12 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_9 : aR d 12 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_10 : aR d 12 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_11 : aR d 12 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_12 : aR d 12 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_13 : aR d 12 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 12)) := by decide +kernel
theorem aR_12_14 : aR d 12 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 12)) := by decide +kernel

end Binary73.TypeBC.Data.C1
