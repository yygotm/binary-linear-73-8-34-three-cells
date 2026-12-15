import Binary73.TypeBC.Data.C2.D

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

theorem aR_11_0 : aR d 11 0 = (List.range 8).map (fun a => maskOf (fun key => dig key 0 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_1 : aR d 11 1 = (List.range 8).map (fun a => maskOf (fun key => dig key 1 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_2 : aR d 11 2 = (List.range 8).map (fun a => maskOf (fun key => dig key 2 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_3 : aR d 11 3 = (List.range 8).map (fun a => maskOf (fun key => dig key 3 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_4 : aR d 11 4 = (List.range 8).map (fun a => maskOf (fun key => dig key 4 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_5 : aR d 11 5 = (List.range 8).map (fun a => maskOf (fun key => dig key 5 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_6 : aR d 11 6 = (List.range 8).map (fun a => maskOf (fun key => dig key 6 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_7 : aR d 11 7 = (List.range 8).map (fun a => maskOf (fun key => dig key 7 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_8 : aR d 11 8 = (List.range 8).map (fun a => maskOf (fun key => dig key 8 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_9 : aR d 11 9 = (List.range 8).map (fun a => maskOf (fun key => dig key 9 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_10 : aR d 11 10 = (List.range 8).map (fun a => maskOf (fun key => dig key 10 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_11 : aR d 11 11 = (List.range 8).map (fun a => maskOf (fun key => dig key 11 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_12 : aR d 11 12 = (List.range 8).map (fun a => maskOf (fun key => dig key 12 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_13 : aR d 11 13 = (List.range 8).map (fun a => maskOf (fun key => dig key 13 == a) (rowL d 11)) := by decide +kernel
theorem aR_11_14 : aR d 11 14 = (List.range 8).map (fun a => maskOf (fun key => dig key 14 == a) (rowL d 11)) := by decide +kernel

end Binary73.TypeBC.Data.C2
