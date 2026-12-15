import Binary73.F2Roots104

namespace Binary73.F2E5
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open F2E2 (Key boxFor)
open F2E6 (pinned choices)

theorem roots410 : ∀ s : Fin 7, test q410 (boxFor q410) s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots411 : ∀ s : Fin 7, test q411 (boxFor q411) s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots412 : ∀ s : Fin 7, test q412 (boxFor q412) s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots413 : ∀ s : Fin 7, test q413 (boxFor q413) s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots414 : ∀ s : Fin 7, test q414 (boxFor q414) s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots415 : ∀ s : Fin 7, test q415 (boxFor q415) s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots416 : ∀ s : Fin 7, test q416 (boxFor q416) s
    ((![Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots417 : ∀ s : Fin 7, test q417 (boxFor q417) s
    ((![Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots418 : ∀ s : Fin 7, test q418 (boxFor q418) s
    ((![Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots419 : ∀ s : Fin 7, test q419 (boxFor q419) s
    ((![Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass41 (q : Key) (hq : q ∈ block41) : Pass q := by
  simp only [block41,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots410 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots411 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots412 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots413 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots414 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots415 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots416 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots417 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots418 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots419 s⟩))

theorem roots420 : ∀ s : Fin 7, test q420 (boxFor q420) s
    ((![Route.fromF,Route.fromE 1,Route.fromF,Route.ue 1,Route.fromF,Route.ue 1,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots421 : ∀ s : Fin 7, test q421 (boxFor q421) s
    ((![Route.fromF,Route.fromE 1,Route.fromF,Route.ue 1,Route.fromF,Route.ue 1,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots422 : ∀ s : Fin 7, test q422 (boxFor q422) s
    ((![Route.fromF,Route.fromE 1,Route.fromF,Route.ue 1,Route.fromF,Route.ue 1,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots423 : ∀ s : Fin 7, test q423 (boxFor q423) s
    ((![Route.fromF,Route.fromE 1,Route.fromF,Route.ue 1,Route.fromF,Route.ue 1,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots424 : ∀ s : Fin 7, test q424 (boxFor q424) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots425 : ∀ s : Fin 7, test q425 (boxFor q425) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots426 : ∀ s : Fin 7, test q426 (boxFor q426) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots427 : ∀ s : Fin 7, test q427 (boxFor q427) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots428 : ∀ s : Fin 7, test q428 (boxFor q428) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots429 : ∀ s : Fin 7, test q429 (boxFor q429) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass42 (q : Key) (hq : q ∈ block42) : Pass q := by
  simp only [block42,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots420 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots421 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots422 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots423 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots424 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots425 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots426 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots427 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots428 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots429 s⟩))

theorem roots430 : ∀ s : Fin 7, test q430 (boxFor q430) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots431 : ∀ s : Fin 7, test q431 (boxFor q431) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots432 : ∀ s : Fin 7, test q432 (boxFor q432) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots433 : ∀ s : Fin 7, test q433 (boxFor q433) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots434 : ∀ s : Fin 7, test q434 (boxFor q434) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots435 : ∀ s : Fin 7, test q435 (boxFor q435) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots436 : ∀ s : Fin 7, test q436 (boxFor q436) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots437 : ∀ s : Fin 7, test q437 (boxFor q437) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots438 : ∀ s : Fin 7, test q438 (boxFor q438) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots439 : ∀ s : Fin 7, test q439 (boxFor q439) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass43 (q : Key) (hq : q ∈ block43) : Pass q := by
  simp only [block43,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots430 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots431 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots432 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots433 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots434 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots435 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots436 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots437 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots438 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots439 s⟩))


#check roots410
#check roots411
#check roots412
#check roots413
#check roots414
#check roots415
#check roots416
#check roots417
#check roots418
#check roots419
#check pass41
#check roots420
#check roots421
#check roots422
#check roots423
#check roots424
#check roots425
#check roots426
#check roots427
#check roots428
#check roots429
#check pass42
#check roots430
#check roots431
#check roots432
#check roots433
#check roots434
#check roots435
#check roots436
#check roots437
#check roots438
#check roots439
#check pass43
#print axioms roots410
#print axioms roots411
#print axioms roots412
#print axioms roots413
#print axioms roots414
#print axioms roots415
#print axioms roots416
#print axioms roots417
#print axioms roots418
#print axioms roots419
#print axioms pass41
#print axioms roots420
#print axioms roots421
#print axioms roots422
#print axioms roots423
#print axioms roots424
#print axioms roots425
#print axioms roots426
#print axioms roots427
#print axioms roots428
#print axioms roots429
#print axioms pass42
#print axioms roots430
#print axioms roots431
#print axioms roots432
#print axioms roots433
#print axioms roots434
#print axioms roots435
#print axioms roots436
#print axioms roots437
#print axioms roots438
#print axioms roots439
#print axioms pass43

end Binary73.F2E5
