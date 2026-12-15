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

theorem roots470 : ∀ s : Fin 7, test q470 (boxFor q470) s
    ((![Route.ue 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 14 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots471 : ∀ s : Fin 7, test q471 (boxFor q471) s
    ((![Route.ue 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 14 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots472 : ∀ s : Fin 7, test q472 (boxFor q472) s
    ((![Route.ue 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 14 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots473 : ∀ s : Fin 7, test q473 (boxFor q473) s
    ((![Route.ue 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 4 1,Route.fe 14 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots474 : ∀ s : Fin 7, test q474 (boxFor q474) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots475 : ∀ s : Fin 7, test q475 (boxFor q475) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots476 : ∀ s : Fin 7, test q476 (boxFor q476) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots477 : ∀ s : Fin 7, test q477 (boxFor q477) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots478 : ∀ s : Fin 7, test q478 (boxFor q478) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots479 : ∀ s : Fin 7, test q479 (boxFor q479) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass47 (q : Key) (hq : q ∈ block47) : Pass q := by
  simp only [block47,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots470 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots471 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots472 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots473 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots474 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots475 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots476 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots477 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots478 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots479 s⟩))

theorem roots480 : ∀ s : Fin 7, test q480 (boxFor q480) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots481 : ∀ s : Fin 7, test q481 (boxFor q481) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots482 : ∀ s : Fin 7, test q482 (boxFor q482) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots483 : ∀ s : Fin 7, test q483 (boxFor q483) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots484 : ∀ s : Fin 7, test q484 (boxFor q484) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 4 5,Route.fe 4 5,Route.fe 4 5,Route.fe 14 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots485 : ∀ s : Fin 7, test q485 (boxFor q485) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 4 5,Route.fe 4 5,Route.fe 4 5,Route.fe 14 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots486 : ∀ s : Fin 7, test q486 (boxFor q486) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots487 : ∀ s : Fin 7, test q487 (boxFor q487) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots488 : ∀ s : Fin 7, test q488 (boxFor q488) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots489 : ∀ s : Fin 7, test q489 (boxFor q489) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass48 (q : Key) (hq : q ∈ block48) : Pass q := by
  simp only [block48,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots480 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots481 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots482 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots483 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots484 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots485 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots486 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots487 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots488 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots489 s⟩))

theorem roots490 : ∀ s : Fin 7, test q490 (boxFor q490) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 6,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots491 : ∀ s : Fin 7, test q491 (boxFor q491) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 6,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots492 : ∀ s : Fin 7, test q492 (boxFor q492) s
    ((![Route.ue 9,Route.ue 9,Route.fromE 6,Route.ue 9,Route.ue 9,Route.ue 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots493 : ∀ s : Fin 7, test q493 (boxFor q493) s
    ((![Route.ue 9,Route.ue 9,Route.fromE 6,Route.ue 9,Route.ue 9,Route.ue 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots494 : ∀ s : Fin 7, test q494 (boxFor q494) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots495 : ∀ s : Fin 7, test q495 (boxFor q495) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots496 : ∀ s : Fin 7, test q496 (boxFor q496) s
    ((![Route.ue 5,Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots497 : ∀ s : Fin 7, test q497 (boxFor q497) s
    ((![Route.ue 5,Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots498 : ∀ s : Fin 7, test q498 (boxFor q498) s
    ((![Route.ue 13,Route.ue 13,Route.fromE 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots499 : ∀ s : Fin 7, test q499 (boxFor q499) s
    ((![Route.ue 13,Route.ue 13,Route.fromE 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass49 (q : Key) (hq : q ∈ block49) : Pass q := by
  simp only [block49,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots490 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots491 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots492 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots493 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots494 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots495 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots496 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots497 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots498 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots499 s⟩))


#check roots470
#check roots471
#check roots472
#check roots473
#check roots474
#check roots475
#check roots476
#check roots477
#check roots478
#check roots479
#check pass47
#check roots480
#check roots481
#check roots482
#check roots483
#check roots484
#check roots485
#check roots486
#check roots487
#check roots488
#check roots489
#check pass48
#check roots490
#check roots491
#check roots492
#check roots493
#check roots494
#check roots495
#check roots496
#check roots497
#check roots498
#check roots499
#check pass49
#print axioms roots470
#print axioms roots471
#print axioms roots472
#print axioms roots473
#print axioms roots474
#print axioms roots475
#print axioms roots476
#print axioms roots477
#print axioms roots478
#print axioms roots479
#print axioms pass47
#print axioms roots480
#print axioms roots481
#print axioms roots482
#print axioms roots483
#print axioms roots484
#print axioms roots485
#print axioms roots486
#print axioms roots487
#print axioms roots488
#print axioms roots489
#print axioms pass48
#print axioms roots490
#print axioms roots491
#print axioms roots492
#print axioms roots493
#print axioms roots494
#print axioms roots495
#print axioms roots496
#print axioms roots497
#print axioms roots498
#print axioms roots499
#print axioms pass49

end Binary73.F2E5
