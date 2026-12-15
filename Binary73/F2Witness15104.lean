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

theorem roots440 : ∀ s : Fin 7, test q440 (boxFor q440) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots441 : ∀ s : Fin 7, test q441 (boxFor q441) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots442 : ∀ s : Fin 7, test q442 (boxFor q442) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots443 : ∀ s : Fin 7, test q443 (boxFor q443) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots444 : ∀ s : Fin 7, test q444 (boxFor q444) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots445 : ∀ s : Fin 7, test q445 (boxFor q445) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots446 : ∀ s : Fin 7, test q446 (boxFor q446) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots447 : ∀ s : Fin 7, test q447 (boxFor q447) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots448 : ∀ s : Fin 7, test q448 (boxFor q448) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots449 : ∀ s : Fin 7, test q449 (boxFor q449) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass44 (q : Key) (hq : q ∈ block44) : Pass q := by
  simp only [block44,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots440 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots441 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots442 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots443 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots444 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots445 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots446 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots447 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots448 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots449 s⟩))

theorem roots450 : ∀ s : Fin 7, test q450 (boxFor q450) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots451 : ∀ s : Fin 7, test q451 (boxFor q451) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots452 : ∀ s : Fin 7, test q452 (boxFor q452) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots453 : ∀ s : Fin 7, test q453 (boxFor q453) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots454 : ∀ s : Fin 7, test q454 (boxFor q454) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots455 : ∀ s : Fin 7, test q455 (boxFor q455) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots456 : ∀ s : Fin 7, test q456 (boxFor q456) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots457 : ∀ s : Fin 7, test q457 (boxFor q457) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots458 : ∀ s : Fin 7, test q458 (boxFor q458) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots459 : ∀ s : Fin 7, test q459 (boxFor q459) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass45 (q : Key) (hq : q ∈ block45) : Pass q := by
  simp only [block45,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots450 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots451 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots452 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots453 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots454 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots455 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots456 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots457 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots458 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots459 s⟩))

theorem roots460 : ∀ s : Fin 7, test q460 (boxFor q460) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots461 : ∀ s : Fin 7, test q461 (boxFor q461) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots462 : ∀ s : Fin 7, test q462 (boxFor q462) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots463 : ∀ s : Fin 7, test q463 (boxFor q463) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots464 : ∀ s : Fin 7, test q464 (boxFor q464) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots465 : ∀ s : Fin 7, test q465 (boxFor q465) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots466 : ∀ s : Fin 7, test q466 (boxFor q466) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fe 4 13,Route.fe 4 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots467 : ∀ s : Fin 7, test q467 (boxFor q467) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fe 4 13,Route.fe 4 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots468 : ∀ s : Fin 7, test q468 (boxFor q468) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fe 4 13,Route.fe 4 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots469 : ∀ s : Fin 7, test q469 (boxFor q469) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fe 4 13,Route.fe 4 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass46 (q : Key) (hq : q ∈ block46) : Pass q := by
  simp only [block46,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots460 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots461 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots462 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots463 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots464 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots465 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots466 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots467 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots468 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots469 s⟩))


#check roots440
#check roots441
#check roots442
#check roots443
#check roots444
#check roots445
#check roots446
#check roots447
#check roots448
#check roots449
#check pass44
#check roots450
#check roots451
#check roots452
#check roots453
#check roots454
#check roots455
#check roots456
#check roots457
#check roots458
#check roots459
#check pass45
#check roots460
#check roots461
#check roots462
#check roots463
#check roots464
#check roots465
#check roots466
#check roots467
#check roots468
#check roots469
#check pass46
#print axioms roots440
#print axioms roots441
#print axioms roots442
#print axioms roots443
#print axioms roots444
#print axioms roots445
#print axioms roots446
#print axioms roots447
#print axioms roots448
#print axioms roots449
#print axioms pass44
#print axioms roots450
#print axioms roots451
#print axioms roots452
#print axioms roots453
#print axioms roots454
#print axioms roots455
#print axioms roots456
#print axioms roots457
#print axioms roots458
#print axioms roots459
#print axioms pass45
#print axioms roots460
#print axioms roots461
#print axioms roots462
#print axioms roots463
#print axioms roots464
#print axioms roots465
#print axioms roots466
#print axioms roots467
#print axioms roots468
#print axioms roots469
#print axioms pass46

end Binary73.F2E5
