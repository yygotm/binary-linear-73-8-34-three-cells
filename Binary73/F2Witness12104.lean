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

theorem empty350 : boxFor q350 4 = [] := by decide +kernel
theorem empty351 : boxFor q351 4 = [] := by decide +kernel
theorem roots352 : ∀ s : Fin 7, test q352 (boxFor q352) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots353 : ∀ s : Fin 7, test q353 (boxFor q353) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots354 : ∀ s : Fin 7, test q354 (boxFor q354) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots355 : ∀ s : Fin 7, test q355 (boxFor q355) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots356 : ∀ s : Fin 7, test q356 (boxFor q356) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots357 : ∀ s : Fin 7, test q357 (boxFor q357) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots358 : ∀ s : Fin 7, test q358 (boxFor q358) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots359 : ∀ s : Fin 7, test q359 (boxFor q359) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass35 (q : Key) (hq : q ∈ block35) : Pass q := by
  simp only [block35,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty350
  · exact Or.inl empty351
  · exact Or.inr (Or.inl (fun s => ⟨_,roots352 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots353 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots354 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots355 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots356 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots357 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots358 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots359 s⟩))

theorem roots360 : ∀ s : Fin 7, test q360 (boxFor q360) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots361 : ∀ s : Fin 7, test q361 (boxFor q361) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots362 : ∀ s : Fin 7, test q362 (boxFor q362) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots363 : ∀ s : Fin 7, test q363 (boxFor q363) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots364 : ∀ s : Fin 7, test q364 (boxFor q364) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots365 : ∀ s : Fin 7, test q365 (boxFor q365) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots366 : ∀ s : Fin 7, test q366 (boxFor q366) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots367 : ∀ s : Fin 7, test q367 (boxFor q367) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots368 : ∀ s : Fin 7, test q368 (boxFor q368) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots369 : ∀ s : Fin 7, test q369 (boxFor q369) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass36 (q : Key) (hq : q ∈ block36) : Pass q := by
  simp only [block36,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots360 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots361 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots362 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots363 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots364 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots365 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots366 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots367 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots368 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots369 s⟩))

theorem roots370 : ∀ s : Fin 7, test q370 (boxFor q370) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots371 : ∀ s : Fin 7, test q371 (boxFor q371) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots372 : ∀ s : Fin 7, test q372 (boxFor q372) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots373 : ∀ s : Fin 7, test q373 (boxFor q373) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots374 : ∀ s : Fin 7, test q374 (boxFor q374) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots375 : ∀ s : Fin 7, test q375 (boxFor q375) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots376 : ∀ s : Fin 7, test q376 (boxFor q376) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots377 : ∀ s : Fin 7, test q377 (boxFor q377) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots378 : ∀ s : Fin 7, test q378 (boxFor q378) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots379 : ∀ s : Fin 7, test q379 (boxFor q379) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass37 (q : Key) (hq : q ∈ block37) : Pass q := by
  simp only [block37,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots370 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots371 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots372 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots373 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots374 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots375 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots376 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots377 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots378 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots379 s⟩))


#check empty350
#check empty351
#check roots352
#check roots353
#check roots354
#check roots355
#check roots356
#check roots357
#check roots358
#check roots359
#check pass35
#check roots360
#check roots361
#check roots362
#check roots363
#check roots364
#check roots365
#check roots366
#check roots367
#check roots368
#check roots369
#check pass36
#check roots370
#check roots371
#check roots372
#check roots373
#check roots374
#check roots375
#check roots376
#check roots377
#check roots378
#check roots379
#check pass37
#print axioms empty350
#print axioms empty351
#print axioms roots352
#print axioms roots353
#print axioms roots354
#print axioms roots355
#print axioms roots356
#print axioms roots357
#print axioms roots358
#print axioms roots359
#print axioms pass35
#print axioms roots360
#print axioms roots361
#print axioms roots362
#print axioms roots363
#print axioms roots364
#print axioms roots365
#print axioms roots366
#print axioms roots367
#print axioms roots368
#print axioms roots369
#print axioms pass36
#print axioms roots370
#print axioms roots371
#print axioms roots372
#print axioms roots373
#print axioms roots374
#print axioms roots375
#print axioms roots376
#print axioms roots377
#print axioms roots378
#print axioms roots379
#print axioms pass37

end Binary73.F2E5
