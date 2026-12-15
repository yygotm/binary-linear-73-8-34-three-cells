import Binary73.F2Roots103

namespace Binary73.F2E6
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

theorem roots340 : ∀ s : Fin 7, test q340 (boxFor q340) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots341 : ∀ s : Fin 7, test q341 (boxFor q341) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots342 : ∀ s : Fin 7, test q342 (boxFor q342) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots343 : ∀ s : Fin 7, test q343 (boxFor q343) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots344 : ∀ s : Fin 7, test q344 (boxFor q344) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots345 : ∀ s : Fin 7, test q345 (boxFor q345) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots346 : ∀ s : Fin 7, test q346 (boxFor q346) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots347 : ∀ s : Fin 7, test q347 (boxFor q347) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots348 : ∀ s : Fin 7, test q348 (boxFor q348) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots349 : ∀ s : Fin 7, test q349 (boxFor q349) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass34 (q : Key) (hq : q ∈ block34) : Pass q := by
  simp only [block34,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots340 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots341 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots342 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots343 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots344 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots345 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots346 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots347 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots348 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots349 s⟩))

theorem roots350 : ∀ s : Fin 7, test q350 (boxFor q350) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots351 : ∀ s : Fin 7, test q351 (boxFor q351) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots352 : ∀ s : Fin 7, test q352 (boxFor q352) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots353 : ∀ s : Fin 7, test q353 (boxFor q353) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots354 : ∀ s : Fin 7, test q354 (boxFor q354) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots355 : ∀ s : Fin 7, test q355 (boxFor q355) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots356 : ∀ s : Fin 7, test q356 (boxFor q356) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots357 : ∀ s : Fin 7, test q357 (boxFor q357) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots358 : ∀ s : Fin 7, test q358 (boxFor q358) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots359 : ∀ s : Fin 7, test q359 (boxFor q359) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass35 (q : Key) (hq : q ∈ block35) : Pass q := by
  simp only [block35,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots350 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots351 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots352 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots353 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots354 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots355 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots356 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots357 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots358 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots359 s⟩))

theorem roots360 : ∀ s : Fin 7, test q360 (boxFor q360) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots361 : ∀ s : Fin 7, test q361 (boxFor q361) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots362 : ∀ s : Fin 7, test q362 (boxFor q362) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots363 : ∀ s : Fin 7, test q363 (boxFor q363) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots364 : ∀ s : Fin 7, test q364 (boxFor q364) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots365 : ∀ s : Fin 7, test q365 (boxFor q365) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots366 : ∀ s : Fin 7, test q366 (boxFor q366) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots367 : ∀ s : Fin 7, test q367 (boxFor q367) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots368 : ∀ s : Fin 7, test q368 (boxFor q368) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots369 : ∀ s : Fin 7, test q369 (boxFor q369) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel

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


#check roots340
#check roots341
#check roots342
#check roots343
#check roots344
#check roots345
#check roots346
#check roots347
#check roots348
#check roots349
#check pass34
#check roots350
#check roots351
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
#print axioms roots340
#print axioms roots341
#print axioms roots342
#print axioms roots343
#print axioms roots344
#print axioms roots345
#print axioms roots346
#print axioms roots347
#print axioms roots348
#print axioms roots349
#print axioms pass34
#print axioms roots350
#print axioms roots351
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

end Binary73.F2E6
