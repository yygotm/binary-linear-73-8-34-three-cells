import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots335 : ∀ s : Fin 7, test q335 (boxFor q335) s
    ((![Route.fromE 15,Route.fromE 8,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty336 : boxFor q336 4 = [] := by decide +kernel
theorem empty337 : boxFor q337 4 = [] := by decide +kernel
theorem empty338 : boxFor q338 4 = [] := by decide +kernel
theorem empty339 : boxFor q339 4 = [] := by decide +kernel
theorem roots340 : ∀ s : Fin 7, test q340 (boxFor q340) s
    ((![Route.ee 3 14,Route.fromE 4,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots341 : ∀ s : Fin 7, test q341 (boxFor q341) s
    ((![Route.ee 4 14,Route.fromE 4,Route.ee 4 14,Route.ee 4 14,Route.ee 4 14,Route.ee 4 14,Route.ee 4 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots342 : ∀ s : Fin 7, test q342 (boxFor q342) s
    ((![Route.fromE 14,Route.fromE 4,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots343 : ∀ s : Fin 7, test q343 (boxFor q343) s
    ((![Route.fromE 14,Route.fromE 4,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots344 : ∀ s : Fin 7, test q344 (boxFor q344) s
    ((![Route.ee 3 14,Route.fromE 4,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_23 (q : Key) (hq : q ∈ block125_23) : Pass q := by
  simp only [block125_23,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots335 s⟩))
  · exact Or.inl empty336
  · exact Or.inl empty337
  · exact Or.inl empty338
  · exact Or.inl empty339
  · exact Or.inr (Or.inl (fun s => ⟨_,roots340 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots341 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots342 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots343 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots344 s⟩))

theorem roots345 : ∀ s : Fin 7, test q345 (boxFor q345) s
    ((![Route.ee 3 14,Route.fromE 4,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots346 : ∀ s : Fin 7, test q346 (boxFor q346) s
    ((![Route.fromE 14,Route.fromE 4,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots347 : ∀ s : Fin 7, test q347 (boxFor q347) s
    ((![Route.ee 4 14,Route.fromE 4,Route.ee 4 14,Route.ee 4 14,Route.ee 4 14,Route.ee 4 14,Route.ee 4 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots348 : ∀ s : Fin 7, test q348 (boxFor q348) s
    ((![Route.fromE 14,Route.fromE 4,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots349 : ∀ s : Fin 7, test q349 (boxFor q349) s
    ((![Route.ee 3 14,Route.fromE 4,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty350 : boxFor q350 4 = [] := by decide +kernel
theorem empty351 : boxFor q351 4 = [] := by decide +kernel
theorem roots352 : ∀ s : Fin 7, test q352 (boxFor q352) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots353 : ∀ s : Fin 7, test q353 (boxFor q353) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots354 : ∀ s : Fin 7, test q354 (boxFor q354) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_24 (q : Key) (hq : q ∈ block125_24) : Pass q := by
  simp only [block125_24,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots345 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots346 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots347 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots348 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots349 s⟩))
  · exact Or.inl empty350
  · exact Or.inl empty351
  · exact Or.inr (Or.inl (fun s => ⟨_,roots352 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots353 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots354 s⟩))

theorem roots355 : ∀ s : Fin 7, test q355 (boxFor q355) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots356 : ∀ s : Fin 7, test q356 (boxFor q356) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots357 : ∀ s : Fin 7, test q357 (boxFor q357) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots358 : ∀ s : Fin 7, test q358 (boxFor q358) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots359 : ∀ s : Fin 7, test q359 (boxFor q359) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots360 : ∀ s : Fin 7, test q360 (boxFor q360) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots361 : ∀ s : Fin 7, test q361 (boxFor q361) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots362 : ∀ s : Fin 7, test q362 (boxFor q362) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots363 : ∀ s : Fin 7, test q363 (boxFor q363) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots364 : ∀ s : Fin 7, test q364 (boxFor q364) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_25 (q : Key) (hq : q ∈ block125_25) : Pass q := by
  simp only [block125_25,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots355 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots356 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots357 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots358 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots359 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots360 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots361 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots362 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots363 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots364 s⟩))

theorem roots365 : ∀ s : Fin 7, test q365 (boxFor q365) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots366 : ∀ s : Fin 7, test q366 (boxFor q366) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots367 : ∀ s : Fin 7, test q367 (boxFor q367) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_26 (q : Key) (hq : q ∈ block125_26) : Pass q := by
  simp only [block125_26,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots365 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots366 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots367 s⟩))

#check roots335
#check empty336
#check empty337
#check empty338
#check empty339
#check roots340
#check roots341
#check roots342
#check roots343
#check roots344
#check pass125_23
#check roots345
#check roots346
#check roots347
#check roots348
#check roots349
#check empty350
#check empty351
#check roots352
#check roots353
#check roots354
#check pass125_24
#check roots355
#check roots356
#check roots357
#check roots358
#check roots359
#check roots360
#check roots361
#check roots362
#check roots363
#check roots364
#check pass125_25
#check roots365
#check roots366
#check roots367
#check pass125_26
#print axioms roots335
#print axioms empty336
#print axioms empty337
#print axioms empty338
#print axioms empty339
#print axioms roots340
#print axioms roots341
#print axioms roots342
#print axioms roots343
#print axioms roots344
#print axioms pass125_23
#print axioms roots345
#print axioms roots346
#print axioms roots347
#print axioms roots348
#print axioms roots349
#print axioms empty350
#print axioms empty351
#print axioms roots352
#print axioms roots353
#print axioms roots354
#print axioms pass125_24
#print axioms roots355
#print axioms roots356
#print axioms roots357
#print axioms roots358
#print axioms roots359
#print axioms roots360
#print axioms roots361
#print axioms roots362
#print axioms roots363
#print axioms roots364
#print axioms pass125_25
#print axioms roots365
#print axioms roots366
#print axioms roots367
#print axioms pass125_26

end Binary73.F2E4
