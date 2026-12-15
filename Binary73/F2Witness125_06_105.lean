import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem empty305 : boxFor q305 4 = [] := by decide +kernel
theorem roots306 : ∀ s : Fin 7, test q306 (boxFor q306) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots307 : ∀ s : Fin 7, test q307 (boxFor q307) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots308 : ∀ s : Fin 7, test q308 (boxFor q308) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots309 : ∀ s : Fin 7, test q309 (boxFor q309) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots310 : ∀ s : Fin 7, test q310 (boxFor q310) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots311 : ∀ s : Fin 7, test q311 (boxFor q311) s
    ((![Route.fromE 10,Route.fromE 7,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots312 : ∀ s : Fin 7, test q312 (boxFor q312) s
    ((![Route.fromE 10,Route.fromE 7,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots313 : ∀ s : Fin 7, test q313 (boxFor q313) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots314 : ∀ s : Fin 7, test q314 (boxFor q314) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_20 (q : Key) (hq : q ∈ block125_20) : Pass q := by
  simp only [block125_20,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty305
  · exact Or.inr (Or.inl (fun s => ⟨_,roots306 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots307 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots308 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots309 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots310 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots311 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots312 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots313 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots314 s⟩))

theorem roots315 : ∀ s : Fin 7, test q315 (boxFor q315) s
    ((![Route.fromE 10,Route.fromE 7,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots316 : ∀ s : Fin 7, test q316 (boxFor q316) s
    ((![Route.fromE 10,Route.fromE 7,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots317 : ∀ s : Fin 7, test q317 (boxFor q317) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty318 : boxFor q318 4 = [] := by decide +kernel
theorem empty319 : boxFor q319 4 = [] := by decide +kernel
theorem roots320 : ∀ s : Fin 7, test q320 (boxFor q320) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots321 : ∀ s : Fin 7, test q321 (boxFor q321) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty322 : boxFor q322 4 = [] := by decide +kernel
theorem empty323 : boxFor q323 4 = [] := by decide +kernel
theorem empty324 : boxFor q324 4 = [] := by decide +kernel

theorem pass125_21 (q : Key) (hq : q ∈ block125_21) : Pass q := by
  simp only [block125_21,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots315 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots316 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots317 s⟩))
  · exact Or.inl empty318
  · exact Or.inl empty319
  · exact Or.inr (Or.inl (fun s => ⟨_,roots320 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots321 s⟩))
  · exact Or.inl empty322
  · exact Or.inl empty323
  · exact Or.inl empty324

theorem empty325 : boxFor q325 4 = [] := by decide +kernel
theorem roots326 : ∀ s : Fin 7, test q326 (boxFor q326) s
    ((![Route.ee 8 15,Route.fromE 8,Route.ee 8 15,Route.ee 8 15,Route.ee 8 15,Route.ee 8 15,Route.ee 8 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots327 : ∀ s : Fin 7, test q327 (boxFor q327) s
    ((![Route.fromE 15,Route.fromE 8,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots328 : ∀ s : Fin 7, test q328 (boxFor q328) s
    ((![Route.ee 2 15,Route.fromE 8,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots329 : ∀ s : Fin 7, test q329 (boxFor q329) s
    ((![Route.ee 2 15,Route.fromE 8,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots330 : ∀ s : Fin 7, test q330 (boxFor q330) s
    ((![Route.fromE 15,Route.fromE 8,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots331 : ∀ s : Fin 7, test q331 (boxFor q331) s
    ((![Route.fromE 15,Route.fromE 8,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots332 : ∀ s : Fin 7, test q332 (boxFor q332) s
    ((![Route.ee 8 15,Route.fromE 8,Route.ee 8 15,Route.ee 8 15,Route.ee 8 15,Route.ee 8 15,Route.ee 8 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots333 : ∀ s : Fin 7, test q333 (boxFor q333) s
    ((![Route.ee 2 15,Route.fromE 8,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots334 : ∀ s : Fin 7, test q334 (boxFor q334) s
    ((![Route.ee 2 15,Route.fromE 8,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_22 (q : Key) (hq : q ∈ block125_22) : Pass q := by
  simp only [block125_22,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty325
  · exact Or.inr (Or.inl (fun s => ⟨_,roots326 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots327 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots328 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots329 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots330 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots331 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots332 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots333 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots334 s⟩))

#check empty305
#check roots306
#check roots307
#check roots308
#check roots309
#check roots310
#check roots311
#check roots312
#check roots313
#check roots314
#check pass125_20
#check roots315
#check roots316
#check roots317
#check empty318
#check empty319
#check roots320
#check roots321
#check empty322
#check empty323
#check empty324
#check pass125_21
#check empty325
#check roots326
#check roots327
#check roots328
#check roots329
#check roots330
#check roots331
#check roots332
#check roots333
#check roots334
#check pass125_22
#print axioms empty305
#print axioms roots306
#print axioms roots307
#print axioms roots308
#print axioms roots309
#print axioms roots310
#print axioms roots311
#print axioms roots312
#print axioms roots313
#print axioms roots314
#print axioms pass125_20
#print axioms roots315
#print axioms roots316
#print axioms roots317
#print axioms empty318
#print axioms empty319
#print axioms roots320
#print axioms roots321
#print axioms empty322
#print axioms empty323
#print axioms empty324
#print axioms pass125_21
#print axioms empty325
#print axioms roots326
#print axioms roots327
#print axioms roots328
#print axioms roots329
#print axioms roots330
#print axioms roots331
#print axioms roots332
#print axioms roots333
#print axioms roots334
#print axioms pass125_22

end Binary73.F2E4
