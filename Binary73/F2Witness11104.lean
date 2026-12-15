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

theorem roots320 : ∀ s : Fin 7, test q320 (boxFor q320) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots321 : ∀ s : Fin 7, test q321 (boxFor q321) s
    ((![Route.ue 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots322 : ∀ s : Fin 7, test q322 (boxFor q322) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots323 : ∀ s : Fin 7, test q323 (boxFor q323) s
    ((![Route.ue 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots324 : ∀ s : Fin 7, test q324 (boxFor q324) s
    ((![Route.ue 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots325 : ∀ s : Fin 7, test q325 (boxFor q325) s
    ((![Route.ue 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots326 : ∀ s : Fin 7, test q326 (boxFor q326) s
    ((![Route.ue 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots327 : ∀ s : Fin 7, test q327 (boxFor q327) s
    ((![Route.ue 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots328 : ∀ s : Fin 7, test q328 (boxFor q328) s
    ((![Route.ue 13,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots329 : ∀ s : Fin 7, test q329 (boxFor q329) s
    ((![Route.ue 13,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass32 (q : Key) (hq : q ∈ block32) : Pass q := by
  simp only [block32,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots320 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots321 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots322 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots323 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots324 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots325 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots326 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots327 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots328 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots329 s⟩))

theorem roots330 : ∀ s : Fin 7, test q330 (boxFor q330) s
    ((![Route.ue 13,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots331 : ∀ s : Fin 7, test q331 (boxFor q331) s
    ((![Route.ue 13,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots332 : ∀ s : Fin 7, test q332 (boxFor q332) s
    ((![Route.ue 1,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 1,Route.fromE 6,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots333 : ∀ s : Fin 7, test q333 (boxFor q333) s
    ((![Route.ue 1,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 1,Route.fromE 6,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots334 : ∀ s : Fin 7, test q334 (boxFor q334) s
    ((![Route.ue 1,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 1,Route.fromE 6,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots335 : ∀ s : Fin 7, test q335 (boxFor q335) s
    ((![Route.ue 1,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 1,Route.fromE 6,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty336 : boxFor q336 4 = [] := by decide +kernel
theorem empty337 : boxFor q337 4 = [] := by decide +kernel
theorem empty338 : boxFor q338 4 = [] := by decide +kernel
theorem empty339 : boxFor q339 4 = [] := by decide +kernel

theorem pass33 (q : Key) (hq : q ∈ block33) : Pass q := by
  simp only [block33,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots330 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots331 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots332 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots333 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots334 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots335 s⟩))
  · exact Or.inl empty336
  · exact Or.inl empty337
  · exact Or.inl empty338
  · exact Or.inl empty339

theorem empty340 : boxFor q340 4 = [] := by decide +kernel
theorem empty341 : boxFor q341 4 = [] := by decide +kernel
theorem empty342 : boxFor q342 4 = [] := by decide +kernel
theorem empty343 : boxFor q343 4 = [] := by decide +kernel
theorem roots344 : ∀ s : Fin 7, test q344 (boxFor q344) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots345 : ∀ s : Fin 7, test q345 (boxFor q345) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots346 : ∀ s : Fin 7, test q346 (boxFor q346) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots347 : ∀ s : Fin 7, test q347 (boxFor q347) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty348 : boxFor q348 4 = [] := by decide +kernel
theorem empty349 : boxFor q349 4 = [] := by decide +kernel

theorem pass34 (q : Key) (hq : q ∈ block34) : Pass q := by
  simp only [block34,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty340
  · exact Or.inl empty341
  · exact Or.inl empty342
  · exact Or.inl empty343
  · exact Or.inr (Or.inl (fun s => ⟨_,roots344 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots345 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots346 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots347 s⟩))
  · exact Or.inl empty348
  · exact Or.inl empty349


#check roots320
#check roots321
#check roots322
#check roots323
#check roots324
#check roots325
#check roots326
#check roots327
#check roots328
#check roots329
#check pass32
#check roots330
#check roots331
#check roots332
#check roots333
#check roots334
#check roots335
#check empty336
#check empty337
#check empty338
#check empty339
#check pass33
#check empty340
#check empty341
#check empty342
#check empty343
#check roots344
#check roots345
#check roots346
#check roots347
#check empty348
#check empty349
#check pass34
#print axioms roots320
#print axioms roots321
#print axioms roots322
#print axioms roots323
#print axioms roots324
#print axioms roots325
#print axioms roots326
#print axioms roots327
#print axioms roots328
#print axioms roots329
#print axioms pass32
#print axioms roots330
#print axioms roots331
#print axioms roots332
#print axioms roots333
#print axioms roots334
#print axioms roots335
#print axioms empty336
#print axioms empty337
#print axioms empty338
#print axioms empty339
#print axioms pass33
#print axioms empty340
#print axioms empty341
#print axioms empty342
#print axioms empty343
#print axioms roots344
#print axioms roots345
#print axioms roots346
#print axioms roots347
#print axioms empty348
#print axioms empty349
#print axioms pass34

end Binary73.F2E5
