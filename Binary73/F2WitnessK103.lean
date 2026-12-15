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

theorem roots280 : ∀ s : Fin 7, test q280 (boxFor q280) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots281 : ∀ s : Fin 7, test q281 (boxFor q281) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots282 : ∀ s : Fin 7, test q282 (boxFor q282) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots283 : ∀ s : Fin 7, test q283 (boxFor q283) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots284 : ∀ s : Fin 7, test q284 (boxFor q284) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots285 : ∀ s : Fin 7, test q285 (boxFor q285) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots286 : ∀ s : Fin 7, test q286 (boxFor q286) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots287 : ∀ s : Fin 7, test q287 (boxFor q287) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots288 : ∀ s : Fin 7, test q288 (boxFor q288) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots289 : ∀ s : Fin 7, test q289 (boxFor q289) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass28 (q : Key) (hq : q ∈ block28) : Pass q := by
  simp only [block28,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots280 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots281 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots282 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots283 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots284 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots285 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots286 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots287 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots288 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots289 s⟩))

theorem roots290 : ∀ s : Fin 7, test q290 (boxFor q290) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots291 : ∀ s : Fin 7, test q291 (boxFor q291) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots292 : ∀ s : Fin 7, test q292 (boxFor q292) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots293 : ∀ s : Fin 7, test q293 (boxFor q293) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots294 : ∀ s : Fin 7, test q294 (boxFor q294) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots295 : ∀ s : Fin 7, test q295 (boxFor q295) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots296 : ∀ s : Fin 7, test q296 (boxFor q296) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots297 : ∀ s : Fin 7, test q297 (boxFor q297) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots298 : ∀ s : Fin 7, test q298 (boxFor q298) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots299 : ∀ s : Fin 7, test q299 (boxFor q299) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass29 (q : Key) (hq : q ∈ block29) : Pass q := by
  simp only [block29,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots290 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots291 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots292 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots293 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots294 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots295 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots296 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots297 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots298 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots299 s⟩))

theorem roots300 : ∀ s : Fin 7, test q300 (boxFor q300) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots301 : ∀ s : Fin 7, test q301 (boxFor q301) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots302 : ∀ s : Fin 7, test q302 (boxFor q302) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots303 : ∀ s : Fin 7, test q303 (boxFor q303) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots304 : ∀ s : Fin 7, test q304 (boxFor q304) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots305 : ∀ s : Fin 7, test q305 (boxFor q305) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots306 : ∀ s : Fin 7, test q306 (boxFor q306) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots307 : ∀ s : Fin 7, test q307 (boxFor q307) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots308 : ∀ s : Fin 7, test q308 (boxFor q308) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots309 : ∀ s : Fin 7, test q309 (boxFor q309) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass30 (q : Key) (hq : q ∈ block30) : Pass q := by
  simp only [block30,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots300 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots301 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots302 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots303 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots304 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots305 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots306 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots307 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots308 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots309 s⟩))


#check roots280
#check roots281
#check roots282
#check roots283
#check roots284
#check roots285
#check roots286
#check roots287
#check roots288
#check roots289
#check pass28
#check roots290
#check roots291
#check roots292
#check roots293
#check roots294
#check roots295
#check roots296
#check roots297
#check roots298
#check roots299
#check pass29
#check roots300
#check roots301
#check roots302
#check roots303
#check roots304
#check roots305
#check roots306
#check roots307
#check roots308
#check roots309
#check pass30
#print axioms roots280
#print axioms roots281
#print axioms roots282
#print axioms roots283
#print axioms roots284
#print axioms roots285
#print axioms roots286
#print axioms roots287
#print axioms roots288
#print axioms roots289
#print axioms pass28
#print axioms roots290
#print axioms roots291
#print axioms roots292
#print axioms roots293
#print axioms roots294
#print axioms roots295
#print axioms roots296
#print axioms roots297
#print axioms roots298
#print axioms roots299
#print axioms pass29
#print axioms roots300
#print axioms roots301
#print axioms roots302
#print axioms roots303
#print axioms roots304
#print axioms roots305
#print axioms roots306
#print axioms roots307
#print axioms roots308
#print axioms roots309
#print axioms pass30

end Binary73.F2E6
