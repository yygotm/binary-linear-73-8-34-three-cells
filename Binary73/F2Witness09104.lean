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

theorem roots260 : ∀ s : Fin 7, test q260 (boxFor q260) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots261 : ∀ s : Fin 7, test q261 (boxFor q261) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots262 : ∀ s : Fin 7, test q262 (boxFor q262) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots263 : ∀ s : Fin 7, test q263 (boxFor q263) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots264 : ∀ s : Fin 7, test q264 (boxFor q264) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots265 : ∀ s : Fin 7, test q265 (boxFor q265) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots266 : ∀ s : Fin 7, test q266 (boxFor q266) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots267 : ∀ s : Fin 7, test q267 (boxFor q267) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots268 : ∀ s : Fin 7, test q268 (boxFor q268) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots269 : ∀ s : Fin 7, test q269 (boxFor q269) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass26 (q : Key) (hq : q ∈ block26) : Pass q := by
  simp only [block26,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots260 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots261 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots262 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots263 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots264 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots265 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots266 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots267 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots268 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots269 s⟩))

theorem roots270 : ∀ s : Fin 7, test q270 (boxFor q270) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots271 : ∀ s : Fin 7, test q271 (boxFor q271) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots272 : ∀ s : Fin 7, test q272 (boxFor q272) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots273 : ∀ s : Fin 7, test q273 (boxFor q273) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots274 : ∀ s : Fin 7, test q274 (boxFor q274) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots275 : ∀ s : Fin 7, test q275 (boxFor q275) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots276 : ∀ s : Fin 7, test q276 (boxFor q276) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots277 : ∀ s : Fin 7, test q277 (boxFor q277) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots278 : ∀ s : Fin 7, test q278 (boxFor q278) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots279 : ∀ s : Fin 7, test q279 (boxFor q279) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass27 (q : Key) (hq : q ∈ block27) : Pass q := by
  simp only [block27,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots270 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots271 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots272 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots273 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots274 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots275 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots276 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots277 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots278 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots279 s⟩))

theorem roots280 : ∀ s : Fin 7, test q280 (boxFor q280) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots281 : ∀ s : Fin 7, test q281 (boxFor q281) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots282 : ∀ s : Fin 7, test q282 (boxFor q282) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots283 : ∀ s : Fin 7, test q283 (boxFor q283) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots284 : ∀ s : Fin 7, test q284 (boxFor q284) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots285 : ∀ s : Fin 7, test q285 (boxFor q285) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots286 : ∀ s : Fin 7, test q286 (boxFor q286) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots287 : ∀ s : Fin 7, test q287 (boxFor q287) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots288 : ∀ s : Fin 7, test q288 (boxFor q288) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots289 : ∀ s : Fin 7, test q289 (boxFor q289) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel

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


#check roots260
#check roots261
#check roots262
#check roots263
#check roots264
#check roots265
#check roots266
#check roots267
#check roots268
#check roots269
#check pass26
#check roots270
#check roots271
#check roots272
#check roots273
#check roots274
#check roots275
#check roots276
#check roots277
#check roots278
#check roots279
#check pass27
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
#print axioms roots260
#print axioms roots261
#print axioms roots262
#print axioms roots263
#print axioms roots264
#print axioms roots265
#print axioms roots266
#print axioms roots267
#print axioms roots268
#print axioms roots269
#print axioms pass26
#print axioms roots270
#print axioms roots271
#print axioms roots272
#print axioms roots273
#print axioms roots274
#print axioms roots275
#print axioms roots276
#print axioms roots277
#print axioms roots278
#print axioms roots279
#print axioms pass27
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

end Binary73.F2E5
