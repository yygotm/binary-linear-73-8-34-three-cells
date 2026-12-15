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

theorem roots310 : ∀ s : Fin 7, test q310 (boxFor q310) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots311 : ∀ s : Fin 7, test q311 (boxFor q311) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots312 : ∀ s : Fin 7, test q312 (boxFor q312) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots313 : ∀ s : Fin 7, test q313 (boxFor q313) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots314 : ∀ s : Fin 7, test q314 (boxFor q314) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots315 : ∀ s : Fin 7, test q315 (boxFor q315) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots316 : ∀ s : Fin 7, test q316 (boxFor q316) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots317 : ∀ s : Fin 7, test q317 (boxFor q317) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots318 : ∀ s : Fin 7, test q318 (boxFor q318) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots319 : ∀ s : Fin 7, test q319 (boxFor q319) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass31 (q : Key) (hq : q ∈ block31) : Pass q := by
  simp only [block31,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots310 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots311 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots312 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots313 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots314 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots315 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots316 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots317 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots318 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots319 s⟩))

theorem roots320 : ∀ s : Fin 7, test q320 (boxFor q320) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots321 : ∀ s : Fin 7, test q321 (boxFor q321) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.joint 2,Route.joint 2,Route.joint 2,Route.joint 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots322 : ∀ s : Fin 7, test q322 (boxFor q322) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots323 : ∀ s : Fin 7, test q323 (boxFor q323) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots324 : ∀ s : Fin 7, test q324 (boxFor q324) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots325 : ∀ s : Fin 7, test q325 (boxFor q325) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots326 : ∀ s : Fin 7, test q326 (boxFor q326) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots327 : ∀ s : Fin 7, test q327 (boxFor q327) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots328 : ∀ s : Fin 7, test q328 (boxFor q328) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots329 : ∀ s : Fin 7, test q329 (boxFor q329) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel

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
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots331 : ∀ s : Fin 7, test q331 (boxFor q331) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots332 : ∀ s : Fin 7, test q332 (boxFor q332) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots333 : ∀ s : Fin 7, test q333 (boxFor q333) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots334 : ∀ s : Fin 7, test q334 (boxFor q334) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots335 : ∀ s : Fin 7, test q335 (boxFor q335) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots336 : ∀ s : Fin 7, test q336 (boxFor q336) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots337 : ∀ s : Fin 7, test q337 (boxFor q337) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots338 : ∀ s : Fin 7, test q338 (boxFor q338) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots339 : ∀ s : Fin 7, test q339 (boxFor q339) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass33 (q : Key) (hq : q ∈ block33) : Pass q := by
  simp only [block33,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots330 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots331 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots332 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots333 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots334 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots335 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots336 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots337 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots338 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots339 s⟩))


#check roots310
#check roots311
#check roots312
#check roots313
#check roots314
#check roots315
#check roots316
#check roots317
#check roots318
#check roots319
#check pass31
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
#check roots336
#check roots337
#check roots338
#check roots339
#check pass33
#print axioms roots310
#print axioms roots311
#print axioms roots312
#print axioms roots313
#print axioms roots314
#print axioms roots315
#print axioms roots316
#print axioms roots317
#print axioms roots318
#print axioms roots319
#print axioms pass31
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
#print axioms roots336
#print axioms roots337
#print axioms roots338
#print axioms roots339
#print axioms pass33

end Binary73.F2E6
