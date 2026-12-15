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

theorem roots380 : ∀ s : Fin 7, test q380 (boxFor q380) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots381 : ∀ s : Fin 7, test q381 (boxFor q381) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots382 : ∀ s : Fin 7, test q382 (boxFor q382) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots383 : ∀ s : Fin 7, test q383 (boxFor q383) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots384 : ∀ s : Fin 7, test q384 (boxFor q384) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots385 : ∀ s : Fin 7, test q385 (boxFor q385) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots386 : ∀ s : Fin 7, test q386 (boxFor q386) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots387 : ∀ s : Fin 7, test q387 (boxFor q387) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots388 : ∀ s : Fin 7, test q388 (boxFor q388) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots389 : ∀ s : Fin 7, test q389 (boxFor q389) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass38 (q : Key) (hq : q ∈ block38) : Pass q := by
  simp only [block38,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots380 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots381 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots382 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots383 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots384 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots385 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots386 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots387 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots388 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots389 s⟩))

theorem roots390 : ∀ s : Fin 7, test q390 (boxFor q390) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots391 : ∀ s : Fin 7, test q391 (boxFor q391) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots392 : ∀ s : Fin 7, test q392 (boxFor q392) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots393 : ∀ s : Fin 7, test q393 (boxFor q393) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots394 : ∀ s : Fin 7, test q394 (boxFor q394) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots395 : ∀ s : Fin 7, test q395 (boxFor q395) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty396 : boxFor q396 4 = [] := by decide +kernel
theorem empty397 : boxFor q397 4 = [] := by decide +kernel
theorem empty398 : boxFor q398 4 = [] := by decide +kernel
theorem empty399 : boxFor q399 4 = [] := by decide +kernel

theorem pass39 (q : Key) (hq : q ∈ block39) : Pass q := by
  simp only [block39,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots390 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots391 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots392 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots393 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots394 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots395 s⟩))
  · exact Or.inl empty396
  · exact Or.inl empty397
  · exact Or.inl empty398
  · exact Or.inl empty399

theorem roots400 : ∀ s : Fin 7, test q400 (boxFor q400) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots401 : ∀ s : Fin 7, test q401 (boxFor q401) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots402 : ∀ s : Fin 7, test q402 (boxFor q402) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots403 : ∀ s : Fin 7, test q403 (boxFor q403) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots404 : ∀ s : Fin 7, test q404 (boxFor q404) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 12 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots405 : ∀ s : Fin 7, test q405 (boxFor q405) s
    ((![Route.ue 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 0 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots406 : ∀ s : Fin 7, test q406 (boxFor q406) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 12 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots407 : ∀ s : Fin 7, test q407 (boxFor q407) s
    ((![Route.ue 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 0 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots408 : ∀ s : Fin 7, test q408 (boxFor q408) s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots409 : ∀ s : Fin 7, test q409 (boxFor q409) s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass40 (q : Key) (hq : q ∈ block40) : Pass q := by
  simp only [block40,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots400 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots401 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots402 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots403 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots404 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots405 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots406 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots407 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots408 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots409 s⟩))


#check roots380
#check roots381
#check roots382
#check roots383
#check roots384
#check roots385
#check roots386
#check roots387
#check roots388
#check roots389
#check pass38
#check roots390
#check roots391
#check roots392
#check roots393
#check roots394
#check roots395
#check empty396
#check empty397
#check empty398
#check empty399
#check pass39
#check roots400
#check roots401
#check roots402
#check roots403
#check roots404
#check roots405
#check roots406
#check roots407
#check roots408
#check roots409
#check pass40
#print axioms roots380
#print axioms roots381
#print axioms roots382
#print axioms roots383
#print axioms roots384
#print axioms roots385
#print axioms roots386
#print axioms roots387
#print axioms roots388
#print axioms roots389
#print axioms pass38
#print axioms roots390
#print axioms roots391
#print axioms roots392
#print axioms roots393
#print axioms roots394
#print axioms roots395
#print axioms empty396
#print axioms empty397
#print axioms empty398
#print axioms empty399
#print axioms pass39
#print axioms roots400
#print axioms roots401
#print axioms roots402
#print axioms roots403
#print axioms roots404
#print axioms roots405
#print axioms roots406
#print axioms roots407
#print axioms roots408
#print axioms roots409
#print axioms pass40

end Binary73.F2E5
