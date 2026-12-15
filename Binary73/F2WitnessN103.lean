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

theorem roots370 : ∀ s : Fin 7, test q370 (boxFor q370) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots371 : ∀ s : Fin 7, test q371 (boxFor q371) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots372 : ∀ s : Fin 7, test q372 (boxFor q372) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots373 : ∀ s : Fin 7, test q373 (boxFor q373) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots374 : ∀ s : Fin 7, test q374 (boxFor q374) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots375 : ∀ s : Fin 7, test q375 (boxFor q375) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots376 : ∀ s : Fin 7, test q376 (boxFor q376) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots377 : ∀ s : Fin 7, test q377 (boxFor q377) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty378 : boxFor q378 4 = [] := by decide +kernel
theorem empty379 : boxFor q379 4 = [] := by decide +kernel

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
  · exact Or.inl empty378
  · exact Or.inl empty379

theorem left380 : ∀ s : Fin 7, test q380 (pinned q380 [3,1,2,1,2,2,3]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem right380 : ∀ s : Fin 7, test q380 (pinned q380 [2,1,3,1,3,2,2]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem split380 : Pass q380 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q380).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,left380 s⟩
  · exact fun s => ⟨_,right380 s⟩
theorem left381 : ∀ s : Fin 7, test q381 (pinned q381 [3,2,3,1,2,1,2]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem right381 : ∀ s : Fin 7, test q381 (pinned q381 [2,2,2,1,1,1,1]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem split381 : Pass q381 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q381).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,left381 s⟩
  · exact fun s => ⟨_,right381 s⟩
theorem roots382 : ∀ s : Fin 7, test q382 (boxFor q382) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots383 : ∀ s : Fin 7, test q383 (boxFor q383) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots384 : ∀ s : Fin 7, test q384 (boxFor q384) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots385 : ∀ s : Fin 7, test q385 (boxFor q385) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty386 : boxFor q386 4 = [] := by decide +kernel
theorem empty387 : boxFor q387 4 = [] := by decide +kernel
theorem left388 : ∀ s : Fin 7, test q388 (pinned q388 [3,1,2,2,3,1,2]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem right388 : ∀ s : Fin 7, test q388 (pinned q388 [2,1,3,2,2,1,3]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem split388 : Pass q388 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q388).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,left388 s⟩
  · exact fun s => ⟨_,right388 s⟩
theorem left389 : ∀ s : Fin 7, test q389 (pinned q389 [3,2,3,1,2,1,2]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem right389 : ∀ s : Fin 7, test q389 (pinned q389 [2,2,2,1,1,1,1]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem split389 : Pass q389 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q389).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,left389 s⟩
  · exact fun s => ⟨_,right389 s⟩

theorem pass38 (q : Key) (hq : q ∈ block38) : Pass q := by
  simp only [block38,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split380
  · exact split381
  · exact Or.inr (Or.inl (fun s => ⟨_,roots382 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots383 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots384 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots385 s⟩))
  · exact Or.inl empty386
  · exact Or.inl empty387
  · exact split388
  · exact split389


#check roots370
#check roots371
#check roots372
#check roots373
#check roots374
#check roots375
#check roots376
#check roots377
#check empty378
#check empty379
#check pass37
#check left380
#check right380
#check split380
#check left381
#check right381
#check split381
#check roots382
#check roots383
#check roots384
#check roots385
#check empty386
#check empty387
#check left388
#check right388
#check split388
#check left389
#check right389
#check split389
#check pass38
#print axioms roots370
#print axioms roots371
#print axioms roots372
#print axioms roots373
#print axioms roots374
#print axioms roots375
#print axioms roots376
#print axioms roots377
#print axioms empty378
#print axioms empty379
#print axioms pass37
#print axioms left380
#print axioms right380
#print axioms split380
#print axioms left381
#print axioms right381
#print axioms split381
#print axioms roots382
#print axioms roots383
#print axioms roots384
#print axioms roots385
#print axioms empty386
#print axioms empty387
#print axioms left388
#print axioms right388
#print axioms split388
#print axioms left389
#print axioms right389
#print axioms split389
#print axioms pass38

end Binary73.F2E6
