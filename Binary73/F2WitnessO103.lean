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

theorem roots390 : ∀ s : Fin 7, test q390 (boxFor q390) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots391 : ∀ s : Fin 7, test q391 (boxFor q391) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots392 : ∀ s : Fin 7, test q392 (boxFor q392) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots393 : ∀ s : Fin 7, test q393 (boxFor q393) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem left394 : ∀ s : Fin 7, test q394 (pinned q394 [3,1,2,1,2,2,3]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem right394 : ∀ s : Fin 7, test q394 (pinned q394 [2,1,3,1,3,2,2]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem split394 : Pass q394 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q394).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,left394 s⟩
  · exact fun s => ⟨_,right394 s⟩
theorem left395 : ∀ s : Fin 7, test q395 (pinned q395 [3,2,3,1,2,1,2]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem right395 : ∀ s : Fin 7, test q395 (pinned q395 [2,2,2,1,1,1,1]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem split395 : Pass q395 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q395).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,left395 s⟩
  · exact fun s => ⟨_,right395 s⟩
theorem empty396 : boxFor q396 4 = [] := by decide +kernel
theorem empty397 : boxFor q397 4 = [] := by decide +kernel
theorem roots398 : ∀ s : Fin 7, test q398 (boxFor q398) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots399 : ∀ s : Fin 7, test q399 (boxFor q399) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass39 (q : Key) (hq : q ∈ block39) : Pass q := by
  simp only [block39,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots390 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots391 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots392 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots393 s⟩))
  · exact split394
  · exact split395
  · exact Or.inl empty396
  · exact Or.inl empty397
  · exact Or.inr (Or.inl (fun s => ⟨_,roots398 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots399 s⟩))

theorem roots400 : ∀ s : Fin 7, test q400 (boxFor q400) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots401 : ∀ s : Fin 7, test q401 (boxFor q401) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem left402 : ∀ s : Fin 7, test q402 (pinned q402 [3,1,2,2,3,1,2]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem right402 : ∀ s : Fin 7, test q402 (pinned q402 [2,1,3,2,2,1,3]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem split402 : Pass q402 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q402).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,left402 s⟩
  · exact fun s => ⟨_,right402 s⟩
theorem left403 : ∀ s : Fin 7, test q403 (pinned q403 [3,2,3,1,2,1,2]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem right403 : ∀ s : Fin 7, test q403 (pinned q403 [2,2,2,1,1,1,1]) s
    ((![Route.joint 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.joint 0,Route.joint 0,Route.joint 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem split403 : Pass q403 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q403).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,left403 s⟩
  · exact fun s => ⟨_,right403 s⟩
theorem empty404 : boxFor q404 4 = [] := by decide +kernel
theorem empty405 : boxFor q405 4 = [] := by decide +kernel
theorem roots406 : ∀ s : Fin 7, test q406 (boxFor q406) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots407 : ∀ s : Fin 7, test q407 (boxFor q407) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots408 : ∀ s : Fin 7, test q408 (boxFor q408) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots409 : ∀ s : Fin 7, test q409 (boxFor q409) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.joint 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass40 (q : Key) (hq : q ∈ block40) : Pass q := by
  simp only [block40,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots400 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots401 s⟩))
  · exact split402
  · exact split403
  · exact Or.inl empty404
  · exact Or.inl empty405
  · exact Or.inr (Or.inl (fun s => ⟨_,roots406 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots407 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots408 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots409 s⟩))


#check roots390
#check roots391
#check roots392
#check roots393
#check left394
#check right394
#check split394
#check left395
#check right395
#check split395
#check empty396
#check empty397
#check roots398
#check roots399
#check pass39
#check roots400
#check roots401
#check left402
#check right402
#check split402
#check left403
#check right403
#check split403
#check empty404
#check empty405
#check roots406
#check roots407
#check roots408
#check roots409
#check pass40
#print axioms roots390
#print axioms roots391
#print axioms roots392
#print axioms roots393
#print axioms left394
#print axioms right394
#print axioms split394
#print axioms left395
#print axioms right395
#print axioms split395
#print axioms empty396
#print axioms empty397
#print axioms roots398
#print axioms roots399
#print axioms pass39
#print axioms roots400
#print axioms roots401
#print axioms left402
#print axioms right402
#print axioms split402
#print axioms left403
#print axioms right403
#print axioms split403
#print axioms empty404
#print axioms empty405
#print axioms roots406
#print axioms roots407
#print axioms roots408
#print axioms roots409
#print axioms pass40

end Binary73.F2E6
