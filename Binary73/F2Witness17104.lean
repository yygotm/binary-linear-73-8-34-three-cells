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

theorem roots500 : ∀ s : Fin 7, test q500 (boxFor q500) s
    ((![Route.ue 13,Route.ue 13,Route.fromE 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots501 : ∀ s : Fin 7, test q501 (boxFor q501) s
    ((![Route.ue 13,Route.ue 13,Route.fromE 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots502 : ∀ s : Fin 7, test q502 (boxFor q502) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots503 : ∀ s : Fin 7, test q503 (boxFor q503) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots504 : ∀ s : Fin 7, test q504 (boxFor q504) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots505 : ∀ s : Fin 7, test q505 (boxFor q505) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots506 : ∀ s : Fin 7, test q506 (boxFor q506) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots507 : ∀ s : Fin 7, test q507 (boxFor q507) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots508 : ∀ s : Fin 7, test q508 (boxFor q508) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots509 : ∀ s : Fin 7, test q509 (boxFor q509) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass50 (q : Key) (hq : q ∈ block50) : Pass q := by
  simp only [block50,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots500 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots501 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots502 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots503 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots504 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots505 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots506 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots507 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots508 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots509 s⟩))

theorem empty510 : boxFor q510 4 = [] := by decide +kernel
theorem empty511 : boxFor q511 4 = [] := by decide +kernel
theorem empty512 : boxFor q512 4 = [] := by decide +kernel
theorem empty513 : boxFor q513 4 = [] := by decide +kernel
theorem empty514 : boxFor q514 4 = [] := by decide +kernel
theorem empty515 : boxFor q515 4 = [] := by decide +kernel
theorem empty516 : boxFor q516 4 = [] := by decide +kernel
theorem empty517 : boxFor q517 4 = [] := by decide +kernel
theorem empty518 : boxFor q518 4 = [] := by decide +kernel
theorem empty519 : boxFor q519 4 = [] := by decide +kernel

theorem pass51 (q : Key) (hq : q ∈ block51) : Pass q := by
  simp only [block51,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty510
  · exact Or.inl empty511
  · exact Or.inl empty512
  · exact Or.inl empty513
  · exact Or.inl empty514
  · exact Or.inl empty515
  · exact Or.inl empty516
  · exact Or.inl empty517
  · exact Or.inl empty518
  · exact Or.inl empty519

theorem empty520 : boxFor q520 4 = [] := by decide +kernel
theorem empty521 : boxFor q521 4 = [] := by decide +kernel
theorem empty522 : boxFor q522 4 = [] := by decide +kernel
theorem empty523 : boxFor q523 4 = [] := by decide +kernel
theorem empty524 : boxFor q524 4 = [] := by decide +kernel
theorem empty525 : boxFor q525 4 = [] := by decide +kernel
theorem roots526 : ∀ s : Fin 7, test q526 (boxFor q526) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots527 : ∀ s : Fin 7, test q527 (boxFor q527) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots528 : ∀ s : Fin 7, test q528 (boxFor q528) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 4 5,Route.fe 4 5,Route.fe 4 5,Route.fe 14 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots529 : ∀ s : Fin 7, test q529 (boxFor q529) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 4 5,Route.fe 4 5,Route.fe 4 5,Route.fe 14 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass52 (q : Key) (hq : q ∈ block52) : Pass q := by
  simp only [block52,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty520
  · exact Or.inl empty521
  · exact Or.inl empty522
  · exact Or.inl empty523
  · exact Or.inl empty524
  · exact Or.inl empty525
  · exact Or.inr (Or.inl (fun s => ⟨_,roots526 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots527 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots528 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots529 s⟩))


#check roots500
#check roots501
#check roots502
#check roots503
#check roots504
#check roots505
#check roots506
#check roots507
#check roots508
#check roots509
#check pass50
#check empty510
#check empty511
#check empty512
#check empty513
#check empty514
#check empty515
#check empty516
#check empty517
#check empty518
#check empty519
#check pass51
#check empty520
#check empty521
#check empty522
#check empty523
#check empty524
#check empty525
#check roots526
#check roots527
#check roots528
#check roots529
#check pass52
#print axioms roots500
#print axioms roots501
#print axioms roots502
#print axioms roots503
#print axioms roots504
#print axioms roots505
#print axioms roots506
#print axioms roots507
#print axioms roots508
#print axioms roots509
#print axioms pass50
#print axioms empty510
#print axioms empty511
#print axioms empty512
#print axioms empty513
#print axioms empty514
#print axioms empty515
#print axioms empty516
#print axioms empty517
#print axioms empty518
#print axioms empty519
#print axioms pass51
#print axioms empty520
#print axioms empty521
#print axioms empty522
#print axioms empty523
#print axioms empty524
#print axioms empty525
#print axioms roots526
#print axioms roots527
#print axioms roots528
#print axioms roots529
#print axioms pass52

end Binary73.F2E5
