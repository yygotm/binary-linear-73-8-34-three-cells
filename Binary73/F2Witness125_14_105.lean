import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots484 : ∀ s : Fin 7, test q484 (boxFor q484) s
    ((![Route.ee 7 10,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots485 : ∀ s : Fin 7, test q485 (boxFor q485) s
    ((![Route.ee 7 10,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots486 : ∀ s : Fin 7, test q486 (boxFor q486) s
    ((![Route.ee 7 10,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots487 : ∀ s : Fin 7, test q487 (boxFor q487) s
    ((![Route.ee 7 10,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots488 : ∀ s : Fin 7, test q488 (boxFor q488) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots489 : ∀ s : Fin 7, test q489 (boxFor q489) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots490 : ∀ s : Fin 7, test q490 (boxFor q490) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots491 : ∀ s : Fin 7, test q491 (boxFor q491) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots492 : ∀ s : Fin 7, test q492 (boxFor q492) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots493 : ∀ s : Fin 7, test q493 (boxFor q493) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_46 (q : Key) (hq : q ∈ block125_46) : Pass q := by
  simp only [block125_46,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots484 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots485 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots486 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots487 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots488 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots489 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots490 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots491 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots492 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots493 s⟩))

theorem roots494 : ∀ s : Fin 7, test q494 (boxFor q494) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots495 : ∀ s : Fin 7, test q495 (boxFor q495) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots496 : ∀ s : Fin 7, test q496 (boxFor q496) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots497 : ∀ s : Fin 7, test q497 (boxFor q497) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots498 : ∀ s : Fin 7, test q498 (boxFor q498) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots499 : ∀ s : Fin 7, test q499 (boxFor q499) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots500 : ∀ s : Fin 7, test q500 (boxFor q500) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots501 : ∀ s : Fin 7, test q501 (boxFor q501) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots502 : ∀ s : Fin 7, test q502 (boxFor q502) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots503 : ∀ s : Fin 7, test q503 (boxFor q503) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_47 (q : Key) (hq : q ∈ block125_47) : Pass q := by
  simp only [block125_47,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots494 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots495 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots496 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots497 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots498 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots499 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots500 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots501 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots502 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots503 s⟩))

theorem roots504 : ∀ s : Fin 7, test q504 (boxFor q504) s
    ((![Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots505 : ∀ s : Fin 7, test q505 (boxFor q505) s
    ((![Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots506 : ∀ s : Fin 7, test q506 (boxFor q506) s
    ((![Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots507 : ∀ s : Fin 7, test q507 (boxFor q507) s
    ((![Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots508 : ∀ s : Fin 7, test q508 (boxFor q508) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots509 : ∀ s : Fin 7, test q509 (boxFor q509) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots510 : ∀ s : Fin 7, test q510 (boxFor q510) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots511 : ∀ s : Fin 7, test q511 (boxFor q511) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots512 : ∀ s : Fin 7, test q512 (boxFor q512) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots513 : ∀ s : Fin 7, test q513 (boxFor q513) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_48 (q : Key) (hq : q ∈ block125_48) : Pass q := by
  simp only [block125_48,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots504 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots505 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots506 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots507 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots508 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots509 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots510 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots511 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots512 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots513 s⟩))

#check roots484
#check roots485
#check roots486
#check roots487
#check roots488
#check roots489
#check roots490
#check roots491
#check roots492
#check roots493
#check pass125_46
#check roots494
#check roots495
#check roots496
#check roots497
#check roots498
#check roots499
#check roots500
#check roots501
#check roots502
#check roots503
#check pass125_47
#check roots504
#check roots505
#check roots506
#check roots507
#check roots508
#check roots509
#check roots510
#check roots511
#check roots512
#check roots513
#check pass125_48
#print axioms roots484
#print axioms roots485
#print axioms roots486
#print axioms roots487
#print axioms roots488
#print axioms roots489
#print axioms roots490
#print axioms roots491
#print axioms roots492
#print axioms roots493
#print axioms pass125_46
#print axioms roots494
#print axioms roots495
#print axioms roots496
#print axioms roots497
#print axioms roots498
#print axioms roots499
#print axioms roots500
#print axioms roots501
#print axioms roots502
#print axioms roots503
#print axioms pass125_47
#print axioms roots504
#print axioms roots505
#print axioms roots506
#print axioms roots507
#print axioms roots508
#print axioms roots509
#print axioms roots510
#print axioms roots511
#print axioms roots512
#print axioms roots513
#print axioms pass125_48

end Binary73.F2E4
