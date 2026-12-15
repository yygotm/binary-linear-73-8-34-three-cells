import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots424 : ∀ s : Fin 7, test q424 (boxFor q424) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots425 : ∀ s : Fin 7, test q425 (boxFor q425) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots426 : ∀ s : Fin 7, test q426 (boxFor q426) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots427 : ∀ s : Fin 7, test q427 (boxFor q427) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots428 : ∀ s : Fin 7, test q428 (boxFor q428) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots429 : ∀ s : Fin 7, test q429 (boxFor q429) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots430 : ∀ s : Fin 7, test q430 (boxFor q430) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots431 : ∀ s : Fin 7, test q431 (boxFor q431) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots432 : ∀ s : Fin 7, test q432 (boxFor q432) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots433 : ∀ s : Fin 7, test q433 (boxFor q433) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_40 (q : Key) (hq : q ∈ block125_40) : Pass q := by
  simp only [block125_40,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots424 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots425 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots426 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots427 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots428 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots429 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots430 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots431 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots432 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots433 s⟩))

theorem roots434 : ∀ s : Fin 7, test q434 (boxFor q434) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots435 : ∀ s : Fin 7, test q435 (boxFor q435) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots436 : ∀ s : Fin 7, test q436 (boxFor q436) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots437 : ∀ s : Fin 7, test q437 (boxFor q437) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots438 : ∀ s : Fin 7, test q438 (boxFor q438) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots439 : ∀ s : Fin 7, test q439 (boxFor q439) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots440 : ∀ s : Fin 7, test q440 (boxFor q440) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots441 : ∀ s : Fin 7, test q441 (boxFor q441) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots442 : ∀ s : Fin 7, test q442 (boxFor q442) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots443 : ∀ s : Fin 7, test q443 (boxFor q443) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_41 (q : Key) (hq : q ∈ block125_41) : Pass q := by
  simp only [block125_41,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots434 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots435 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots436 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots437 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots438 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots439 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots440 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots441 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots442 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots443 s⟩))

theorem roots444 : ∀ s : Fin 7, test q444 (boxFor q444) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots445 : ∀ s : Fin 7, test q445 (boxFor q445) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty446 : boxFor q446 4 = [] := by decide +kernel
theorem empty447 : boxFor q447 4 = [] := by decide +kernel
theorem empty448 : boxFor q448 4 = [] := by decide +kernel
theorem empty449 : boxFor q449 4 = [] := by decide +kernel
theorem empty450 : boxFor q450 4 = [] := by decide +kernel
theorem empty451 : boxFor q451 4 = [] := by decide +kernel
theorem roots452 : ∀ s : Fin 7, test q452 (boxFor q452) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots453 : ∀ s : Fin 7, test q453 (boxFor q453) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_42 (q : Key) (hq : q ∈ block125_42) : Pass q := by
  simp only [block125_42,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots444 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots445 s⟩))
  · exact Or.inl empty446
  · exact Or.inl empty447
  · exact Or.inl empty448
  · exact Or.inl empty449
  · exact Or.inl empty450
  · exact Or.inl empty451
  · exact Or.inr (Or.inl (fun s => ⟨_,roots452 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots453 s⟩))

#check roots424
#check roots425
#check roots426
#check roots427
#check roots428
#check roots429
#check roots430
#check roots431
#check roots432
#check roots433
#check pass125_40
#check roots434
#check roots435
#check roots436
#check roots437
#check roots438
#check roots439
#check roots440
#check roots441
#check roots442
#check roots443
#check pass125_41
#check roots444
#check roots445
#check empty446
#check empty447
#check empty448
#check empty449
#check empty450
#check empty451
#check roots452
#check roots453
#check pass125_42
#print axioms roots424
#print axioms roots425
#print axioms roots426
#print axioms roots427
#print axioms roots428
#print axioms roots429
#print axioms roots430
#print axioms roots431
#print axioms roots432
#print axioms roots433
#print axioms pass125_40
#print axioms roots434
#print axioms roots435
#print axioms roots436
#print axioms roots437
#print axioms roots438
#print axioms roots439
#print axioms roots440
#print axioms roots441
#print axioms roots442
#print axioms roots443
#print axioms pass125_41
#print axioms roots444
#print axioms roots445
#print axioms empty446
#print axioms empty447
#print axioms empty448
#print axioms empty449
#print axioms empty450
#print axioms empty451
#print axioms roots452
#print axioms roots453
#print axioms pass125_42

end Binary73.F2E4
