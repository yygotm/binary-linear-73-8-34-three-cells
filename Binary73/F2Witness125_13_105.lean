import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots454 : ∀ s : Fin 7, test q454 (boxFor q454) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots455 : ∀ s : Fin 7, test q455 (boxFor q455) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots456 : ∀ s : Fin 7, test q456 (boxFor q456) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots457 : ∀ s : Fin 7, test q457 (boxFor q457) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots458 : ∀ s : Fin 7, test q458 (boxFor q458) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots459 : ∀ s : Fin 7, test q459 (boxFor q459) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots460 : ∀ s : Fin 7, test q460 (boxFor q460) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots461 : ∀ s : Fin 7, test q461 (boxFor q461) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots462 : ∀ s : Fin 7, test q462 (boxFor q462) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots463 : ∀ s : Fin 7, test q463 (boxFor q463) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_43 (q : Key) (hq : q ∈ block125_43) : Pass q := by
  simp only [block125_43,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots454 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots455 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots456 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots457 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots458 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots459 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots460 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots461 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots462 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots463 s⟩))

theorem roots464 : ∀ s : Fin 7, test q464 (boxFor q464) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots465 : ∀ s : Fin 7, test q465 (boxFor q465) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots466 : ∀ s : Fin 7, test q466 (boxFor q466) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots467 : ∀ s : Fin 7, test q467 (boxFor q467) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty468 : boxFor q468 4 = [] := by decide +kernel
theorem empty469 : boxFor q469 4 = [] := by decide +kernel
theorem empty470 : boxFor q470 4 = [] := by decide +kernel
theorem empty471 : boxFor q471 4 = [] := by decide +kernel
theorem roots472 : ∀ s : Fin 7, test q472 (boxFor q472) s
    ((![Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots473 : ∀ s : Fin 7, test q473 (boxFor q473) s
    ((![Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0,Route.fromE 6,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_44 (q : Key) (hq : q ∈ block125_44) : Pass q := by
  simp only [block125_44,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots464 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots465 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots466 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots467 s⟩))
  · exact Or.inl empty468
  · exact Or.inl empty469
  · exact Or.inl empty470
  · exact Or.inl empty471
  · exact Or.inr (Or.inl (fun s => ⟨_,roots472 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots473 s⟩))

theorem empty474 : boxFor q474 4 = [] := by decide +kernel
theorem empty475 : boxFor q475 4 = [] := by decide +kernel
theorem roots476 : ∀ s : Fin 7, test q476 (boxFor q476) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots477 : ∀ s : Fin 7, test q477 (boxFor q477) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty478 : boxFor q478 4 = [] := by decide +kernel
theorem empty479 : boxFor q479 4 = [] := by decide +kernel
theorem roots480 : ∀ s : Fin 7, test q480 (boxFor q480) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots481 : ∀ s : Fin 7, test q481 (boxFor q481) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots482 : ∀ s : Fin 7, test q482 (boxFor q482) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots483 : ∀ s : Fin 7, test q483 (boxFor q483) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_45 (q : Key) (hq : q ∈ block125_45) : Pass q := by
  simp only [block125_45,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty474
  · exact Or.inl empty475
  · exact Or.inr (Or.inl (fun s => ⟨_,roots476 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots477 s⟩))
  · exact Or.inl empty478
  · exact Or.inl empty479
  · exact Or.inr (Or.inl (fun s => ⟨_,roots480 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots481 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots482 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots483 s⟩))

#check roots454
#check roots455
#check roots456
#check roots457
#check roots458
#check roots459
#check roots460
#check roots461
#check roots462
#check roots463
#check pass125_43
#check roots464
#check roots465
#check roots466
#check roots467
#check empty468
#check empty469
#check empty470
#check empty471
#check roots472
#check roots473
#check pass125_44
#check empty474
#check empty475
#check roots476
#check roots477
#check empty478
#check empty479
#check roots480
#check roots481
#check roots482
#check roots483
#check pass125_45
#print axioms roots454
#print axioms roots455
#print axioms roots456
#print axioms roots457
#print axioms roots458
#print axioms roots459
#print axioms roots460
#print axioms roots461
#print axioms roots462
#print axioms roots463
#print axioms pass125_43
#print axioms roots464
#print axioms roots465
#print axioms roots466
#print axioms roots467
#print axioms empty468
#print axioms empty469
#print axioms empty470
#print axioms empty471
#print axioms roots472
#print axioms roots473
#print axioms pass125_44
#print axioms empty474
#print axioms empty475
#print axioms roots476
#print axioms roots477
#print axioms empty478
#print axioms empty479
#print axioms roots480
#print axioms roots481
#print axioms roots482
#print axioms roots483
#print axioms pass125_45

end Binary73.F2E4
