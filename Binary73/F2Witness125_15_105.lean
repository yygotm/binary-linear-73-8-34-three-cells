import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots514 : ∀ s : Fin 7, test q514 (boxFor q514) s
    ((![Route.fromF 0,Route.fromE 9,Route.fromF 0,Route.fromE 9,Route.fromF 0,Route.fromE 9,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots515 : ∀ s : Fin 7, test q515 (boxFor q515) s
    ((![Route.fromF 0,Route.fromE 9,Route.fromF 0,Route.fromE 9,Route.fromF 0,Route.fromE 9,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots516 : ∀ s : Fin 7, test q516 (boxFor q516) s
    ((![Route.fromF 0,Route.fromE 9,Route.fromF 0,Route.fromE 9,Route.fromF 0,Route.fromE 9,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots517 : ∀ s : Fin 7, test q517 (boxFor q517) s
    ((![Route.fromF 0,Route.fromE 9,Route.fromF 0,Route.fromE 9,Route.fromF 0,Route.fromE 9,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots518 : ∀ s : Fin 7, test q518 (boxFor q518) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots519 : ∀ s : Fin 7, test q519 (boxFor q519) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots520 : ∀ s : Fin 7, test q520 (boxFor q520) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots521 : ∀ s : Fin 7, test q521 (boxFor q521) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots522 : ∀ s : Fin 7, test q522 (boxFor q522) s
    ((![Route.fromF 0,Route.fromE 5,Route.fromF 0,Route.fromE 5,Route.fromF 0,Route.fromE 5,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots523 : ∀ s : Fin 7, test q523 (boxFor q523) s
    ((![Route.fromF 0,Route.fromE 5,Route.fromF 0,Route.fromE 5,Route.fromF 0,Route.fromE 5,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_49 (q : Key) (hq : q ∈ block125_49) : Pass q := by
  simp only [block125_49,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots514 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots515 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots516 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots517 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots518 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots519 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots520 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots521 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots522 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots523 s⟩))

theorem roots524 : ∀ s : Fin 7, test q524 (boxFor q524) s
    ((![Route.fromF 0,Route.fromE 5,Route.fromF 0,Route.fromE 5,Route.fromF 0,Route.fromE 5,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots525 : ∀ s : Fin 7, test q525 (boxFor q525) s
    ((![Route.fromF 0,Route.fromE 5,Route.fromF 0,Route.fromE 5,Route.fromF 0,Route.fromE 5,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots526 : ∀ s : Fin 7, test q526 (boxFor q526) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots527 : ∀ s : Fin 7, test q527 (boxFor q527) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots528 : ∀ s : Fin 7, test q528 (boxFor q528) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots529 : ∀ s : Fin 7, test q529 (boxFor q529) s
    ((![Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0,Route.fromE 7,Route.fromF 0] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_50 (q : Key) (hq : q ∈ block125_50) : Pass q := by
  simp only [block125_50,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots524 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots525 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots526 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots527 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots528 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots529 s⟩))

#check roots514
#check roots515
#check roots516
#check roots517
#check roots518
#check roots519
#check roots520
#check roots521
#check roots522
#check roots523
#check pass125_49
#check roots524
#check roots525
#check roots526
#check roots527
#check roots528
#check roots529
#check pass125_50
#print axioms roots514
#print axioms roots515
#print axioms roots516
#print axioms roots517
#print axioms roots518
#print axioms roots519
#print axioms roots520
#print axioms roots521
#print axioms roots522
#print axioms roots523
#print axioms pass125_49
#print axioms roots524
#print axioms roots525
#print axioms roots526
#print axioms roots527
#print axioms roots528
#print axioms roots529
#print axioms pass125_50

end Binary73.F2E4
