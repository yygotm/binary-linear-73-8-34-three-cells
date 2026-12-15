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

theorem roots560 : ∀ s : Fin 7, test q560 (boxFor q560) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots561 : ∀ s : Fin 7, test q561 (boxFor q561) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots562 : ∀ s : Fin 7, test q562 (boxFor q562) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots563 : ∀ s : Fin 7, test q563 (boxFor q563) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots564 : ∀ s : Fin 7, test q564 (boxFor q564) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots565 : ∀ s : Fin 7, test q565 (boxFor q565) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots566 : ∀ s : Fin 7, test q566 (boxFor q566) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots567 : ∀ s : Fin 7, test q567 (boxFor q567) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots568 : ∀ s : Fin 7, test q568 (boxFor q568) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots569 : ∀ s : Fin 7, test q569 (boxFor q569) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass56 (q : Key) (hq : q ∈ block56) : Pass q := by
  simp only [block56,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots560 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots561 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots562 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots563 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots564 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots565 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots566 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots567 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots568 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots569 s⟩))

theorem roots570 : ∀ s : Fin 7, test q570 (boxFor q570) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots571 : ∀ s : Fin 7, test q571 (boxFor q571) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots572 : ∀ s : Fin 7, test q572 (boxFor q572) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots573 : ∀ s : Fin 7, test q573 (boxFor q573) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots574 : ∀ s : Fin 7, test q574 (boxFor q574) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots575 : ∀ s : Fin 7, test q575 (boxFor q575) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots576 : ∀ s : Fin 7, test q576 (boxFor q576) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots577 : ∀ s : Fin 7, test q577 (boxFor q577) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots578 : ∀ s : Fin 7, test q578 (boxFor q578) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots579 : ∀ s : Fin 7, test q579 (boxFor q579) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass57 (q : Key) (hq : q ∈ block57) : Pass q := by
  simp only [block57,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots570 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots571 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots572 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots573 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots574 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots575 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots576 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots577 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots578 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots579 s⟩))

theorem roots580 : ∀ s : Fin 7, test q580 (boxFor q580) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fe 12 5,Route.fe 12 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots581 : ∀ s : Fin 7, test q581 (boxFor q581) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fe 12 5,Route.fe 12 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots582 : ∀ s : Fin 7, test q582 (boxFor q582) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fe 12 5,Route.fe 12 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots583 : ∀ s : Fin 7, test q583 (boxFor q583) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fe 12 5,Route.fe 12 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots584 : ∀ s : Fin 7, test q584 (boxFor q584) s
    ((![Route.ue 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 6 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots585 : ∀ s : Fin 7, test q585 (boxFor q585) s
    ((![Route.ue 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 6 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots586 : ∀ s : Fin 7, test q586 (boxFor q586) s
    ((![Route.ue 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 6 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots587 : ∀ s : Fin 7, test q587 (boxFor q587) s
    ((![Route.ue 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 12 1,Route.fe 6 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots588 : ∀ s : Fin 7, test q588 (boxFor q588) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots589 : ∀ s : Fin 7, test q589 (boxFor q589) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass58 (q : Key) (hq : q ∈ block58) : Pass q := by
  simp only [block58,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots580 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots581 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots582 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots583 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots584 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots585 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots586 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots587 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots588 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots589 s⟩))


#check roots560
#check roots561
#check roots562
#check roots563
#check roots564
#check roots565
#check roots566
#check roots567
#check roots568
#check roots569
#check pass56
#check roots570
#check roots571
#check roots572
#check roots573
#check roots574
#check roots575
#check roots576
#check roots577
#check roots578
#check roots579
#check pass57
#check roots580
#check roots581
#check roots582
#check roots583
#check roots584
#check roots585
#check roots586
#check roots587
#check roots588
#check roots589
#check pass58
#print axioms roots560
#print axioms roots561
#print axioms roots562
#print axioms roots563
#print axioms roots564
#print axioms roots565
#print axioms roots566
#print axioms roots567
#print axioms roots568
#print axioms roots569
#print axioms pass56
#print axioms roots570
#print axioms roots571
#print axioms roots572
#print axioms roots573
#print axioms roots574
#print axioms roots575
#print axioms roots576
#print axioms roots577
#print axioms roots578
#print axioms roots579
#print axioms pass57
#print axioms roots580
#print axioms roots581
#print axioms roots582
#print axioms roots583
#print axioms roots584
#print axioms roots585
#print axioms roots586
#print axioms roots587
#print axioms roots588
#print axioms roots589
#print axioms pass58

end Binary73.F2E5
