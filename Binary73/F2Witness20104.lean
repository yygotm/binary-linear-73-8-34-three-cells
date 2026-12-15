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

theorem roots590 : ∀ s : Fin 7, test q590 (boxFor q590) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots591 : ∀ s : Fin 7, test q591 (boxFor q591) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots592 : ∀ s : Fin 7, test q592 (boxFor q592) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots593 : ∀ s : Fin 7, test q593 (boxFor q593) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 12 13,Route.fe 12 13,Route.fe 12 13,Route.fe 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots594 : ∀ s : Fin 7, test q594 (boxFor q594) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots595 : ∀ s : Fin 7, test q595 (boxFor q595) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 12 13,Route.fe 12 13,Route.fe 12 13,Route.fe 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots596 : ∀ s : Fin 7, test q596 (boxFor q596) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots597 : ∀ s : Fin 7, test q597 (boxFor q597) s
    ((![Route.ue 9,Route.ue 9,Route.fromE 9,Route.ue 9,Route.ue 9,Route.ue 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots598 : ∀ s : Fin 7, test q598 (boxFor q598) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots599 : ∀ s : Fin 7, test q599 (boxFor q599) s
    ((![Route.ue 9,Route.ue 9,Route.fromE 9,Route.ue 9,Route.ue 9,Route.ue 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass59 (q : Key) (hq : q ∈ block59) : Pass q := by
  simp only [block59,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots590 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots591 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots592 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots593 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots594 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots595 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots596 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots597 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots598 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots599 s⟩))

theorem roots600 : ∀ s : Fin 7, test q600 (boxFor q600) s
    ((![Route.ue 5,Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots601 : ∀ s : Fin 7, test q601 (boxFor q601) s
    ((![Route.ue 5,Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots602 : ∀ s : Fin 7, test q602 (boxFor q602) s
    ((![Route.ue 5,Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots603 : ∀ s : Fin 7, test q603 (boxFor q603) s
    ((![Route.ue 5,Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots604 : ∀ s : Fin 7, test q604 (boxFor q604) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots605 : ∀ s : Fin 7, test q605 (boxFor q605) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots606 : ∀ s : Fin 7, test q606 (boxFor q606) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots607 : ∀ s : Fin 7, test q607 (boxFor q607) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots608 : ∀ s : Fin 7, test q608 (boxFor q608) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots609 : ∀ s : Fin 7, test q609 (boxFor q609) s
    ((![Route.ue 13,Route.ue 13,Route.fromE 10,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass60 (q : Key) (hq : q ∈ block60) : Pass q := by
  simp only [block60,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots600 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots601 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots602 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots603 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots604 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots605 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots606 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots607 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots608 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots609 s⟩))

theorem roots610 : ∀ s : Fin 7, test q610 (boxFor q610) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots611 : ∀ s : Fin 7, test q611 (boxFor q611) s
    ((![Route.ue 13,Route.ue 13,Route.fromE 10,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots612 : ∀ s : Fin 7, test q612 (boxFor q612) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots613 : ∀ s : Fin 7, test q613 (boxFor q613) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots614 : ∀ s : Fin 7, test q614 (boxFor q614) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots615 : ∀ s : Fin 7, test q615 (boxFor q615) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty616 : boxFor q616 4 = [] := by decide +kernel
theorem empty617 : boxFor q617 4 = [] := by decide +kernel
theorem empty618 : boxFor q618 4 = [] := by decide +kernel
theorem empty619 : boxFor q619 4 = [] := by decide +kernel

theorem pass61 (q : Key) (hq : q ∈ block61) : Pass q := by
  simp only [block61,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots610 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots611 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots612 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots613 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots614 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots615 s⟩))
  · exact Or.inl empty616
  · exact Or.inl empty617
  · exact Or.inl empty618
  · exact Or.inl empty619


#check roots590
#check roots591
#check roots592
#check roots593
#check roots594
#check roots595
#check roots596
#check roots597
#check roots598
#check roots599
#check pass59
#check roots600
#check roots601
#check roots602
#check roots603
#check roots604
#check roots605
#check roots606
#check roots607
#check roots608
#check roots609
#check pass60
#check roots610
#check roots611
#check roots612
#check roots613
#check roots614
#check roots615
#check empty616
#check empty617
#check empty618
#check empty619
#check pass61
#print axioms roots590
#print axioms roots591
#print axioms roots592
#print axioms roots593
#print axioms roots594
#print axioms roots595
#print axioms roots596
#print axioms roots597
#print axioms roots598
#print axioms roots599
#print axioms pass59
#print axioms roots600
#print axioms roots601
#print axioms roots602
#print axioms roots603
#print axioms roots604
#print axioms roots605
#print axioms roots606
#print axioms roots607
#print axioms roots608
#print axioms roots609
#print axioms pass60
#print axioms roots610
#print axioms roots611
#print axioms roots612
#print axioms roots613
#print axioms roots614
#print axioms roots615
#print axioms empty616
#print axioms empty617
#print axioms empty618
#print axioms empty619
#print axioms pass61

end Binary73.F2E5
