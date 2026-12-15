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

theorem empty620 : boxFor q620 4 = [] := by decide +kernel
theorem empty621 : boxFor q621 4 = [] := by decide +kernel
theorem empty622 : boxFor q622 4 = [] := by decide +kernel
theorem empty623 : boxFor q623 4 = [] := by decide +kernel
theorem empty624 : boxFor q624 4 = [] := by decide +kernel
theorem empty625 : boxFor q625 4 = [] := by decide +kernel
theorem empty626 : boxFor q626 4 = [] := by decide +kernel
theorem empty627 : boxFor q627 4 = [] := by decide +kernel
theorem empty628 : boxFor q628 4 = [] := by decide +kernel
theorem empty629 : boxFor q629 4 = [] := by decide +kernel

theorem pass62 (q : Key) (hq : q ∈ block62) : Pass q := by
  simp only [block62,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty620
  · exact Or.inl empty621
  · exact Or.inl empty622
  · exact Or.inl empty623
  · exact Or.inl empty624
  · exact Or.inl empty625
  · exact Or.inl empty626
  · exact Or.inl empty627
  · exact Or.inl empty628
  · exact Or.inl empty629

theorem empty630 : boxFor q630 4 = [] := by decide +kernel
theorem empty631 : boxFor q631 4 = [] := by decide +kernel
theorem roots632 : ∀ s : Fin 7, test q632 (boxFor q632) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots633 : ∀ s : Fin 7, test q633 (boxFor q633) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots634 : ∀ s : Fin 7, test q634 (boxFor q634) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots635 : ∀ s : Fin 7, test q635 (boxFor q635) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots636 : ∀ s : Fin 7, test q636 (boxFor q636) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots637 : ∀ s : Fin 7, test q637 (boxFor q637) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 12 13,Route.fe 12 13,Route.fe 12 13,Route.fe 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots638 : ∀ s : Fin 7, test q638 (boxFor q638) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots639 : ∀ s : Fin 7, test q639 (boxFor q639) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 12 13,Route.fe 12 13,Route.fe 12 13,Route.fe 6 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass63 (q : Key) (hq : q ∈ block63) : Pass q := by
  simp only [block63,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty630
  · exact Or.inl empty631
  · exact Or.inr (Or.inl (fun s => ⟨_,roots632 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots633 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots634 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots635 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots636 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots637 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots638 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots639 s⟩))

theorem roots640 : ∀ s : Fin 7, test q640 (boxFor q640) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots641 : ∀ s : Fin 7, test q641 (boxFor q641) s
    ((![Route.ue 13,Route.fromE 9,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots642 : ∀ s : Fin 7, test q642 (boxFor q642) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots643 : ∀ s : Fin 7, test q643 (boxFor q643) s
    ((![Route.ue 13,Route.fromE 9,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots644 : ∀ s : Fin 7, test q644 (boxFor q644) s
    ((![Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots645 : ∀ s : Fin 7, test q645 (boxFor q645) s
    ((![Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots646 : ∀ s : Fin 7, test q646 (boxFor q646) s
    ((![Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots647 : ∀ s : Fin 7, test q647 (boxFor q647) s
    ((![Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots648 : ∀ s : Fin 7, test q648 (boxFor q648) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots649 : ∀ s : Fin 7, test q649 (boxFor q649) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass64 (q : Key) (hq : q ∈ block64) : Pass q := by
  simp only [block64,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots640 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots641 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots642 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots643 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots644 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots645 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots646 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots647 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots648 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots649 s⟩))


#check empty620
#check empty621
#check empty622
#check empty623
#check empty624
#check empty625
#check empty626
#check empty627
#check empty628
#check empty629
#check pass62
#check empty630
#check empty631
#check roots632
#check roots633
#check roots634
#check roots635
#check roots636
#check roots637
#check roots638
#check roots639
#check pass63
#check roots640
#check roots641
#check roots642
#check roots643
#check roots644
#check roots645
#check roots646
#check roots647
#check roots648
#check roots649
#check pass64
#print axioms empty620
#print axioms empty621
#print axioms empty622
#print axioms empty623
#print axioms empty624
#print axioms empty625
#print axioms empty626
#print axioms empty627
#print axioms empty628
#print axioms empty629
#print axioms pass62
#print axioms empty630
#print axioms empty631
#print axioms roots632
#print axioms roots633
#print axioms roots634
#print axioms roots635
#print axioms roots636
#print axioms roots637
#print axioms roots638
#print axioms roots639
#print axioms pass63
#print axioms roots640
#print axioms roots641
#print axioms roots642
#print axioms roots643
#print axioms roots644
#print axioms roots645
#print axioms roots646
#print axioms roots647
#print axioms roots648
#print axioms roots649
#print axioms pass64

end Binary73.F2E5
