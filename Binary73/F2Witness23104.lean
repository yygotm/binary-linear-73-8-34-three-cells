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

theorem roots680 : ∀ s : Fin 7, test q680 (boxFor q680) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots681 : ∀ s : Fin 7, test q681 (boxFor q681) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots682 : ∀ s : Fin 7, test q682 (boxFor q682) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots683 : ∀ s : Fin 7, test q683 (boxFor q683) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots684 : ∀ s : Fin 7, test q684 (boxFor q684) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots685 : ∀ s : Fin 7, test q685 (boxFor q685) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots686 : ∀ s : Fin 7, test q686 (boxFor q686) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots687 : ∀ s : Fin 7, test q687 (boxFor q687) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots688 : ∀ s : Fin 7, test q688 (boxFor q688) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots689 : ∀ s : Fin 7, test q689 (boxFor q689) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass68 (q : Key) (hq : q ∈ block68) : Pass q := by
  simp only [block68,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots680 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots681 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots682 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots683 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots684 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots685 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots686 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots687 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots688 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots689 s⟩))

theorem roots690 : ∀ s : Fin 7, test q690 (boxFor q690) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots691 : ∀ s : Fin 7, test q691 (boxFor q691) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots692 : ∀ s : Fin 7, test q692 (boxFor q692) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots693 : ∀ s : Fin 7, test q693 (boxFor q693) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots694 : ∀ s : Fin 7, test q694 (boxFor q694) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots695 : ∀ s : Fin 7, test q695 (boxFor q695) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots696 : ∀ s : Fin 7, test q696 (boxFor q696) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots697 : ∀ s : Fin 7, test q697 (boxFor q697) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots698 : ∀ s : Fin 7, test q698 (boxFor q698) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots699 : ∀ s : Fin 7, test q699 (boxFor q699) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass69 (q : Key) (hq : q ∈ block69) : Pass q := by
  simp only [block69,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots690 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots691 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots692 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots693 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots694 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots695 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots696 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots697 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots698 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots699 s⟩))


#check roots680
#check roots681
#check roots682
#check roots683
#check roots684
#check roots685
#check roots686
#check roots687
#check roots688
#check roots689
#check pass68
#check roots690
#check roots691
#check roots692
#check roots693
#check roots694
#check roots695
#check roots696
#check roots697
#check roots698
#check roots699
#check pass69
#print axioms roots680
#print axioms roots681
#print axioms roots682
#print axioms roots683
#print axioms roots684
#print axioms roots685
#print axioms roots686
#print axioms roots687
#print axioms roots688
#print axioms roots689
#print axioms pass68
#print axioms roots690
#print axioms roots691
#print axioms roots692
#print axioms roots693
#print axioms roots694
#print axioms roots695
#print axioms roots696
#print axioms roots697
#print axioms roots698
#print axioms roots699
#print axioms pass69

end Binary73.F2E5
