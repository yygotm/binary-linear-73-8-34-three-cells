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

theorem roots720 : ∀ s : Fin 7, test q720 (boxFor q720) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots721 : ∀ s : Fin 7, test q721 (boxFor q721) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots722 : ∀ s : Fin 7, test q722 (boxFor q722) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots723 : ∀ s : Fin 7, test q723 (boxFor q723) s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots724 : ∀ s : Fin 7, test q724 (boxFor q724) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots725 : ∀ s : Fin 7, test q725 (boxFor q725) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots726 : ∀ s : Fin 7, test q726 (boxFor q726) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots727 : ∀ s : Fin 7, test q727 (boxFor q727) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots728 : ∀ s : Fin 7, test q728 (boxFor q728) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots729 : ∀ s : Fin 7, test q729 (boxFor q729) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass72 (q : Key) (hq : q ∈ block72) : Pass q := by
  simp only [block72,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots720 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots721 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots722 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots723 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots724 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots725 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots726 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots727 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots728 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots729 s⟩))

theorem roots730 : ∀ s : Fin 7, test q730 (boxFor q730) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots731 : ∀ s : Fin 7, test q731 (boxFor q731) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots732 : ∀ s : Fin 7, test q732 (boxFor q732) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots733 : ∀ s : Fin 7, test q733 (boxFor q733) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots734 : ∀ s : Fin 7, test q734 (boxFor q734) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots735 : ∀ s : Fin 7, test q735 (boxFor q735) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots736 : ∀ s : Fin 7, test q736 (boxFor q736) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots737 : ∀ s : Fin 7, test q737 (boxFor q737) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots738 : ∀ s : Fin 7, test q738 (boxFor q738) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots739 : ∀ s : Fin 7, test q739 (boxFor q739) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass73 (q : Key) (hq : q ∈ block73) : Pass q := by
  simp only [block73,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots730 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots731 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots732 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots733 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots734 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots735 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots736 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots737 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots738 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots739 s⟩))

theorem roots740 : ∀ s : Fin 7, test q740 (boxFor q740) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots741 : ∀ s : Fin 7, test q741 (boxFor q741) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots742 : ∀ s : Fin 7, test q742 (boxFor q742) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots743 : ∀ s : Fin 7, test q743 (boxFor q743) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots744 : ∀ s : Fin 7, test q744 (boxFor q744) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots745 : ∀ s : Fin 7, test q745 (boxFor q745) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots746 : ∀ s : Fin 7, test q746 (boxFor q746) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots747 : ∀ s : Fin 7, test q747 (boxFor q747) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots748 : ∀ s : Fin 7, test q748 (boxFor q748) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots749 : ∀ s : Fin 7, test q749 (boxFor q749) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass74 (q : Key) (hq : q ∈ block74) : Pass q := by
  simp only [block74,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots740 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots741 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots742 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots743 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots744 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots745 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots746 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots747 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots748 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots749 s⟩))


#check roots720
#check roots721
#check roots722
#check roots723
#check roots724
#check roots725
#check roots726
#check roots727
#check roots728
#check roots729
#check pass72
#check roots730
#check roots731
#check roots732
#check roots733
#check roots734
#check roots735
#check roots736
#check roots737
#check roots738
#check roots739
#check pass73
#check roots740
#check roots741
#check roots742
#check roots743
#check roots744
#check roots745
#check roots746
#check roots747
#check roots748
#check roots749
#check pass74
#print axioms roots720
#print axioms roots721
#print axioms roots722
#print axioms roots723
#print axioms roots724
#print axioms roots725
#print axioms roots726
#print axioms roots727
#print axioms roots728
#print axioms roots729
#print axioms pass72
#print axioms roots730
#print axioms roots731
#print axioms roots732
#print axioms roots733
#print axioms roots734
#print axioms roots735
#print axioms roots736
#print axioms roots737
#print axioms roots738
#print axioms roots739
#print axioms pass73
#print axioms roots740
#print axioms roots741
#print axioms roots742
#print axioms roots743
#print axioms roots744
#print axioms roots745
#print axioms roots746
#print axioms roots747
#print axioms roots748
#print axioms roots749
#print axioms pass74

end Binary73.F2E5
