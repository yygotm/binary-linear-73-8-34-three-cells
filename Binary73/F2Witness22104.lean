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

theorem roots650 : ∀ s : Fin 7, test q650 (boxFor q650) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots651 : ∀ s : Fin 7, test q651 (boxFor q651) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots652 : ∀ s : Fin 7, test q652 (boxFor q652) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots653 : ∀ s : Fin 7, test q653 (boxFor q653) s
    ((![Route.ue 13,Route.fromE 9,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots654 : ∀ s : Fin 7, test q654 (boxFor q654) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots655 : ∀ s : Fin 7, test q655 (boxFor q655) s
    ((![Route.ue 13,Route.fromE 9,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots656 : ∀ s : Fin 7, test q656 (boxFor q656) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots657 : ∀ s : Fin 7, test q657 (boxFor q657) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots658 : ∀ s : Fin 7, test q658 (boxFor q658) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots659 : ∀ s : Fin 7, test q659 (boxFor q659) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass65 (q : Key) (hq : q ∈ block65) : Pass q := by
  simp only [block65,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots650 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots651 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots652 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots653 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots654 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots655 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots656 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots657 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots658 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots659 s⟩))

theorem roots660 : ∀ s : Fin 7, test q660 (boxFor q660) s
    ((![Route.fe 0 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots661 : ∀ s : Fin 7, test q661 (boxFor q661) s
    ((![Route.fe 0 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots662 : ∀ s : Fin 7, test q662 (boxFor q662) s
    ((![Route.fe 0 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots663 : ∀ s : Fin 7, test q663 (boxFor q663) s
    ((![Route.fe 0 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots664 : ∀ s : Fin 7, test q664 (boxFor q664) s
    ((![Route.fe 0 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots665 : ∀ s : Fin 7, test q665 (boxFor q665) s
    ((![Route.fe 0 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots666 : ∀ s : Fin 7, test q666 (boxFor q666) s
    ((![Route.fe 0 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots667 : ∀ s : Fin 7, test q667 (boxFor q667) s
    ((![Route.fe 0 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots668 : ∀ s : Fin 7, test q668 (boxFor q668) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots669 : ∀ s : Fin 7, test q669 (boxFor q669) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass66 (q : Key) (hq : q ∈ block66) : Pass q := by
  simp only [block66,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots660 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots661 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots662 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots663 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots664 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots665 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots666 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots667 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots668 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots669 s⟩))

theorem roots670 : ∀ s : Fin 7, test q670 (boxFor q670) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots671 : ∀ s : Fin 7, test q671 (boxFor q671) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots672 : ∀ s : Fin 7, test q672 (boxFor q672) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots673 : ∀ s : Fin 7, test q673 (boxFor q673) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots674 : ∀ s : Fin 7, test q674 (boxFor q674) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots675 : ∀ s : Fin 7, test q675 (boxFor q675) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots676 : ∀ s : Fin 7, test q676 (boxFor q676) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots677 : ∀ s : Fin 7, test q677 (boxFor q677) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots678 : ∀ s : Fin 7, test q678 (boxFor q678) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots679 : ∀ s : Fin 7, test q679 (boxFor q679) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass67 (q : Key) (hq : q ∈ block67) : Pass q := by
  simp only [block67,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots670 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots671 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots672 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots673 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots674 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots675 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots676 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots677 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots678 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots679 s⟩))


#check roots650
#check roots651
#check roots652
#check roots653
#check roots654
#check roots655
#check roots656
#check roots657
#check roots658
#check roots659
#check pass65
#check roots660
#check roots661
#check roots662
#check roots663
#check roots664
#check roots665
#check roots666
#check roots667
#check roots668
#check roots669
#check pass66
#check roots670
#check roots671
#check roots672
#check roots673
#check roots674
#check roots675
#check roots676
#check roots677
#check roots678
#check roots679
#check pass67
#print axioms roots650
#print axioms roots651
#print axioms roots652
#print axioms roots653
#print axioms roots654
#print axioms roots655
#print axioms roots656
#print axioms roots657
#print axioms roots658
#print axioms roots659
#print axioms pass65
#print axioms roots660
#print axioms roots661
#print axioms roots662
#print axioms roots663
#print axioms roots664
#print axioms roots665
#print axioms roots666
#print axioms roots667
#print axioms roots668
#print axioms roots669
#print axioms pass66
#print axioms roots670
#print axioms roots671
#print axioms roots672
#print axioms roots673
#print axioms roots674
#print axioms roots675
#print axioms roots676
#print axioms roots677
#print axioms roots678
#print axioms roots679
#print axioms pass67

end Binary73.F2E5
