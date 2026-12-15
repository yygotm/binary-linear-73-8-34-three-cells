import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots648 : ∀ s : Fin 7, test q648 (boxFor q648) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots649 : ∀ s : Fin 7, test q649 (boxFor q649) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots650 : ∀ s : Fin 7, test q650 (boxFor q650) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots651 : ∀ s : Fin 7, test q651 (boxFor q651) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots652 : ∀ s : Fin 7, test q652 (boxFor q652) s
    ((![Route.ee 1 10,Route.fromE 1,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots653 : ∀ s : Fin 7, test q653 (boxFor q653) s
    ((![Route.ee 1 10,Route.fromE 1,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots654 : ∀ s : Fin 7, test q654 (boxFor q654) s
    ((![Route.ee 1 10,Route.fromE 1,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots655 : ∀ s : Fin 7, test q655 (boxFor q655) s
    ((![Route.ee 1 10,Route.fromE 1,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots656 : ∀ s : Fin 7, test q656 (boxFor q656) s
    ((![Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots657 : ∀ s : Fin 7, test q657 (boxFor q657) s
    ((![Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_13 (q : Key) (hq : q ∈ block214_13) : Pass q := by
  simp only [block214_13,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots648 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots649 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots650 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots651 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots652 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots653 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots654 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots655 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots656 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots657 s⟩))

theorem roots658 : ∀ s : Fin 7, test q658 (boxFor q658) s
    ((![Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots659 : ∀ s : Fin 7, test q659 (boxFor q659) s
    ((![Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots660 : ∀ s : Fin 7, test q660 (boxFor q660) s
    ((![Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots661 : ∀ s : Fin 7, test q661 (boxFor q661) s
    ((![Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots662 : ∀ s : Fin 7, test q662 (boxFor q662) s
    ((![Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots663 : ∀ s : Fin 7, test q663 (boxFor q663) s
    ((![Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots664 : ∀ s : Fin 7, test q664 (boxFor q664) s
    ((![Route.fromF 2,Route.fromF 2,Route.fromE 6,Route.fromE 6,Route.fe 2 6,Route.fromF 2,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots665 : ∀ s : Fin 7, test q665 (boxFor q665) s
    ((![Route.fromF 2,Route.fromF 2,Route.fromE 6,Route.fromE 6,Route.fe 2 6,Route.fromF 2,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots666 : ∀ s : Fin 7, test q666 (boxFor q666) s
    ((![Route.fromF 2,Route.fromF 2,Route.fromE 6,Route.fromE 6,Route.fe 2 6,Route.fromF 2,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots667 : ∀ s : Fin 7, test q667 (boxFor q667) s
    ((![Route.fromF 2,Route.fromF 2,Route.fromE 6,Route.fromE 6,Route.fe 2 6,Route.fromF 2,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_14 (q : Key) (hq : q ∈ block214_14) : Pass q := by
  simp only [block214_14,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots658 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots659 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots660 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots661 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots662 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots663 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots664 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots665 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots666 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots667 s⟩))

theorem roots668 : ∀ s : Fin 7, test q668 (boxFor q668) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots669 : ∀ s : Fin 7, test q669 (boxFor q669) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots670 : ∀ s : Fin 7, test q670 (boxFor q670) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots671 : ∀ s : Fin 7, test q671 (boxFor q671) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots672 : ∀ s : Fin 7, test q672 (boxFor q672) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots673 : ∀ s : Fin 7, test q673 (boxFor q673) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots674 : ∀ s : Fin 7, test q674 (boxFor q674) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots675 : ∀ s : Fin 7, test q675 (boxFor q675) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots676 : ∀ s : Fin 7, test q676 (boxFor q676) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots677 : ∀ s : Fin 7, test q677 (boxFor q677) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_15 (q : Key) (hq : q ∈ block214_15) : Pass q := by
  simp only [block214_15,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots668 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots669 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots670 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots671 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots672 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots673 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots674 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots675 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots676 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots677 s⟩))

#check roots648
#check roots649
#check roots650
#check roots651
#check roots652
#check roots653
#check roots654
#check roots655
#check roots656
#check roots657
#check pass214_13
#check roots658
#check roots659
#check roots660
#check roots661
#check roots662
#check roots663
#check roots664
#check roots665
#check roots666
#check roots667
#check pass214_14
#check roots668
#check roots669
#check roots670
#check roots671
#check roots672
#check roots673
#check roots674
#check roots675
#check roots676
#check roots677
#check pass214_15
#print axioms roots648
#print axioms roots649
#print axioms roots650
#print axioms roots651
#print axioms roots652
#print axioms roots653
#print axioms roots654
#print axioms roots655
#print axioms roots656
#print axioms roots657
#print axioms pass214_13
#print axioms roots658
#print axioms roots659
#print axioms roots660
#print axioms roots661
#print axioms roots662
#print axioms roots663
#print axioms roots664
#print axioms roots665
#print axioms roots666
#print axioms roots667
#print axioms pass214_14
#print axioms roots668
#print axioms roots669
#print axioms roots670
#print axioms roots671
#print axioms roots672
#print axioms roots673
#print axioms roots674
#print axioms roots675
#print axioms roots676
#print axioms roots677
#print axioms pass214_15

end Binary73.F2E4
