import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots678 : ∀ s : Fin 7, test q678 (boxFor q678) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots679 : ∀ s : Fin 7, test q679 (boxFor q679) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots680 : ∀ s : Fin 7, test q680 (boxFor q680) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots681 : ∀ s : Fin 7, test q681 (boxFor q681) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots682 : ∀ s : Fin 7, test q682 (boxFor q682) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots683 : ∀ s : Fin 7, test q683 (boxFor q683) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots684 : ∀ s : Fin 7, test q684 (boxFor q684) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots685 : ∀ s : Fin 7, test q685 (boxFor q685) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots686 : ∀ s : Fin 7, test q686 (boxFor q686) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots687 : ∀ s : Fin 7, test q687 (boxFor q687) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_16 (q : Key) (hq : q ∈ block214_16) : Pass q := by
  simp only [block214_16,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots678 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots679 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots680 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots681 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots682 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots683 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots684 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots685 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots686 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots687 s⟩))

theorem roots688 : ∀ s : Fin 7, test q688 (boxFor q688) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots689 : ∀ s : Fin 7, test q689 (boxFor q689) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots690 : ∀ s : Fin 7, test q690 (boxFor q690) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots691 : ∀ s : Fin 7, test q691 (boxFor q691) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots692 : ∀ s : Fin 7, test q692 (boxFor q692) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots693 : ∀ s : Fin 7, test q693 (boxFor q693) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots694 : ∀ s : Fin 7, test q694 (boxFor q694) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots695 : ∀ s : Fin 7, test q695 (boxFor q695) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots696 : ∀ s : Fin 7, test q696 (boxFor q696) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots697 : ∀ s : Fin 7, test q697 (boxFor q697) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_17 (q : Key) (hq : q ∈ block214_17) : Pass q := by
  simp only [block214_17,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots688 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots689 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots690 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots691 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots692 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots693 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots694 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots695 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots696 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots697 s⟩))

theorem roots698 : ∀ s : Fin 7, test q698 (boxFor q698) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots699 : ∀ s : Fin 7, test q699 (boxFor q699) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots700 : ∀ s : Fin 7, test q700 (boxFor q700) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots701 : ∀ s : Fin 7, test q701 (boxFor q701) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots702 : ∀ s : Fin 7, test q702 (boxFor q702) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots703 : ∀ s : Fin 7, test q703 (boxFor q703) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots704 : ∀ s : Fin 7, test q704 (boxFor q704) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots705 : ∀ s : Fin 7, test q705 (boxFor q705) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots706 : ∀ s : Fin 7, test q706 (boxFor q706) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots707 : ∀ s : Fin 7, test q707 (boxFor q707) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_18 (q : Key) (hq : q ∈ block214_18) : Pass q := by
  simp only [block214_18,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots698 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots699 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots700 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots701 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots702 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots703 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots704 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots705 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots706 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots707 s⟩))

#check roots678
#check roots679
#check roots680
#check roots681
#check roots682
#check roots683
#check roots684
#check roots685
#check roots686
#check roots687
#check pass214_16
#check roots688
#check roots689
#check roots690
#check roots691
#check roots692
#check roots693
#check roots694
#check roots695
#check roots696
#check roots697
#check pass214_17
#check roots698
#check roots699
#check roots700
#check roots701
#check roots702
#check roots703
#check roots704
#check roots705
#check roots706
#check roots707
#check pass214_18
#print axioms roots678
#print axioms roots679
#print axioms roots680
#print axioms roots681
#print axioms roots682
#print axioms roots683
#print axioms roots684
#print axioms roots685
#print axioms roots686
#print axioms roots687
#print axioms pass214_16
#print axioms roots688
#print axioms roots689
#print axioms roots690
#print axioms roots691
#print axioms roots692
#print axioms roots693
#print axioms roots694
#print axioms roots695
#print axioms roots696
#print axioms roots697
#print axioms pass214_17
#print axioms roots698
#print axioms roots699
#print axioms roots700
#print axioms roots701
#print axioms roots702
#print axioms roots703
#print axioms roots704
#print axioms roots705
#print axioms roots706
#print axioms roots707
#print axioms pass214_18

end Binary73.F2E4
