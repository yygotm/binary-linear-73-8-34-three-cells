import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots708 : ∀ s : Fin 7, test q708 (boxFor q708) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots709 : ∀ s : Fin 7, test q709 (boxFor q709) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots710 : ∀ s : Fin 7, test q710 (boxFor q710) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots711 : ∀ s : Fin 7, test q711 (boxFor q711) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots712 : ∀ s : Fin 7, test q712 (boxFor q712) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots713 : ∀ s : Fin 7, test q713 (boxFor q713) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots714 : ∀ s : Fin 7, test q714 (boxFor q714) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots715 : ∀ s : Fin 7, test q715 (boxFor q715) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots716 : ∀ s : Fin 7, test q716 (boxFor q716) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots717 : ∀ s : Fin 7, test q717 (boxFor q717) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_19 (q : Key) (hq : q ∈ block214_19) : Pass q := by
  simp only [block214_19,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots708 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots709 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots710 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots711 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots712 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots713 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots714 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots715 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots716 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots717 s⟩))

theorem roots718 : ∀ s : Fin 7, test q718 (boxFor q718) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots719 : ∀ s : Fin 7, test q719 (boxFor q719) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots720 : ∀ s : Fin 7, test q720 (boxFor q720) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots721 : ∀ s : Fin 7, test q721 (boxFor q721) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots722 : ∀ s : Fin 7, test q722 (boxFor q722) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots723 : ∀ s : Fin 7, test q723 (boxFor q723) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots724 : ∀ s : Fin 7, test q724 (boxFor q724) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots725 : ∀ s : Fin 7, test q725 (boxFor q725) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots726 : ∀ s : Fin 7, test q726 (boxFor q726) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots727 : ∀ s : Fin 7, test q727 (boxFor q727) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_20 (q : Key) (hq : q ∈ block214_20) : Pass q := by
  simp only [block214_20,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots718 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots719 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots720 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots721 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots722 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots723 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots724 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots725 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots726 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots727 s⟩))

theorem roots728 : ∀ s : Fin 7, test q728 (boxFor q728) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots729 : ∀ s : Fin 7, test q729 (boxFor q729) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots730 : ∀ s : Fin 7, test q730 (boxFor q730) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots731 : ∀ s : Fin 7, test q731 (boxFor q731) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots732 : ∀ s : Fin 7, test q732 (boxFor q732) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots733 : ∀ s : Fin 7, test q733 (boxFor q733) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots734 : ∀ s : Fin 7, test q734 (boxFor q734) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots735 : ∀ s : Fin 7, test q735 (boxFor q735) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots736 : ∀ s : Fin 7, test q736 (boxFor q736) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots737 : ∀ s : Fin 7, test q737 (boxFor q737) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_21 (q : Key) (hq : q ∈ block214_21) : Pass q := by
  simp only [block214_21,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots728 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots729 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots730 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots731 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots732 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots733 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots734 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots735 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots736 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots737 s⟩))

#check roots708
#check roots709
#check roots710
#check roots711
#check roots712
#check roots713
#check roots714
#check roots715
#check roots716
#check roots717
#check pass214_19
#check roots718
#check roots719
#check roots720
#check roots721
#check roots722
#check roots723
#check roots724
#check roots725
#check roots726
#check roots727
#check pass214_20
#check roots728
#check roots729
#check roots730
#check roots731
#check roots732
#check roots733
#check roots734
#check roots735
#check roots736
#check roots737
#check pass214_21
#print axioms roots708
#print axioms roots709
#print axioms roots710
#print axioms roots711
#print axioms roots712
#print axioms roots713
#print axioms roots714
#print axioms roots715
#print axioms roots716
#print axioms roots717
#print axioms pass214_19
#print axioms roots718
#print axioms roots719
#print axioms roots720
#print axioms roots721
#print axioms roots722
#print axioms roots723
#print axioms roots724
#print axioms roots725
#print axioms roots726
#print axioms roots727
#print axioms pass214_20
#print axioms roots728
#print axioms roots729
#print axioms roots730
#print axioms roots731
#print axioms roots732
#print axioms roots733
#print axioms roots734
#print axioms roots735
#print axioms roots736
#print axioms roots737
#print axioms pass214_21

end Binary73.F2E4
