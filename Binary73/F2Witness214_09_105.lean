import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin778_0 : ∀ s : Fin 7, test q778 (pinned q778 [3,2,3,2,3,2,3]) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 7 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin778_1 : ∀ s : Fin 7, test q778 (pinned q778 [2,2,2,2,2,2,2]) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 7 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split778 : Pass q778 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q778).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin778_0 s⟩
  · exact fun s => ⟨_,pin778_1 s⟩
theorem pin779_0 : ∀ s : Fin 7, test q779 (pinned q779 [3,1,2,1,2,2,3]) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 7 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin779_1 : ∀ s : Fin 7, test q779 (pinned q779 [2,1,1,1,1,2,2]) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 7 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split779 : Pass q779 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q779).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin779_0 s⟩
  · exact fun s => ⟨_,pin779_1 s⟩
theorem pin780_0 : ∀ s : Fin 7, test q780 (pinned q780 [3,1,2,2,3,1,2]) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 7 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin780_1 : ∀ s : Fin 7, test q780 (pinned q780 [2,1,1,2,2,1,1]) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 7 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split780 : Pass q780 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q780).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin780_0 s⟩
  · exact fun s => ⟨_,pin780_1 s⟩
theorem pin781_0 : ∀ s : Fin 7, test q781 (pinned q781 [3,2,3,1,2,1,2]) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 7 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin781_1 : ∀ s : Fin 7, test q781 (pinned q781 [2,2,2,1,1,1,1]) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 7 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split781 : Pass q781 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q781).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin781_0 s⟩
  · exact fun s => ⟨_,pin781_1 s⟩
theorem roots782 : ∀ s : Fin 7, test q782 (boxFor q782) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots783 : ∀ s : Fin 7, test q783 (boxFor q783) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 1,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_28 (q : Key) (hq : q ∈ block214_28) : Pass q := by
  simp only [block214_28,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact split778
  · exact split779
  · exact split780
  · exact split781
  · exact Or.inr (Or.inl (fun s => ⟨_,roots782 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots783 s⟩))

theorem roots784 : ∀ s : Fin 7, test q784 (boxFor q784) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots785 : ∀ s : Fin 7, test q785 (boxFor q785) s
    ((![Route.ee 1 10,Route.ee 1 10,Route.fromE 1,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots786 : ∀ s : Fin 7, test q786 (boxFor q786) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots787 : ∀ s : Fin 7, test q787 (boxFor q787) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots788 : ∀ s : Fin 7, test q788 (boxFor q788) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots789 : ∀ s : Fin 7, test q789 (boxFor q789) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots790 : ∀ s : Fin 7, test q790 (boxFor q790) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots791 : ∀ s : Fin 7, test q791 (boxFor q791) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots792 : ∀ s : Fin 7, test q792 (boxFor q792) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots793 : ∀ s : Fin 7, test q793 (boxFor q793) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_29 (q : Key) (hq : q ∈ block214_29) : Pass q := by
  simp only [block214_29,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots784 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots785 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots786 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots787 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots788 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots789 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots790 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots791 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots792 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots793 s⟩))

theorem roots794 : ∀ s : Fin 7, test q794 (boxFor q794) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots795 : ∀ s : Fin 7, test q795 (boxFor q795) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots796 : ∀ s : Fin 7, test q796 (boxFor q796) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots797 : ∀ s : Fin 7, test q797 (boxFor q797) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots798 : ∀ s : Fin 7, test q798 (boxFor q798) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots799 : ∀ s : Fin 7, test q799 (boxFor q799) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots800 : ∀ s : Fin 7, test q800 (boxFor q800) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots801 : ∀ s : Fin 7, test q801 (boxFor q801) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_30 (q : Key) (hq : q ∈ block214_30) : Pass q := by
  simp only [block214_30,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots794 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots795 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots796 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots797 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots798 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots799 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots800 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots801 s⟩))

#check pin778_0
#check pin778_1
#check split778
#check pin779_0
#check pin779_1
#check split779
#check pin780_0
#check pin780_1
#check split780
#check pin781_0
#check pin781_1
#check split781
#check roots782
#check roots783
#check pass214_28
#check roots784
#check roots785
#check roots786
#check roots787
#check roots788
#check roots789
#check roots790
#check roots791
#check roots792
#check roots793
#check pass214_29
#check roots794
#check roots795
#check roots796
#check roots797
#check roots798
#check roots799
#check roots800
#check roots801
#check pass214_30
#print axioms pin778_0
#print axioms pin778_1
#print axioms split778
#print axioms pin779_0
#print axioms pin779_1
#print axioms split779
#print axioms pin780_0
#print axioms pin780_1
#print axioms split780
#print axioms pin781_0
#print axioms pin781_1
#print axioms split781
#print axioms roots782
#print axioms roots783
#print axioms pass214_28
#print axioms roots784
#print axioms roots785
#print axioms roots786
#print axioms roots787
#print axioms roots788
#print axioms roots789
#print axioms roots790
#print axioms roots791
#print axioms roots792
#print axioms roots793
#print axioms pass214_29
#print axioms roots794
#print axioms roots795
#print axioms roots796
#print axioms roots797
#print axioms roots798
#print axioms roots799
#print axioms roots800
#print axioms roots801
#print axioms pass214_30

end Binary73.F2E4
