import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots759 : ∀ s : Fin 7, test q759 (boxFor q759) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin760_0 : ∀ s : Fin 7, test q760 (pinned q760 [3,1,2,2,3,1,2]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin760_1 : ∀ s : Fin 7, test q760 (pinned q760 [2,1,1,2,2,1,1]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin760_2 : ∀ s : Fin 7, test q760 (pinned q760 [3,0,1,1,2,1,2]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin760_3 : ∀ s : Fin 7, test q760 (pinned q760 [2,0,2,1,3,1,1]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split760 : Pass q760 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q760).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,3,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,3,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin760_0 s⟩
  · exact fun s => ⟨_,pin760_1 s⟩
  · exact fun s => ⟨_,pin760_2 s⟩
  · exact fun s => ⟨_,pin760_3 s⟩
theorem roots761 : ∀ s : Fin 7, test q761 (boxFor q761) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin762_0 : ∀ s : Fin 7, test q762 (pinned q762 [3,1,2,1,2,2,3]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 15,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin762_1 : ∀ s : Fin 7, test q762 (pinned q762 [2,1,3,1,3,2,2]) s
    ((![Route.ee 2 9,Route.ee 2 15,Route.fromE 9,Route.ee 2 9,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split762 : Pass q762 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q762).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin762_0 s⟩
  · exact fun s => ⟨_,pin762_1 s⟩
theorem pin763_0 : ∀ s : Fin 7, test q763 (pinned q763 [3,1,2,1,2,2,3]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 15,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin763_1 : ∀ s : Fin 7, test q763 (pinned q763 [2,1,1,1,1,2,2]) s
    ((![Route.ee 2 9,Route.ee 2 15,Route.fromE 9,Route.ee 2 9,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split763 : Pass q763 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q763).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin763_0 s⟩
  · exact fun s => ⟨_,pin763_1 s⟩

theorem pass214_25 (q : Key) (hq : q ∈ block214_25) : Pass q := by
  simp only [block214_25,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots759 s⟩))
  · exact split760
  · exact Or.inr (Or.inl (fun s => ⟨_,roots761 s⟩))
  · exact split762
  · exact split763

theorem pin764_0 : ∀ s : Fin 7, test q764 (pinned q764 [3,0,1,1,2,1,2]) s
    ((![Route.ee 2 9,Route.ee 2 15,Route.fromE 9,Route.ee 2 9,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin764_1 : ∀ s : Fin 7, test q764 (pinned q764 [2,0,2,1,3,1,1]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 15,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split764 : Pass q764 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q764).all fun t =>
      decide (t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,3,1,1])) = true := by decide +kernel
  have casesH : ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,3,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin764_0 s⟩
  · exact fun s => ⟨_,pin764_1 s⟩
theorem pin765_0 : ∀ s : Fin 7, test q765 (pinned q765 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 9,Route.ee 2 15,Route.fromE 9,Route.ee 2 9,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin765_1 : ∀ s : Fin 7, test q765 (pinned q765 [2,2,2,1,1,1,1]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 15,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split765 : Pass q765 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q765).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin765_0 s⟩
  · exact fun s => ⟨_,pin765_1 s⟩
theorem roots766 : ∀ s : Fin 7, test q766 (boxFor q766) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 2,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots767 : ∀ s : Fin 7, test q767 (boxFor q767) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 2,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots768 : ∀ s : Fin 7, test q768 (boxFor q768) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 2,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots769 : ∀ s : Fin 7, test q769 (boxFor q769) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 2,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots770 : ∀ s : Fin 7, test q770 (boxFor q770) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots771 : ∀ s : Fin 7, test q771 (boxFor q771) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_26 (q : Key) (hq : q ∈ block214_26) : Pass q := by
  simp only [block214_26,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split764
  · exact split765
  · exact Or.inr (Or.inl (fun s => ⟨_,roots766 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots767 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots768 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots769 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots770 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots771 s⟩))

theorem roots772 : ∀ s : Fin 7, test q772 (boxFor q772) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots773 : ∀ s : Fin 7, test q773 (boxFor q773) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin774_0 : ∀ s : Fin 7, test q774 (pinned q774 [3,2,3,2,3,2,3]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin774_1 : ∀ s : Fin 7, test q774 (pinned q774 [2,2,2,2,2,2,2]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split774 : Pass q774 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q774).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin774_0 s⟩
  · exact fun s => ⟨_,pin774_1 s⟩
theorem pin775_0 : ∀ s : Fin 7, test q775 (pinned q775 [3,1,2,1,2,2,3]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin775_1 : ∀ s : Fin 7, test q775 (pinned q775 [2,1,1,1,1,2,2]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split775 : Pass q775 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q775).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin775_0 s⟩
  · exact fun s => ⟨_,pin775_1 s⟩
theorem pin776_0 : ∀ s : Fin 7, test q776 (pinned q776 [3,1,2,2,3,1,2]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin776_1 : ∀ s : Fin 7, test q776 (pinned q776 [2,1,1,2,2,1,1]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split776 : Pass q776 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q776).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin776_0 s⟩
  · exact fun s => ⟨_,pin776_1 s⟩
theorem pin777_0 : ∀ s : Fin 7, test q777 (pinned q777 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin777_1 : ∀ s : Fin 7, test q777 (pinned q777 [2,2,2,1,1,1,1]) s
    ((![Route.ee 2 9,Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split777 : Pass q777 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q777).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin777_0 s⟩
  · exact fun s => ⟨_,pin777_1 s⟩

theorem pass214_27 (q : Key) (hq : q ∈ block214_27) : Pass q := by
  simp only [block214_27,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots772 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots773 s⟩))
  · exact split774
  · exact split775
  · exact split776
  · exact split777

#check roots759
#check pin760_0
#check pin760_1
#check pin760_2
#check pin760_3
#check split760
#check roots761
#check pin762_0
#check pin762_1
#check split762
#check pin763_0
#check pin763_1
#check split763
#check pass214_25
#check pin764_0
#check pin764_1
#check split764
#check pin765_0
#check pin765_1
#check split765
#check roots766
#check roots767
#check roots768
#check roots769
#check roots770
#check roots771
#check pass214_26
#check roots772
#check roots773
#check pin774_0
#check pin774_1
#check split774
#check pin775_0
#check pin775_1
#check split775
#check pin776_0
#check pin776_1
#check split776
#check pin777_0
#check pin777_1
#check split777
#check pass214_27
#print axioms roots759
#print axioms pin760_0
#print axioms pin760_1
#print axioms pin760_2
#print axioms pin760_3
#print axioms split760
#print axioms roots761
#print axioms pin762_0
#print axioms pin762_1
#print axioms split762
#print axioms pin763_0
#print axioms pin763_1
#print axioms split763
#print axioms pass214_25
#print axioms pin764_0
#print axioms pin764_1
#print axioms split764
#print axioms pin765_0
#print axioms pin765_1
#print axioms split765
#print axioms roots766
#print axioms roots767
#print axioms roots768
#print axioms roots769
#print axioms roots770
#print axioms roots771
#print axioms pass214_26
#print axioms roots772
#print axioms roots773
#print axioms pin774_0
#print axioms pin774_1
#print axioms split774
#print axioms pin775_0
#print axioms pin775_1
#print axioms split775
#print axioms pin776_0
#print axioms pin776_1
#print axioms split776
#print axioms pin777_0
#print axioms pin777_1
#print axioms split777
#print axioms pass214_27

end Binary73.F2E4
