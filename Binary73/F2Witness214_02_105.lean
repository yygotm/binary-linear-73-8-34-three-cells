import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin615_0 : ∀ s : Fin 7, test q615 (pinned q615 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin615_1 : ∀ s : Fin 7, test q615 (pinned q615 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin615_2 : ∀ s : Fin 7, test q615 (pinned q615 [3,2,3,0,1,0,1]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin615_3 : ∀ s : Fin 7, test q615 (pinned q615 [2,2,2,0,2,0,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split615 : Pass q615 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q615).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,2,3,0,1,0,1] ∨ t = [2,2,2,0,2,0,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,2,3,0,1,0,1] ∨ ns = [2,2,2,0,2,0,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin615_0 s⟩
  · exact fun s => ⟨_,pin615_1 s⟩
  · exact fun s => ⟨_,pin615_2 s⟩
  · exact fun s => ⟨_,pin615_3 s⟩
theorem roots616 : ∀ s : Fin 7, test q616 (boxFor q616) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots617 : ∀ s : Fin 7, test q617 (boxFor q617) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots618 : ∀ s : Fin 7, test q618 (boxFor q618) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots619 : ∀ s : Fin 7, test q619 (boxFor q619) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots620 : ∀ s : Fin 7, test q620 (boxFor q620) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots621 : ∀ s : Fin 7, test q621 (boxFor q621) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_7 (q : Key) (hq : q ∈ block214_7) : Pass q := by
  simp only [block214_7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split615
  · exact Or.inr (Or.inl (fun s => ⟨_,roots616 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots617 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots618 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots619 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots620 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots621 s⟩))

theorem roots622 : ∀ s : Fin 7, test q622 (boxFor q622) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots623 : ∀ s : Fin 7, test q623 (boxFor q623) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin624_0 : ∀ s : Fin 7, test q624 (pinned q624 [3,2,3,2,3,2,3]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin624_1 : ∀ s : Fin 7, test q624 (pinned q624 [2,2,2,2,2,2,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin624_2 : ∀ s : Fin 7, test q624 (pinned q624 [3,1,2,2,3,1,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin624_3 : ∀ s : Fin 7, test q624 (pinned q624 [2,1,3,2,2,1,3]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ue 1 14,Route.ue 1 5,Route.ue 1 5,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split624 : Pass q624 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q624).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin624_0 s⟩
  · exact fun s => ⟨_,pin624_1 s⟩
  · exact fun s => ⟨_,pin624_2 s⟩
  · exact fun s => ⟨_,pin624_3 s⟩
theorem pin625_0 : ∀ s : Fin 7, test q625 (pinned q625 [3,1,2,1,2,2,3]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin625_1 : ∀ s : Fin 7, test q625 (pinned q625 [2,1,1,1,1,2,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin625_2 : ∀ s : Fin 7, test q625 (pinned q625 [3,0,1,1,2,1,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin625_3 : ∀ s : Fin 7, test q625 (pinned q625 [2,0,2,1,1,1,3]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ue 1 14,Route.ue 1 5,Route.ue 1 5,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split625 : Pass q625 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q625).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin625_0 s⟩
  · exact fun s => ⟨_,pin625_1 s⟩
  · exact fun s => ⟨_,pin625_2 s⟩
  · exact fun s => ⟨_,pin625_3 s⟩

theorem pass214_8 (q : Key) (hq : q ∈ block214_8) : Pass q := by
  simp only [block214_8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots622 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots623 s⟩))
  · exact split624
  · exact split625

theorem roots626 : ∀ s : Fin 7, test q626 (boxFor q626) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots627 : ∀ s : Fin 7, test q627 (boxFor q627) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin628_0 : ∀ s : Fin 7, test q628 (pinned q628 [3,2,3,2,3,2,3]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin628_1 : ∀ s : Fin 7, test q628 (pinned q628 [2,2,2,2,2,2,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin628_2 : ∀ s : Fin 7, test q628 (pinned q628 [3,1,2,2,3,1,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin628_3 : ∀ s : Fin 7, test q628 (pinned q628 [2,1,3,2,2,1,3]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split628 : Pass q628 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q628).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin628_0 s⟩
  · exact fun s => ⟨_,pin628_1 s⟩
  · exact fun s => ⟨_,pin628_2 s⟩
  · exact fun s => ⟨_,pin628_3 s⟩
theorem pin629_0 : ∀ s : Fin 7, test q629 (pinned q629 [3,1,2,1,2,2,3]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin629_1 : ∀ s : Fin 7, test q629 (pinned q629 [2,1,1,1,1,2,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin629_2 : ∀ s : Fin 7, test q629 (pinned q629 [3,0,1,1,2,1,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin629_3 : ∀ s : Fin 7, test q629 (pinned q629 [2,0,2,1,1,1,3]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split629 : Pass q629 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q629).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin629_0 s⟩
  · exact fun s => ⟨_,pin629_1 s⟩
  · exact fun s => ⟨_,pin629_2 s⟩
  · exact fun s => ⟨_,pin629_3 s⟩

theorem pass214_9 (q : Key) (hq : q ∈ block214_9) : Pass q := by
  simp only [block214_9,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots626 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots627 s⟩))
  · exact split628
  · exact split629

#check pin615_0
#check pin615_1
#check pin615_2
#check pin615_3
#check split615
#check roots616
#check roots617
#check roots618
#check roots619
#check roots620
#check roots621
#check pass214_7
#check roots622
#check roots623
#check pin624_0
#check pin624_1
#check pin624_2
#check pin624_3
#check split624
#check pin625_0
#check pin625_1
#check pin625_2
#check pin625_3
#check split625
#check pass214_8
#check roots626
#check roots627
#check pin628_0
#check pin628_1
#check pin628_2
#check pin628_3
#check split628
#check pin629_0
#check pin629_1
#check pin629_2
#check pin629_3
#check split629
#check pass214_9
#print axioms pin615_0
#print axioms pin615_1
#print axioms pin615_2
#print axioms pin615_3
#print axioms split615
#print axioms roots616
#print axioms roots617
#print axioms roots618
#print axioms roots619
#print axioms roots620
#print axioms roots621
#print axioms pass214_7
#print axioms roots622
#print axioms roots623
#print axioms pin624_0
#print axioms pin624_1
#print axioms pin624_2
#print axioms pin624_3
#print axioms split624
#print axioms pin625_0
#print axioms pin625_1
#print axioms pin625_2
#print axioms pin625_3
#print axioms split625
#print axioms pass214_8
#print axioms roots626
#print axioms roots627
#print axioms pin628_0
#print axioms pin628_1
#print axioms pin628_2
#print axioms pin628_3
#print axioms split628
#print axioms pin629_0
#print axioms pin629_1
#print axioms pin629_2
#print axioms pin629_3
#print axioms split629
#print axioms pass214_9

end Binary73.F2E4
