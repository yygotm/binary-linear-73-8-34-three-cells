import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin802_0 : ∀ s : Fin 7, test q802 (pinned q802 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin802_1 : ∀ s : Fin 7, test q802 (pinned q802 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin802_2 : ∀ s : Fin 7, test q802 (pinned q802 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin802_3 : ∀ s : Fin 7, test q802 (pinned q802 [2,2,2,1,3,1,3]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split802 : Pass q802 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q802).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin802_0 s⟩
  · exact fun s => ⟨_,pin802_1 s⟩
  · exact fun s => ⟨_,pin802_2 s⟩
  · exact fun s => ⟨_,pin802_3 s⟩
theorem pin803_0 : ∀ s : Fin 7, test q803 (pinned q803 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin803_1 : ∀ s : Fin 7, test q803 (pinned q803 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin803_2 : ∀ s : Fin 7, test q803 (pinned q803 [3,1,2,0,1,1,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin803_3 : ∀ s : Fin 7, test q803 (pinned q803 [2,1,1,0,2,1,3]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split803 : Pass q803 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q803).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin803_0 s⟩
  · exact fun s => ⟨_,pin803_1 s⟩
  · exact fun s => ⟨_,pin803_2 s⟩
  · exact fun s => ⟨_,pin803_3 s⟩

theorem pass214_31 (q : Key) (hq : q ∈ block214_31) : Pass q := by
  simp only [block214_31,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split802
  · exact split803

theorem pin804_0 : ∀ s : Fin 7, test q804 (pinned q804 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin804_1 : ∀ s : Fin 7, test q804 (pinned q804 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin804_2 : ∀ s : Fin 7, test q804 (pinned q804 [3,1,2,1,2,0,1]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin804_3 : ∀ s : Fin 7, test q804 (pinned q804 [2,1,1,1,3,0,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split804 : Pass q804 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q804).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,1,2,1,2,0,1] ∨ t = [2,1,1,1,3,0,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,1,2,1,2,0,1] ∨ ns = [2,1,1,1,3,0,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin804_0 s⟩
  · exact fun s => ⟨_,pin804_1 s⟩
  · exact fun s => ⟨_,pin804_2 s⟩
  · exact fun s => ⟨_,pin804_3 s⟩
theorem pin805_0 : ∀ s : Fin 7, test q805 (pinned q805 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin805_1 : ∀ s : Fin 7, test q805 (pinned q805 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin805_2 : ∀ s : Fin 7, test q805 (pinned q805 [3,2,3,0,1,0,1]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin805_3 : ∀ s : Fin 7, test q805 (pinned q805 [2,2,2,0,2,0,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split805 : Pass q805 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q805).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,2,3,0,1,0,1] ∨ t = [2,2,2,0,2,0,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,2,3,0,1,0,1] ∨ ns = [2,2,2,0,2,0,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin805_0 s⟩
  · exact fun s => ⟨_,pin805_1 s⟩
  · exact fun s => ⟨_,pin805_2 s⟩
  · exact fun s => ⟨_,pin805_3 s⟩

theorem pass214_32 (q : Key) (hq : q ∈ block214_32) : Pass q := by
  simp only [block214_32,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split804
  · exact split805

theorem pin806_0 : ∀ s : Fin 7, test q806 (pinned q806 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin806_1 : ∀ s : Fin 7, test q806 (pinned q806 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin806_2 : ∀ s : Fin 7, test q806 (pinned q806 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin806_3 : ∀ s : Fin 7, test q806 (pinned q806 [2,2,2,1,3,1,3]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split806 : Pass q806 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q806).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin806_0 s⟩
  · exact fun s => ⟨_,pin806_1 s⟩
  · exact fun s => ⟨_,pin806_2 s⟩
  · exact fun s => ⟨_,pin806_3 s⟩
theorem pin807_0 : ∀ s : Fin 7, test q807 (pinned q807 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin807_1 : ∀ s : Fin 7, test q807 (pinned q807 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin807_2 : ∀ s : Fin 7, test q807 (pinned q807 [3,1,2,0,1,1,2]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin807_3 : ∀ s : Fin 7, test q807 (pinned q807 [2,1,1,0,2,1,3]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split807 : Pass q807 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q807).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin807_0 s⟩
  · exact fun s => ⟨_,pin807_1 s⟩
  · exact fun s => ⟨_,pin807_2 s⟩
  · exact fun s => ⟨_,pin807_3 s⟩

theorem pass214_33 (q : Key) (hq : q ∈ block214_33) : Pass q := by
  simp only [block214_33,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split806
  · exact split807

theorem pin808_0 : ∀ s : Fin 7, test q808 (pinned q808 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin808_1 : ∀ s : Fin 7, test q808 (pinned q808 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin808_2 : ∀ s : Fin 7, test q808 (pinned q808 [3,1,2,1,2,0,1]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin808_3 : ∀ s : Fin 7, test q808 (pinned q808 [2,1,1,1,3,0,2]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split808 : Pass q808 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q808).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,1,2,1,2,0,1] ∨ t = [2,1,1,1,3,0,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,1,2,1,2,0,1] ∨ ns = [2,1,1,1,3,0,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin808_0 s⟩
  · exact fun s => ⟨_,pin808_1 s⟩
  · exact fun s => ⟨_,pin808_2 s⟩
  · exact fun s => ⟨_,pin808_3 s⟩
theorem pin809_0 : ∀ s : Fin 7, test q809 (pinned q809 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin809_1 : ∀ s : Fin 7, test q809 (pinned q809 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin809_2 : ∀ s : Fin 7, test q809 (pinned q809 [3,2,3,0,1,0,1]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin809_3 : ∀ s : Fin 7, test q809 (pinned q809 [2,2,2,0,2,0,2]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split809 : Pass q809 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q809).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,2,3,0,1,0,1] ∨ t = [2,2,2,0,2,0,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,2,3,0,1,0,1] ∨ ns = [2,2,2,0,2,0,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin809_0 s⟩
  · exact fun s => ⟨_,pin809_1 s⟩
  · exact fun s => ⟨_,pin809_2 s⟩
  · exact fun s => ⟨_,pin809_3 s⟩
theorem roots810 : ∀ s : Fin 7, test q810 (boxFor q810) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots811 : ∀ s : Fin 7, test q811 (boxFor q811) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_34 (q : Key) (hq : q ∈ block214_34) : Pass q := by
  simp only [block214_34,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact split808
  · exact split809
  · exact Or.inr (Or.inl (fun s => ⟨_,roots810 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots811 s⟩))

#check pin802_0
#check pin802_1
#check pin802_2
#check pin802_3
#check split802
#check pin803_0
#check pin803_1
#check pin803_2
#check pin803_3
#check split803
#check pass214_31
#check pin804_0
#check pin804_1
#check pin804_2
#check pin804_3
#check split804
#check pin805_0
#check pin805_1
#check pin805_2
#check pin805_3
#check split805
#check pass214_32
#check pin806_0
#check pin806_1
#check pin806_2
#check pin806_3
#check split806
#check pin807_0
#check pin807_1
#check pin807_2
#check pin807_3
#check split807
#check pass214_33
#check pin808_0
#check pin808_1
#check pin808_2
#check pin808_3
#check split808
#check pin809_0
#check pin809_1
#check pin809_2
#check pin809_3
#check split809
#check roots810
#check roots811
#check pass214_34
#print axioms pin802_0
#print axioms pin802_1
#print axioms pin802_2
#print axioms pin802_3
#print axioms split802
#print axioms pin803_0
#print axioms pin803_1
#print axioms pin803_2
#print axioms pin803_3
#print axioms split803
#print axioms pass214_31
#print axioms pin804_0
#print axioms pin804_1
#print axioms pin804_2
#print axioms pin804_3
#print axioms split804
#print axioms pin805_0
#print axioms pin805_1
#print axioms pin805_2
#print axioms pin805_3
#print axioms split805
#print axioms pass214_32
#print axioms pin806_0
#print axioms pin806_1
#print axioms pin806_2
#print axioms pin806_3
#print axioms split806
#print axioms pin807_0
#print axioms pin807_1
#print axioms pin807_2
#print axioms pin807_3
#print axioms split807
#print axioms pass214_33
#print axioms pin808_0
#print axioms pin808_1
#print axioms pin808_2
#print axioms pin808_3
#print axioms split808
#print axioms pin809_0
#print axioms pin809_1
#print axioms pin809_2
#print axioms pin809_3
#print axioms split809
#print axioms roots810
#print axioms roots811
#print axioms pass214_34

end Binary73.F2E4
