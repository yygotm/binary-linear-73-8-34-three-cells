import Binary73.F2Roots105
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin894_0 : ∀ s : Fin 7, test q894 (pinned q894 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin894_1 : ∀ s : Fin 7, test q894 (pinned q894 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 6,Route.fromE 5,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem split894 : Pass q894 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q894).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin894_0 s⟩
  · exact fun s => ⟨_,pin894_1 s⟩
theorem pin895_0 : ∀ s : Fin 7, test q895 (pinned q895 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin895_1 : ∀ s : Fin 7, test q895 (pinned q895 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 6,Route.fromE 5,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem split895 : Pass q895 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q895).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin895_0 s⟩
  · exact fun s => ⟨_,pin895_1 s⟩
theorem pin896_0 : ∀ s : Fin 7, test q896 (pinned q896 [3,2,3,2,3,2,3]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin896_1 : ∀ s : Fin 7, test q896 (pinned q896 [2,2,2,2,2,2,2]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin896_2 : ∀ s : Fin 7, test q896 (pinned q896 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin896_3 : ∀ s : Fin 7, test q896 (pinned q896 [2,1,3,2,2,1,3]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split896 : Pass q896 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q896).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin896_0 s⟩
  · exact fun s => ⟨_,pin896_1 s⟩
  · exact fun s => ⟨_,pin896_2 s⟩
  · exact fun s => ⟨_,pin896_3 s⟩

theorem pass215_15 (q : Key) (hq : q ∈ block215_15) : Pass q := by
  simp only [block215_15,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact split894
  · exact split895
  · exact split896

theorem pin897_0 : ∀ s : Fin 7, test q897 (pinned q897 [3,1,2,1,2,2,3]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin897_1 : ∀ s : Fin 7, test q897 (pinned q897 [2,1,1,1,1,2,2]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin897_2 : ∀ s : Fin 7, test q897 (pinned q897 [3,0,1,1,2,1,2]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin897_3 : ∀ s : Fin 7, test q897 (pinned q897 [2,0,2,1,1,1,3]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split897 : Pass q897 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q897).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin897_0 s⟩
  · exact fun s => ⟨_,pin897_1 s⟩
  · exact fun s => ⟨_,pin897_2 s⟩
  · exact fun s => ⟨_,pin897_3 s⟩
theorem pin898_0 : ∀ s : Fin 7, test q898 (pinned q898 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin898_1 : ∀ s : Fin 7, test q898 (pinned q898 [2,1,1,2,2,1,1]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split898 : Pass q898 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q898).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin898_0 s⟩
  · exact fun s => ⟨_,pin898_1 s⟩
theorem pin899_0 : ∀ s : Fin 7, test q899 (pinned q899 [3,2,3,1,2,1,2]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin899_1 : ∀ s : Fin 7, test q899 (pinned q899 [2,2,2,1,1,1,1]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split899 : Pass q899 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q899).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin899_0 s⟩
  · exact fun s => ⟨_,pin899_1 s⟩
theorem pin900_0 : ∀ s : Fin 7, test q900 (pinned q900 [3,2,3,2,3,2,3]) s
    ((![Route.ue 3 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ue 1 9,Route.ue 1 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin900_1 : ∀ s : Fin 7, test q900 (pinned q900 [2,2,2,2,2,2,2]) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split900 : Pass q900 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q900).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin900_0 s⟩
  · exact fun s => ⟨_,pin900_1 s⟩

theorem pass215_16 (q : Key) (hq : q ∈ block215_16) : Pass q := by
  simp only [block215_16,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact split897
  · exact split898
  · exact split899
  · exact split900

theorem pin901_0 : ∀ s : Fin 7, test q901 (pinned q901 [3,1,2,1,2,2,3]) s
    ((![Route.ue 3 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ue 1 9,Route.ue 1 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin901_1 : ∀ s : Fin 7, test q901 (pinned q901 [2,1,1,1,1,2,2]) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split901 : Pass q901 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q901).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin901_0 s⟩
  · exact fun s => ⟨_,pin901_1 s⟩
theorem pin902_0 : ∀ s : Fin 7, test q902 (pinned q902 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin902_1 : ∀ s : Fin 7, test q902 (pinned q902 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 10,Route.fromE 9,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split902 : Pass q902 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q902).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin902_0 s⟩
  · exact fun s => ⟨_,pin902_1 s⟩
theorem pin903_0 : ∀ s : Fin 7, test q903 (pinned q903 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin903_1 : ∀ s : Fin 7, test q903 (pinned q903 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 10,Route.fromE 9,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split903 : Pass q903 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q903).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin903_0 s⟩
  · exact fun s => ⟨_,pin903_1 s⟩
theorem pin904_0 : ∀ s : Fin 7, test q904 (pinned q904 [3,2,3,2,3,2,3]) s
    ((![Route.ue 3 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin904_1 : ∀ s : Fin 7, test q904 (pinned q904 [2,2,2,2,2,2,2]) s
    ((![Route.ue 3 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split904 : Pass q904 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q904).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin904_0 s⟩
  · exact fun s => ⟨_,pin904_1 s⟩
theorem pin905_0 : ∀ s : Fin 7, test q905 (pinned q905 [3,1,2,1,2,2,3]) s
    ((![Route.ue 3 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin905_1 : ∀ s : Fin 7, test q905 (pinned q905 [2,1,1,1,1,2,2]) s
    ((![Route.ue 3 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split905 : Pass q905 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q905).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin905_0 s⟩
  · exact fun s => ⟨_,pin905_1 s⟩

theorem pass215_17 (q : Key) (hq : q ∈ block215_17) : Pass q := by
  simp only [block215_17,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split901
  · exact split902
  · exact split903
  · exact split904
  · exact split905

#check pin894_0
#check pin894_1
#check split894
#check pin895_0
#check pin895_1
#check split895
#check pin896_0
#check pin896_1
#check pin896_2
#check pin896_3
#check split896
#check pass215_15
#check pin897_0
#check pin897_1
#check pin897_2
#check pin897_3
#check split897
#check pin898_0
#check pin898_1
#check split898
#check pin899_0
#check pin899_1
#check split899
#check pin900_0
#check pin900_1
#check split900
#check pass215_16
#check pin901_0
#check pin901_1
#check split901
#check pin902_0
#check pin902_1
#check split902
#check pin903_0
#check pin903_1
#check split903
#check pin904_0
#check pin904_1
#check split904
#check pin905_0
#check pin905_1
#check split905
#check pass215_17
#print axioms pin894_0
#print axioms pin894_1
#print axioms split894
#print axioms pin895_0
#print axioms pin895_1
#print axioms split895
#print axioms pin896_0
#print axioms pin896_1
#print axioms pin896_2
#print axioms pin896_3
#print axioms split896
#print axioms pass215_15
#print axioms pin897_0
#print axioms pin897_1
#print axioms pin897_2
#print axioms pin897_3
#print axioms split897
#print axioms pin898_0
#print axioms pin898_1
#print axioms split898
#print axioms pin899_0
#print axioms pin899_1
#print axioms split899
#print axioms pin900_0
#print axioms pin900_1
#print axioms split900
#print axioms pass215_16
#print axioms pin901_0
#print axioms pin901_1
#print axioms split901
#print axioms pin902_0
#print axioms pin902_1
#print axioms split902
#print axioms pin903_0
#print axioms pin903_1
#print axioms split903
#print axioms pin904_0
#print axioms pin904_1
#print axioms split904
#print axioms pin905_0
#print axioms pin905_1
#print axioms split905
#print axioms pass215_17

end Binary73.F2E4
