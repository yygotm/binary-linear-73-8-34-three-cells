import Binary73.F2Roots105
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin921_0 : ∀ s : Fin 7, test q921 (pinned q921 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin921_1 : ∀ s : Fin 7, test q921 (pinned q921 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split921 : Pass q921 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q921).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin921_0 s⟩
  · exact fun s => ⟨_,pin921_1 s⟩
theorem pin922_0 : ∀ s : Fin 7, test q922 (pinned q922 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin922_1 : ∀ s : Fin 7, test q922 (pinned q922 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split922 : Pass q922 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q922).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin922_0 s⟩
  · exact fun s => ⟨_,pin922_1 s⟩
theorem pin923_0 : ∀ s : Fin 7, test q923 (pinned q923 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin923_1 : ∀ s : Fin 7, test q923 (pinned q923 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split923 : Pass q923 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q923).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin923_0 s⟩
  · exact fun s => ⟨_,pin923_1 s⟩
theorem pin924_0 : ∀ s : Fin 7, test q924 (pinned q924 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin924_1 : ∀ s : Fin 7, test q924 (pinned q924 [2,2,2,2,2,2,2]) s
    ((![Route.ue 1 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 13 14,Route.ee 3 14,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split924 : Pass q924 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q924).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin924_0 s⟩
  · exact fun s => ⟨_,pin924_1 s⟩
theorem pin925_0 : ∀ s : Fin 7, test q925 (pinned q925 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin925_1 : ∀ s : Fin 7, test q925 (pinned q925 [2,1,1,1,1,2,2]) s
    ((![Route.ue 1 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 13 14,Route.ee 3 14,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split925 : Pass q925 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q925).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin925_0 s⟩
  · exact fun s => ⟨_,pin925_1 s⟩

theorem pass215_21 (q : Key) (hq : q ∈ block215_21) : Pass q := by
  simp only [block215_21,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split921
  · exact split922
  · exact split923
  · exact split924
  · exact split925

theorem pin926_0 : ∀ s : Fin 7, test q926 (pinned q926 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin926_1 : ∀ s : Fin 7, test q926 (pinned q926 [2,1,1,2,2,1,1]) s
    ((![Route.ue 1 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 13 14,Route.ee 3 14,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split926 : Pass q926 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q926).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin926_0 s⟩
  · exact fun s => ⟨_,pin926_1 s⟩
theorem pin927_0 : ∀ s : Fin 7, test q927 (pinned q927 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin927_1 : ∀ s : Fin 7, test q927 (pinned q927 [2,2,2,1,1,1,1]) s
    ((![Route.ue 1 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 13 14,Route.ee 3 14,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split927 : Pass q927 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q927).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin927_0 s⟩
  · exact fun s => ⟨_,pin927_1 s⟩
theorem pin928_0 : ∀ s : Fin 7, test q928 (pinned q928 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 14,Route.fromE 13,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin928_1 : ∀ s : Fin 7, test q928 (pinned q928 [2,2,2,2,2,2,2]) s
    ((![Route.ue 1 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 13 14,Route.ue 3 13,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split928 : Pass q928 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q928).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin928_0 s⟩
  · exact fun s => ⟨_,pin928_1 s⟩
theorem pin929_0 : ∀ s : Fin 7, test q929 (pinned q929 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 14,Route.fromE 13,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin929_1 : ∀ s : Fin 7, test q929 (pinned q929 [2,1,1,1,1,2,2]) s
    ((![Route.ue 1 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 13 14,Route.ue 3 13,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split929 : Pass q929 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q929).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin929_0 s⟩
  · exact fun s => ⟨_,pin929_1 s⟩
theorem pin930_0 : ∀ s : Fin 7, test q930 (pinned q930 [3,1,2,2,3,1,2]) s
    ((![Route.ue 1 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 13 14,Route.ue 3 13,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin930_1 : ∀ s : Fin 7, test q930 (pinned q930 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 14,Route.fromE 13,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split930 : Pass q930 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q930).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin930_0 s⟩
  · exact fun s => ⟨_,pin930_1 s⟩

theorem pass215_22 (q : Key) (hq : q ∈ block215_22) : Pass q := by
  simp only [block215_22,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split926
  · exact split927
  · exact split928
  · exact split929
  · exact split930

theorem pin931_0 : ∀ s : Fin 7, test q931 (pinned q931 [3,2,3,1,2,1,2]) s
    ((![Route.ue 1 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 13 14,Route.ue 3 13,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin931_1 : ∀ s : Fin 7, test q931 (pinned q931 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 14,Route.fromE 13,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split931 : Pass q931 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q931).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin931_0 s⟩
  · exact fun s => ⟨_,pin931_1 s⟩

theorem pass215_23 (q : Key) (hq : q ∈ block215_23) : Pass q := by
  simp only [block215_23,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact split931

#check pin921_0
#check pin921_1
#check split921
#check pin922_0
#check pin922_1
#check split922
#check pin923_0
#check pin923_1
#check split923
#check pin924_0
#check pin924_1
#check split924
#check pin925_0
#check pin925_1
#check split925
#check pass215_21
#check pin926_0
#check pin926_1
#check split926
#check pin927_0
#check pin927_1
#check split927
#check pin928_0
#check pin928_1
#check split928
#check pin929_0
#check pin929_1
#check split929
#check pin930_0
#check pin930_1
#check split930
#check pass215_22
#check pin931_0
#check pin931_1
#check split931
#check pass215_23
#print axioms pin921_0
#print axioms pin921_1
#print axioms split921
#print axioms pin922_0
#print axioms pin922_1
#print axioms split922
#print axioms pin923_0
#print axioms pin923_1
#print axioms split923
#print axioms pin924_0
#print axioms pin924_1
#print axioms split924
#print axioms pin925_0
#print axioms pin925_1
#print axioms split925
#print axioms pass215_21
#print axioms pin926_0
#print axioms pin926_1
#print axioms split926
#print axioms pin927_0
#print axioms pin927_1
#print axioms split927
#print axioms pin928_0
#print axioms pin928_1
#print axioms split928
#print axioms pin929_0
#print axioms pin929_1
#print axioms split929
#print axioms pin930_0
#print axioms pin930_1
#print axioms split930
#print axioms pass215_22
#print axioms pin931_0
#print axioms pin931_1
#print axioms split931
#print axioms pass215_23

end Binary73.F2E4
