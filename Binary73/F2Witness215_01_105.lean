import Binary73.F2Roots105
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem empty832 : boxFor q832 4 = [] := by decide +kernel
theorem empty833 : boxFor q833 4 = [] := by decide +kernel
theorem empty834 : boxFor q834 4 = [] := by decide +kernel
theorem empty835 : boxFor q835 4 = [] := by decide +kernel
theorem pin836_0 : ∀ s : Fin 7, test q836 (pinned q836 [3,2,3,2,3,2,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin836_1 : ∀ s : Fin 7, test q836 (pinned q836 [2,2,2,2,2,2,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin836_2 : ∀ s : Fin 7, test q836 (pinned q836 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 5,Route.ue 3 5,Route.fromE 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin836_3 : ∀ s : Fin 7, test q836 (pinned q836 [2,1,3,2,2,1,3]) s
    ((![Route.ue 1 6,Route.ee 5 6,Route.fromE 6,Route.ue 1 6,Route.ue 1 6,Route.ue 1 6,Route.ue 1 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem split836 : Pass q836 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q836).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin836_0 s⟩
  · exact fun s => ⟨_,pin836_1 s⟩
  · exact fun s => ⟨_,pin836_2 s⟩
  · exact fun s => ⟨_,pin836_3 s⟩

theorem pass215_3 (q : Key) (hq : q ∈ block215_3) : Pass q := by
  simp only [block215_3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty832
  · exact Or.inl empty833
  · exact Or.inl empty834
  · exact Or.inl empty835
  · exact split836

theorem pin837_0 : ∀ s : Fin 7, test q837 (pinned q837 [3,1,2,1,2,2,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin837_1 : ∀ s : Fin 7, test q837 (pinned q837 [2,1,1,1,1,2,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin837_2 : ∀ s : Fin 7, test q837 (pinned q837 [3,0,1,1,2,1,2]) s
    ((![Route.ue 1 6,Route.ee 5 6,Route.fromE 6,Route.ue 1 6,Route.ue 1 6,Route.ue 1 6,Route.ue 1 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin837_3 : ∀ s : Fin 7, test q837 (pinned q837 [2,0,2,1,1,1,3]) s
    ((![Route.ue 3 5,Route.ue 3 5,Route.fromE 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split837 : Pass q837 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q837).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin837_0 s⟩
  · exact fun s => ⟨_,pin837_1 s⟩
  · exact fun s => ⟨_,pin837_2 s⟩
  · exact fun s => ⟨_,pin837_3 s⟩
theorem pin838_0 : ∀ s : Fin 7, test q838 (pinned q838 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin838_1 : ∀ s : Fin 7, test q838 (pinned q838 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 5,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem split838 : Pass q838 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q838).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin838_0 s⟩
  · exact fun s => ⟨_,pin838_1 s⟩
theorem pin839_0 : ∀ s : Fin 7, test q839 (pinned q839 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 5,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin839_1 : ∀ s : Fin 7, test q839 (pinned q839 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split839 : Pass q839 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q839).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin839_0 s⟩
  · exact fun s => ⟨_,pin839_1 s⟩

theorem pass215_4 (q : Key) (hq : q ∈ block215_4) : Pass q := by
  simp only [block215_4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact split837
  · exact split838
  · exact split839

theorem pin840_0 : ∀ s : Fin 7, test q840 (pinned q840 [3,2,3,2,3,2,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin840_1 : ∀ s : Fin 7, test q840 (pinned q840 [2,2,2,2,2,2,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin840_2 : ∀ s : Fin 7, test q840 (pinned q840 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 5,Route.ue 3 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin840_3 : ∀ s : Fin 7, test q840 (pinned q840 [2,1,3,2,2,1,3]) s
    ((![Route.ue 3 5,Route.ue 3 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split840 : Pass q840 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q840).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin840_0 s⟩
  · exact fun s => ⟨_,pin840_1 s⟩
  · exact fun s => ⟨_,pin840_2 s⟩
  · exact fun s => ⟨_,pin840_3 s⟩
theorem pin841_0 : ∀ s : Fin 7, test q841 (pinned q841 [3,1,2,1,2,2,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin841_1 : ∀ s : Fin 7, test q841 (pinned q841 [2,1,1,1,1,2,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin841_2 : ∀ s : Fin 7, test q841 (pinned q841 [3,0,1,1,2,1,2]) s
    ((![Route.ue 3 5,Route.ue 3 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin841_3 : ∀ s : Fin 7, test q841 (pinned q841 [2,0,2,1,1,1,3]) s
    ((![Route.ue 3 5,Route.ue 3 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split841 : Pass q841 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q841).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin841_0 s⟩
  · exact fun s => ⟨_,pin841_1 s⟩
  · exact fun s => ⟨_,pin841_2 s⟩
  · exact fun s => ⟨_,pin841_3 s⟩
theorem pin842_0 : ∀ s : Fin 7, test q842 (pinned q842 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin842_1 : ∀ s : Fin 7, test q842 (pinned q842 [2,1,1,2,2,1,1]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split842 : Pass q842 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q842).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin842_0 s⟩
  · exact fun s => ⟨_,pin842_1 s⟩

theorem pass215_5 (q : Key) (hq : q ∈ block215_5) : Pass q := by
  simp only [block215_5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact split840
  · exact split841
  · exact split842

#check empty832
#check empty833
#check empty834
#check empty835
#check pin836_0
#check pin836_1
#check pin836_2
#check pin836_3
#check split836
#check pass215_3
#check pin837_0
#check pin837_1
#check pin837_2
#check pin837_3
#check split837
#check pin838_0
#check pin838_1
#check split838
#check pin839_0
#check pin839_1
#check split839
#check pass215_4
#check pin840_0
#check pin840_1
#check pin840_2
#check pin840_3
#check split840
#check pin841_0
#check pin841_1
#check pin841_2
#check pin841_3
#check split841
#check pin842_0
#check pin842_1
#check split842
#check pass215_5
#print axioms empty832
#print axioms empty833
#print axioms empty834
#print axioms empty835
#print axioms pin836_0
#print axioms pin836_1
#print axioms pin836_2
#print axioms pin836_3
#print axioms split836
#print axioms pass215_3
#print axioms pin837_0
#print axioms pin837_1
#print axioms pin837_2
#print axioms pin837_3
#print axioms split837
#print axioms pin838_0
#print axioms pin838_1
#print axioms split838
#print axioms pin839_0
#print axioms pin839_1
#print axioms split839
#print axioms pass215_4
#print axioms pin840_0
#print axioms pin840_1
#print axioms pin840_2
#print axioms pin840_3
#print axioms split840
#print axioms pin841_0
#print axioms pin841_1
#print axioms pin841_2
#print axioms pin841_3
#print axioms split841
#print axioms pin842_0
#print axioms pin842_1
#print axioms split842
#print axioms pass215_5

end Binary73.F2E4
