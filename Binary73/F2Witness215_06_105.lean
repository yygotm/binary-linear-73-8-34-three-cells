import Binary73.F2Roots105
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin906_0 : ∀ s : Fin 7, test q906 (pinned q906 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin906_1 : ∀ s : Fin 7, test q906 (pinned q906 [2,1,1,2,2,1,1]) s
    ((![Route.ue 3 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split906 : Pass q906 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q906).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin906_0 s⟩
  · exact fun s => ⟨_,pin906_1 s⟩
theorem pin907_0 : ∀ s : Fin 7, test q907 (pinned q907 [3,2,3,1,2,1,2]) s
    ((![Route.ue 3 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin907_1 : ∀ s : Fin 7, test q907 (pinned q907 [2,2,2,1,1,1,1]) s
    ((![Route.ue 3 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split907 : Pass q907 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q907).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin907_0 s⟩
  · exact fun s => ⟨_,pin907_1 s⟩
theorem pin908_0 : ∀ s : Fin 7, test q908 (pinned q908 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 1,Route.fromE 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin908_1 : ∀ s : Fin 7, test q908 (pinned q908 [2,1,3,2,2,1,3]) s
    ((![Route.ue 3 2,Route.fromE 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split908 : Pass q908 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q908).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin908_0 s⟩
  · exact fun s => ⟨_,pin908_1 s⟩
theorem pin909_0 : ∀ s : Fin 7, test q909 (pinned q909 [3,0,1,1,2,1,2]) s
    ((![Route.ue 3 1,Route.fromE 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin909_1 : ∀ s : Fin 7, test q909 (pinned q909 [2,0,2,1,1,1,3]) s
    ((![Route.ue 3 2,Route.fromE 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split909 : Pass q909 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q909).all fun t =>
      decide (t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin909_0 s⟩
  · exact fun s => ⟨_,pin909_1 s⟩
theorem pin910_0 : ∀ s : Fin 7, test q910 (pinned q910 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 1,Route.fromE 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin910_1 : ∀ s : Fin 7, test q910 (pinned q910 [2,1,1,2,2,1,1]) s
    ((![Route.ue 3 2,Route.fromE 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split910 : Pass q910 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q910).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin910_0 s⟩
  · exact fun s => ⟨_,pin910_1 s⟩

theorem pass215_18 (q : Key) (hq : q ∈ block215_18) : Pass q := by
  simp only [block215_18,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split906
  · exact split907
  · exact split908
  · exact split909
  · exact split910

theorem pin911_0 : ∀ s : Fin 7, test q911 (pinned q911 [3,2,3,1,2,1,2]) s
    ((![Route.ue 3 1,Route.fromE 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin911_1 : ∀ s : Fin 7, test q911 (pinned q911 [2,2,2,1,1,1,1]) s
    ((![Route.ue 3 2,Route.fromE 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split911 : Pass q911 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q911).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin911_0 s⟩
  · exact fun s => ⟨_,pin911_1 s⟩
theorem pin912_0 : ∀ s : Fin 7, test q912 (pinned q912 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin912_1 : ∀ s : Fin 7, test q912 (pinned q912 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split912 : Pass q912 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q912).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin912_0 s⟩
  · exact fun s => ⟨_,pin912_1 s⟩
theorem pin913_0 : ∀ s : Fin 7, test q913 (pinned q913 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin913_1 : ∀ s : Fin 7, test q913 (pinned q913 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split913 : Pass q913 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q913).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin913_0 s⟩
  · exact fun s => ⟨_,pin913_1 s⟩
theorem pin914_0 : ∀ s : Fin 7, test q914 (pinned q914 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin914_1 : ∀ s : Fin 7, test q914 (pinned q914 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split914 : Pass q914 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q914).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin914_0 s⟩
  · exact fun s => ⟨_,pin914_1 s⟩
theorem pin915_0 : ∀ s : Fin 7, test q915 (pinned q915 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin915_1 : ∀ s : Fin 7, test q915 (pinned q915 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split915 : Pass q915 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q915).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin915_0 s⟩
  · exact fun s => ⟨_,pin915_1 s⟩

theorem pass215_19 (q : Key) (hq : q ∈ block215_19) : Pass q := by
  simp only [block215_19,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split911
  · exact split912
  · exact split913
  · exact split914
  · exact split915

theorem pin916_0 : ∀ s : Fin 7, test q916 (pinned q916 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin916_1 : ∀ s : Fin 7, test q916 (pinned q916 [2,1,3,2,2,1,3]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split916 : Pass q916 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q916).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin916_0 s⟩
  · exact fun s => ⟨_,pin916_1 s⟩
theorem pin917_0 : ∀ s : Fin 7, test q917 (pinned q917 [3,0,1,1,2,1,2]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin917_1 : ∀ s : Fin 7, test q917 (pinned q917 [2,0,2,1,1,1,3]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split917 : Pass q917 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q917).all fun t =>
      decide (t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin917_0 s⟩
  · exact fun s => ⟨_,pin917_1 s⟩
theorem pin918_0 : ∀ s : Fin 7, test q918 (pinned q918 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin918_1 : ∀ s : Fin 7, test q918 (pinned q918 [2,1,1,2,2,1,1]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split918 : Pass q918 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q918).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin918_0 s⟩
  · exact fun s => ⟨_,pin918_1 s⟩
theorem pin919_0 : ∀ s : Fin 7, test q919 (pinned q919 [3,2,3,1,2,1,2]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin919_1 : ∀ s : Fin 7, test q919 (pinned q919 [2,2,2,1,1,1,1]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split919 : Pass q919 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q919).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin919_0 s⟩
  · exact fun s => ⟨_,pin919_1 s⟩
theorem pin920_0 : ∀ s : Fin 7, test q920 (pinned q920 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin920_1 : ∀ s : Fin 7, test q920 (pinned q920 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split920 : Pass q920 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q920).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin920_0 s⟩
  · exact fun s => ⟨_,pin920_1 s⟩

theorem pass215_20 (q : Key) (hq : q ∈ block215_20) : Pass q := by
  simp only [block215_20,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split916
  · exact split917
  · exact split918
  · exact split919
  · exact split920

#check pin906_0
#check pin906_1
#check split906
#check pin907_0
#check pin907_1
#check split907
#check pin908_0
#check pin908_1
#check split908
#check pin909_0
#check pin909_1
#check split909
#check pin910_0
#check pin910_1
#check split910
#check pass215_18
#check pin911_0
#check pin911_1
#check split911
#check pin912_0
#check pin912_1
#check split912
#check pin913_0
#check pin913_1
#check split913
#check pin914_0
#check pin914_1
#check split914
#check pin915_0
#check pin915_1
#check split915
#check pass215_19
#check pin916_0
#check pin916_1
#check split916
#check pin917_0
#check pin917_1
#check split917
#check pin918_0
#check pin918_1
#check split918
#check pin919_0
#check pin919_1
#check split919
#check pin920_0
#check pin920_1
#check split920
#check pass215_20
#print axioms pin906_0
#print axioms pin906_1
#print axioms split906
#print axioms pin907_0
#print axioms pin907_1
#print axioms split907
#print axioms pin908_0
#print axioms pin908_1
#print axioms split908
#print axioms pin909_0
#print axioms pin909_1
#print axioms split909
#print axioms pin910_0
#print axioms pin910_1
#print axioms split910
#print axioms pass215_18
#print axioms pin911_0
#print axioms pin911_1
#print axioms split911
#print axioms pin912_0
#print axioms pin912_1
#print axioms split912
#print axioms pin913_0
#print axioms pin913_1
#print axioms split913
#print axioms pin914_0
#print axioms pin914_1
#print axioms split914
#print axioms pin915_0
#print axioms pin915_1
#print axioms split915
#print axioms pass215_19
#print axioms pin916_0
#print axioms pin916_1
#print axioms split916
#print axioms pin917_0
#print axioms pin917_1
#print axioms split917
#print axioms pin918_0
#print axioms pin918_1
#print axioms split918
#print axioms pin919_0
#print axioms pin919_1
#print axioms split919
#print axioms pin920_0
#print axioms pin920_1
#print axioms split920
#print axioms pass215_20

end Binary73.F2E4
