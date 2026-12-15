import Binary73.F2Roots105
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin818_0 : ∀ s : Fin 7, test q818 (pinned q818 [3,2,3,2,3,2,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin818_1 : ∀ s : Fin 7, test q818 (pinned q818 [2,2,2,2,2,2,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin818_2 : ∀ s : Fin 7, test q818 (pinned q818 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin818_3 : ∀ s : Fin 7, test q818 (pinned q818 [2,1,3,2,2,1,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin818_4 : ∀ s : Fin 7, test q818 (pinned q818 [3,2,3,1,2,1,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin818_5 : ∀ s : Fin 7, test q818 (pinned q818 [2,2,2,1,3,1,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin818_6 : ∀ s : Fin 7, test q818 (pinned q818 [3,1,2,1,2,2,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin818_7 : ∀ s : Fin 7, test q818 (pinned q818 [2,1,3,1,3,2,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split818 : Pass q818 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q818).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin818_0 s⟩
  · exact fun s => ⟨_,pin818_1 s⟩
  · exact fun s => ⟨_,pin818_2 s⟩
  · exact fun s => ⟨_,pin818_3 s⟩
  · exact fun s => ⟨_,pin818_4 s⟩
  · exact fun s => ⟨_,pin818_5 s⟩
  · exact fun s => ⟨_,pin818_6 s⟩
  · exact fun s => ⟨_,pin818_7 s⟩

theorem pass215_0 (q : Key) (hq : q ∈ block215_0) : Pass q := by
  simp only [block215_0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact split818

theorem pin819_0 : ∀ s : Fin 7, test q819 (pinned q819 [3,2,3,2,3,2,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin819_1 : ∀ s : Fin 7, test q819 (pinned q819 [2,2,2,2,2,2,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin819_2 : ∀ s : Fin 7, test q819 (pinned q819 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin819_3 : ∀ s : Fin 7, test q819 (pinned q819 [2,1,3,2,2,1,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin819_4 : ∀ s : Fin 7, test q819 (pinned q819 [3,2,3,1,2,1,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin819_5 : ∀ s : Fin 7, test q819 (pinned q819 [2,2,2,1,3,1,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin819_6 : ∀ s : Fin 7, test q819 (pinned q819 [3,1,2,1,2,2,3]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin819_7 : ∀ s : Fin 7, test q819 (pinned q819 [2,1,3,1,3,2,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.fromE 5,Route.ue 3 5,Route.ue 3 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split819 : Pass q819 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q819).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin819_0 s⟩
  · exact fun s => ⟨_,pin819_1 s⟩
  · exact fun s => ⟨_,pin819_2 s⟩
  · exact fun s => ⟨_,pin819_3 s⟩
  · exact fun s => ⟨_,pin819_4 s⟩
  · exact fun s => ⟨_,pin819_5 s⟩
  · exact fun s => ⟨_,pin819_6 s⟩
  · exact fun s => ⟨_,pin819_7 s⟩
theorem roots820 : ∀ s : Fin 7, test q820 (boxFor q820) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots821 : ∀ s : Fin 7, test q821 (boxFor q821) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass215_1 (q : Key) (hq : q ∈ block215_1) : Pass q := by
  simp only [block215_1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact split819
  · exact Or.inr (Or.inl (fun s => ⟨_,roots820 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots821 s⟩))

theorem empty822 : boxFor q822 4 = [] := by decide +kernel
theorem empty823 : boxFor q823 4 = [] := by decide +kernel
theorem roots824 : ∀ s : Fin 7, test q824 (boxFor q824) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots825 : ∀ s : Fin 7, test q825 (boxFor q825) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty826 : boxFor q826 4 = [] := by decide +kernel
theorem empty827 : boxFor q827 4 = [] := by decide +kernel
theorem empty828 : boxFor q828 4 = [] := by decide +kernel
theorem empty829 : boxFor q829 4 = [] := by decide +kernel
theorem empty830 : boxFor q830 4 = [] := by decide +kernel
theorem empty831 : boxFor q831 4 = [] := by decide +kernel

theorem pass215_2 (q : Key) (hq : q ∈ block215_2) : Pass q := by
  simp only [block215_2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty822
  · exact Or.inl empty823
  · exact Or.inr (Or.inl (fun s => ⟨_,roots824 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots825 s⟩))
  · exact Or.inl empty826
  · exact Or.inl empty827
  · exact Or.inl empty828
  · exact Or.inl empty829
  · exact Or.inl empty830
  · exact Or.inl empty831

#check pin818_0
#check pin818_1
#check pin818_2
#check pin818_3
#check pin818_4
#check pin818_5
#check pin818_6
#check pin818_7
#check split818
#check pass215_0
#check pin819_0
#check pin819_1
#check pin819_2
#check pin819_3
#check pin819_4
#check pin819_5
#check pin819_6
#check pin819_7
#check split819
#check roots820
#check roots821
#check pass215_1
#check empty822
#check empty823
#check roots824
#check roots825
#check empty826
#check empty827
#check empty828
#check empty829
#check empty830
#check empty831
#check pass215_2
#print axioms pin818_0
#print axioms pin818_1
#print axioms pin818_2
#print axioms pin818_3
#print axioms pin818_4
#print axioms pin818_5
#print axioms pin818_6
#print axioms pin818_7
#print axioms split818
#print axioms pass215_0
#print axioms pin819_0
#print axioms pin819_1
#print axioms pin819_2
#print axioms pin819_3
#print axioms pin819_4
#print axioms pin819_5
#print axioms pin819_6
#print axioms pin819_7
#print axioms split819
#print axioms roots820
#print axioms roots821
#print axioms pass215_1
#print axioms empty822
#print axioms empty823
#print axioms roots824
#print axioms roots825
#print axioms empty826
#print axioms empty827
#print axioms empty828
#print axioms empty829
#print axioms empty830
#print axioms empty831
#print axioms pass215_2

end Binary73.F2E4
