import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin205_0 : ∀ s : Fin 7, test q205 (pinned q205 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin205_1 : ∀ s : Fin 7, test q205 (pinned q205 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin205_2 : ∀ s : Fin 7, test q205 (pinned q205 [3,0,1,1,2,1,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin205_3 : ∀ s : Fin 7, test q205 (pinned q205 [2,0,2,1,1,1,3]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin205_4 : ∀ s : Fin 7, test q205 (pinned q205 [3,1,2,0,1,1,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin205_5 : ∀ s : Fin 7, test q205 (pinned q205 [2,1,1,0,2,1,3]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin205_6 : ∀ s : Fin 7, test q205 (pinned q205 [3,0,1,0,1,2,3]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin205_7 : ∀ s : Fin 7, test q205 (pinned q205 [2,0,2,0,2,2,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split205 : Pass q205 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q205).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3] ∨ t = [3,0,1,0,1,2,3] ∨ t = [2,0,2,0,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] ∨ ns = [3,0,1,0,1,2,3] ∨ ns = [2,0,2,0,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin205_0 s⟩
  · exact fun s => ⟨_,pin205_1 s⟩
  · exact fun s => ⟨_,pin205_2 s⟩
  · exact fun s => ⟨_,pin205_3 s⟩
  · exact fun s => ⟨_,pin205_4 s⟩
  · exact fun s => ⟨_,pin205_5 s⟩
  · exact fun s => ⟨_,pin205_6 s⟩
  · exact fun s => ⟨_,pin205_7 s⟩
theorem roots206 : ∀ s : Fin 7, test q206 (boxFor q206) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots207 : ∀ s : Fin 7, test q207 (boxFor q207) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_3 (q : Key) (hq : q ∈ block125_3) : Pass q := by
  simp only [block125_3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact split205
  · exact Or.inr (Or.inl (fun s => ⟨_,roots206 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots207 s⟩))

theorem pin208_0 : ∀ s : Fin 7, test q208 (pinned q208 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin208_1 : ∀ s : Fin 7, test q208 (pinned q208 [2,1,3,2,2,1,3]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin208_2 : ∀ s : Fin 7, test q208 (pinned q208 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin208_3 : ∀ s : Fin 7, test q208 (pinned q208 [2,2,2,1,3,1,3]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split208 : Pass q208 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q208).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin208_0 s⟩
  · exact fun s => ⟨_,pin208_1 s⟩
  · exact fun s => ⟨_,pin208_2 s⟩
  · exact fun s => ⟨_,pin208_3 s⟩
theorem pin209_0 : ∀ s : Fin 7, test q209 (pinned q209 [3,0,1,1,2,1,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin209_1 : ∀ s : Fin 7, test q209 (pinned q209 [2,0,2,1,1,1,3]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin209_2 : ∀ s : Fin 7, test q209 (pinned q209 [3,1,2,0,1,1,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin209_3 : ∀ s : Fin 7, test q209 (pinned q209 [2,1,1,0,2,1,3]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split209 : Pass q209 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q209).all fun t =>
      decide (t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin209_0 s⟩
  · exact fun s => ⟨_,pin209_1 s⟩
  · exact fun s => ⟨_,pin209_2 s⟩
  · exact fun s => ⟨_,pin209_3 s⟩

theorem pass125_4 (q : Key) (hq : q ∈ block125_4) : Pass q := by
  simp only [block125_4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split208
  · exact split209

theorem pin210_0 : ∀ s : Fin 7, test q210 (pinned q210 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin210_1 : ∀ s : Fin 7, test q210 (pinned q210 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin210_2 : ∀ s : Fin 7, test q210 (pinned q210 [3,0,1,1,2,1,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin210_3 : ∀ s : Fin 7, test q210 (pinned q210 [2,0,2,1,3,1,1]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split210 : Pass q210 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q210).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,3,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,3,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin210_0 s⟩
  · exact fun s => ⟨_,pin210_1 s⟩
  · exact fun s => ⟨_,pin210_2 s⟩
  · exact fun s => ⟨_,pin210_3 s⟩
theorem pin211_0 : ∀ s : Fin 7, test q211 (pinned q211 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin211_1 : ∀ s : Fin 7, test q211 (pinned q211 [2,2,2,1,1,1,1]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin211_2 : ∀ s : Fin 7, test q211 (pinned q211 [3,1,2,0,1,1,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin211_3 : ∀ s : Fin 7, test q211 (pinned q211 [2,1,3,0,2,1,1]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split211 : Pass q211 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q211).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,3,0,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,3,0,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin211_0 s⟩
  · exact fun s => ⟨_,pin211_1 s⟩
  · exact fun s => ⟨_,pin211_2 s⟩
  · exact fun s => ⟨_,pin211_3 s⟩

theorem pass125_5 (q : Key) (hq : q ∈ block125_5) : Pass q := by
  simp only [block125_5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split210
  · exact split211

theorem pin212_0 : ∀ s : Fin 7, test q212 (pinned q212 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin212_1 : ∀ s : Fin 7, test q212 (pinned q212 [2,1,3,2,2,1,3]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin212_2 : ∀ s : Fin 7, test q212 (pinned q212 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin212_3 : ∀ s : Fin 7, test q212 (pinned q212 [2,2,2,1,3,1,3]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split212 : Pass q212 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q212).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin212_0 s⟩
  · exact fun s => ⟨_,pin212_1 s⟩
  · exact fun s => ⟨_,pin212_2 s⟩
  · exact fun s => ⟨_,pin212_3 s⟩
theorem pin213_0 : ∀ s : Fin 7, test q213 (pinned q213 [3,0,1,1,2,1,2]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin213_1 : ∀ s : Fin 7, test q213 (pinned q213 [2,0,2,1,1,1,3]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin213_2 : ∀ s : Fin 7, test q213 (pinned q213 [3,1,2,0,1,1,2]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin213_3 : ∀ s : Fin 7, test q213 (pinned q213 [2,1,1,0,2,1,3]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split213 : Pass q213 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q213).all fun t =>
      decide (t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin213_0 s⟩
  · exact fun s => ⟨_,pin213_1 s⟩
  · exact fun s => ⟨_,pin213_2 s⟩
  · exact fun s => ⟨_,pin213_3 s⟩

theorem pass125_6 (q : Key) (hq : q ∈ block125_6) : Pass q := by
  simp only [block125_6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split212
  · exact split213

#check pin205_0
#check pin205_1
#check pin205_2
#check pin205_3
#check pin205_4
#check pin205_5
#check pin205_6
#check pin205_7
#check split205
#check roots206
#check roots207
#check pass125_3
#check pin208_0
#check pin208_1
#check pin208_2
#check pin208_3
#check split208
#check pin209_0
#check pin209_1
#check pin209_2
#check pin209_3
#check split209
#check pass125_4
#check pin210_0
#check pin210_1
#check pin210_2
#check pin210_3
#check split210
#check pin211_0
#check pin211_1
#check pin211_2
#check pin211_3
#check split211
#check pass125_5
#check pin212_0
#check pin212_1
#check pin212_2
#check pin212_3
#check split212
#check pin213_0
#check pin213_1
#check pin213_2
#check pin213_3
#check split213
#check pass125_6
#print axioms pin205_0
#print axioms pin205_1
#print axioms pin205_2
#print axioms pin205_3
#print axioms pin205_4
#print axioms pin205_5
#print axioms pin205_6
#print axioms pin205_7
#print axioms split205
#print axioms roots206
#print axioms roots207
#print axioms pass125_3
#print axioms pin208_0
#print axioms pin208_1
#print axioms pin208_2
#print axioms pin208_3
#print axioms split208
#print axioms pin209_0
#print axioms pin209_1
#print axioms pin209_2
#print axioms pin209_3
#print axioms split209
#print axioms pass125_4
#print axioms pin210_0
#print axioms pin210_1
#print axioms pin210_2
#print axioms pin210_3
#print axioms split210
#print axioms pin211_0
#print axioms pin211_1
#print axioms pin211_2
#print axioms pin211_3
#print axioms split211
#print axioms pass125_5
#print axioms pin212_0
#print axioms pin212_1
#print axioms pin212_2
#print axioms pin212_3
#print axioms split212
#print axioms pin213_0
#print axioms pin213_1
#print axioms pin213_2
#print axioms pin213_3
#print axioms split213
#print axioms pass125_6

end Binary73.F2E4
