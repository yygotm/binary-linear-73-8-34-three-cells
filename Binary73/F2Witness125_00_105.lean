import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin200_0 : ∀ s : Fin 7, test q200 (pinned q200 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin200_1 : ∀ s : Fin 7, test q200 (pinned q200 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin200_2 : ∀ s : Fin 7, test q200 (pinned q200 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin200_3 : ∀ s : Fin 7, test q200 (pinned q200 [2,1,3,2,2,1,3]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin200_4 : ∀ s : Fin 7, test q200 (pinned q200 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin200_5 : ∀ s : Fin 7, test q200 (pinned q200 [2,2,2,1,3,1,3]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin200_6 : ∀ s : Fin 7, test q200 (pinned q200 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin200_7 : ∀ s : Fin 7, test q200 (pinned q200 [2,1,3,1,3,2,2]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split200 : Pass q200 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q200).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin200_0 s⟩
  · exact fun s => ⟨_,pin200_1 s⟩
  · exact fun s => ⟨_,pin200_2 s⟩
  · exact fun s => ⟨_,pin200_3 s⟩
  · exact fun s => ⟨_,pin200_4 s⟩
  · exact fun s => ⟨_,pin200_5 s⟩
  · exact fun s => ⟨_,pin200_6 s⟩
  · exact fun s => ⟨_,pin200_7 s⟩

theorem pass125_0 (q : Key) (hq : q ∈ block125_0) : Pass q := by
  simp only [block125_0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact split200

theorem pin201_0 : ∀ s : Fin 7, test q201 (pinned q201 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin201_1 : ∀ s : Fin 7, test q201 (pinned q201 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin201_2 : ∀ s : Fin 7, test q201 (pinned q201 [3,0,1,1,2,1,2]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin201_3 : ∀ s : Fin 7, test q201 (pinned q201 [2,0,2,1,1,1,3]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin201_4 : ∀ s : Fin 7, test q201 (pinned q201 [3,1,2,0,1,1,2]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin201_5 : ∀ s : Fin 7, test q201 (pinned q201 [2,1,1,0,2,1,3]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin201_6 : ∀ s : Fin 7, test q201 (pinned q201 [3,0,1,0,1,2,3]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin201_7 : ∀ s : Fin 7, test q201 (pinned q201 [2,0,2,0,2,2,2]) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split201 : Pass q201 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q201).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3] ∨ t = [3,0,1,0,1,2,3] ∨ t = [2,0,2,0,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] ∨ ns = [3,0,1,0,1,2,3] ∨ ns = [2,0,2,0,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin201_0 s⟩
  · exact fun s => ⟨_,pin201_1 s⟩
  · exact fun s => ⟨_,pin201_2 s⟩
  · exact fun s => ⟨_,pin201_3 s⟩
  · exact fun s => ⟨_,pin201_4 s⟩
  · exact fun s => ⟨_,pin201_5 s⟩
  · exact fun s => ⟨_,pin201_6 s⟩
  · exact fun s => ⟨_,pin201_7 s⟩
theorem roots202 : ∀ s : Fin 7, test q202 (boxFor q202) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots203 : ∀ s : Fin 7, test q203 (boxFor q203) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_1 (q : Key) (hq : q ∈ block125_1) : Pass q := by
  simp only [block125_1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact split201
  · exact Or.inr (Or.inl (fun s => ⟨_,roots202 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots203 s⟩))

theorem pin204_0 : ∀ s : Fin 7, test q204 (pinned q204 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin204_1 : ∀ s : Fin 7, test q204 (pinned q204 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin204_2 : ∀ s : Fin 7, test q204 (pinned q204 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin204_3 : ∀ s : Fin 7, test q204 (pinned q204 [2,1,3,2,2,1,3]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin204_4 : ∀ s : Fin 7, test q204 (pinned q204 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin204_5 : ∀ s : Fin 7, test q204 (pinned q204 [2,2,2,1,3,1,3]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin204_6 : ∀ s : Fin 7, test q204 (pinned q204 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin204_7 : ∀ s : Fin 7, test q204 (pinned q204 [2,1,3,1,3,2,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split204 : Pass q204 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q204).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin204_0 s⟩
  · exact fun s => ⟨_,pin204_1 s⟩
  · exact fun s => ⟨_,pin204_2 s⟩
  · exact fun s => ⟨_,pin204_3 s⟩
  · exact fun s => ⟨_,pin204_4 s⟩
  · exact fun s => ⟨_,pin204_5 s⟩
  · exact fun s => ⟨_,pin204_6 s⟩
  · exact fun s => ⟨_,pin204_7 s⟩

theorem pass125_2 (q : Key) (hq : q ∈ block125_2) : Pass q := by
  simp only [block125_2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact split204

#check pin200_0
#check pin200_1
#check pin200_2
#check pin200_3
#check pin200_4
#check pin200_5
#check pin200_6
#check pin200_7
#check split200
#check pass125_0
#check pin201_0
#check pin201_1
#check pin201_2
#check pin201_3
#check pin201_4
#check pin201_5
#check pin201_6
#check pin201_7
#check split201
#check roots202
#check roots203
#check pass125_1
#check pin204_0
#check pin204_1
#check pin204_2
#check pin204_3
#check pin204_4
#check pin204_5
#check pin204_6
#check pin204_7
#check split204
#check pass125_2
#print axioms pin200_0
#print axioms pin200_1
#print axioms pin200_2
#print axioms pin200_3
#print axioms pin200_4
#print axioms pin200_5
#print axioms pin200_6
#print axioms pin200_7
#print axioms split200
#print axioms pass125_0
#print axioms pin201_0
#print axioms pin201_1
#print axioms pin201_2
#print axioms pin201_3
#print axioms pin201_4
#print axioms pin201_5
#print axioms pin201_6
#print axioms pin201_7
#print axioms split201
#print axioms roots202
#print axioms roots203
#print axioms pass125_1
#print axioms pin204_0
#print axioms pin204_1
#print axioms pin204_2
#print axioms pin204_3
#print axioms pin204_4
#print axioms pin204_5
#print axioms pin204_6
#print axioms pin204_7
#print axioms split204
#print axioms pass125_2

end Binary73.F2E4
