import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin214_0 : ∀ s : Fin 7, test q214 (pinned q214 [3,1,2,2,3,1,2]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin214_1 : ∀ s : Fin 7, test q214 (pinned q214 [2,1,1,2,2,1,1]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin214_2 : ∀ s : Fin 7, test q214 (pinned q214 [3,0,1,1,2,1,2]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin214_3 : ∀ s : Fin 7, test q214 (pinned q214 [2,0,2,1,3,1,1]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split214 : Pass q214 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q214).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,3,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,3,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin214_0 s⟩
  · exact fun s => ⟨_,pin214_1 s⟩
  · exact fun s => ⟨_,pin214_2 s⟩
  · exact fun s => ⟨_,pin214_3 s⟩
theorem pin215_0 : ∀ s : Fin 7, test q215 (pinned q215 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin215_1 : ∀ s : Fin 7, test q215 (pinned q215 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin215_2 : ∀ s : Fin 7, test q215 (pinned q215 [3,1,2,0,1,1,2]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin215_3 : ∀ s : Fin 7, test q215 (pinned q215 [2,1,3,0,2,1,1]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split215 : Pass q215 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q215).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,3,0,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,3,0,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin215_0 s⟩
  · exact fun s => ⟨_,pin215_1 s⟩
  · exact fun s => ⟨_,pin215_2 s⟩
  · exact fun s => ⟨_,pin215_3 s⟩

theorem pass125_7 (q : Key) (hq : q ∈ block125_7) : Pass q := by
  simp only [block125_7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split214
  · exact split215

theorem pin216_0 : ∀ s : Fin 7, test q216 (pinned q216 [3,2,3,2,3,2,3]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin216_1 : ∀ s : Fin 7, test q216 (pinned q216 [2,2,2,2,2,2,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin216_2 : ∀ s : Fin 7, test q216 (pinned q216 [3,1,2,2,3,1,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin216_3 : ∀ s : Fin 7, test q216 (pinned q216 [2,1,3,2,2,1,3]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin216_4 : ∀ s : Fin 7, test q216 (pinned q216 [3,2,3,1,2,1,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin216_5 : ∀ s : Fin 7, test q216 (pinned q216 [2,2,2,1,3,1,3]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin216_6 : ∀ s : Fin 7, test q216 (pinned q216 [3,1,2,1,2,2,3]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin216_7 : ∀ s : Fin 7, test q216 (pinned q216 [2,1,3,1,3,2,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split216 : Pass q216 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q216).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin216_0 s⟩
  · exact fun s => ⟨_,pin216_1 s⟩
  · exact fun s => ⟨_,pin216_2 s⟩
  · exact fun s => ⟨_,pin216_3 s⟩
  · exact fun s => ⟨_,pin216_4 s⟩
  · exact fun s => ⟨_,pin216_5 s⟩
  · exact fun s => ⟨_,pin216_6 s⟩
  · exact fun s => ⟨_,pin216_7 s⟩
theorem roots217 : ∀ s : Fin 7, test q217 (boxFor q217) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_8 (q : Key) (hq : q ∈ block125_8) : Pass q := by
  simp only [block125_8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split216
  · exact Or.inr (Or.inl (fun s => ⟨_,roots217 s⟩))

theorem pin218_0 : ∀ s : Fin 7, test q218 (pinned q218 [3,1,2,2,3,1,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin218_1 : ∀ s : Fin 7, test q218 (pinned q218 [2,1,1,2,2,1,1]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split218 : Pass q218 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q218).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin218_0 s⟩
  · exact fun s => ⟨_,pin218_1 s⟩
theorem pin219_0 : ∀ s : Fin 7, test q219 (pinned q219 [3,2,3,1,2,1,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin219_1 : ∀ s : Fin 7, test q219 (pinned q219 [2,2,2,1,1,1,1]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split219 : Pass q219 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q219).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin219_0 s⟩
  · exact fun s => ⟨_,pin219_1 s⟩

theorem pass125_9 (q : Key) (hq : q ∈ block125_9) : Pass q := by
  simp only [block125_9,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split218
  · exact split219

theorem pin220_0 : ∀ s : Fin 7, test q220 (pinned q220 [3,2,3,2,3,2,3]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin220_1 : ∀ s : Fin 7, test q220 (pinned q220 [2,2,2,2,2,2,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin220_2 : ∀ s : Fin 7, test q220 (pinned q220 [3,1,2,2,3,1,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin220_3 : ∀ s : Fin 7, test q220 (pinned q220 [2,1,3,2,2,1,3]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin220_4 : ∀ s : Fin 7, test q220 (pinned q220 [3,2,3,1,2,1,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin220_5 : ∀ s : Fin 7, test q220 (pinned q220 [2,2,2,1,3,1,3]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin220_6 : ∀ s : Fin 7, test q220 (pinned q220 [3,1,2,1,2,2,3]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin220_7 : ∀ s : Fin 7, test q220 (pinned q220 [2,1,3,1,3,2,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split220 : Pass q220 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q220).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin220_0 s⟩
  · exact fun s => ⟨_,pin220_1 s⟩
  · exact fun s => ⟨_,pin220_2 s⟩
  · exact fun s => ⟨_,pin220_3 s⟩
  · exact fun s => ⟨_,pin220_4 s⟩
  · exact fun s => ⟨_,pin220_5 s⟩
  · exact fun s => ⟨_,pin220_6 s⟩
  · exact fun s => ⟨_,pin220_7 s⟩
theorem roots221 : ∀ s : Fin 7, test q221 (boxFor q221) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots222 : ∀ s : Fin 7, test q222 (boxFor q222) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_10 (q : Key) (hq : q ∈ block125_10) : Pass q := by
  simp only [block125_10,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact split220
  · exact Or.inr (Or.inl (fun s => ⟨_,roots221 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots222 s⟩))

#check pin214_0
#check pin214_1
#check pin214_2
#check pin214_3
#check split214
#check pin215_0
#check pin215_1
#check pin215_2
#check pin215_3
#check split215
#check pass125_7
#check pin216_0
#check pin216_1
#check pin216_2
#check pin216_3
#check pin216_4
#check pin216_5
#check pin216_6
#check pin216_7
#check split216
#check roots217
#check pass125_8
#check pin218_0
#check pin218_1
#check split218
#check pin219_0
#check pin219_1
#check split219
#check pass125_9
#check pin220_0
#check pin220_1
#check pin220_2
#check pin220_3
#check pin220_4
#check pin220_5
#check pin220_6
#check pin220_7
#check split220
#check roots221
#check roots222
#check pass125_10
#print axioms pin214_0
#print axioms pin214_1
#print axioms pin214_2
#print axioms pin214_3
#print axioms split214
#print axioms pin215_0
#print axioms pin215_1
#print axioms pin215_2
#print axioms pin215_3
#print axioms split215
#print axioms pass125_7
#print axioms pin216_0
#print axioms pin216_1
#print axioms pin216_2
#print axioms pin216_3
#print axioms pin216_4
#print axioms pin216_5
#print axioms pin216_6
#print axioms pin216_7
#print axioms split216
#print axioms roots217
#print axioms pass125_8
#print axioms pin218_0
#print axioms pin218_1
#print axioms split218
#print axioms pin219_0
#print axioms pin219_1
#print axioms split219
#print axioms pass125_9
#print axioms pin220_0
#print axioms pin220_1
#print axioms pin220_2
#print axioms pin220_3
#print axioms pin220_4
#print axioms pin220_5
#print axioms pin220_6
#print axioms pin220_7
#print axioms split220
#print axioms roots221
#print axioms roots222
#print axioms pass125_10

end Binary73.F2E4
