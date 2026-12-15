import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin368_0 : ∀ s : Fin 7, test q368 (pinned q368 [3,2,3,2,3,2,3]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin368_1 : ∀ s : Fin 7, test q368 (pinned q368 [2,2,2,2,2,2,2]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin368_2 : ∀ s : Fin 7, test q368 (pinned q368 [3,1,2,2,3,1,2]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin368_3 : ∀ s : Fin 7, test q368 (pinned q368 [2,1,3,2,2,1,3]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin368_4 : ∀ s : Fin 7, test q368 (pinned q368 [3,2,3,1,2,1,2]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin368_5 : ∀ s : Fin 7, test q368 (pinned q368 [2,2,2,1,3,1,3]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin368_6 : ∀ s : Fin 7, test q368 (pinned q368 [3,1,2,1,2,2,3]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin368_7 : ∀ s : Fin 7, test q368 (pinned q368 [2,1,3,1,3,2,2]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split368 : Pass q368 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q368).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin368_0 s⟩
  · exact fun s => ⟨_,pin368_1 s⟩
  · exact fun s => ⟨_,pin368_2 s⟩
  · exact fun s => ⟨_,pin368_3 s⟩
  · exact fun s => ⟨_,pin368_4 s⟩
  · exact fun s => ⟨_,pin368_5 s⟩
  · exact fun s => ⟨_,pin368_6 s⟩
  · exact fun s => ⟨_,pin368_7 s⟩

theorem pass125_27 (q : Key) (hq : q ∈ block125_27) : Pass q := by
  simp only [block125_27,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact split368

theorem pin369_0 : ∀ s : Fin 7, test q369 (pinned q369 [3,1,2,1,2,2,3]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin369_1 : ∀ s : Fin 7, test q369 (pinned q369 [2,1,1,1,1,2,2]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin369_2 : ∀ s : Fin 7, test q369 (pinned q369 [3,0,1,1,2,1,2]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin369_3 : ∀ s : Fin 7, test q369 (pinned q369 [2,0,2,1,1,1,3]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin369_4 : ∀ s : Fin 7, test q369 (pinned q369 [3,1,2,0,1,1,2]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin369_5 : ∀ s : Fin 7, test q369 (pinned q369 [2,1,1,0,2,1,3]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin369_6 : ∀ s : Fin 7, test q369 (pinned q369 [3,0,1,0,1,2,3]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin369_7 : ∀ s : Fin 7, test q369 (pinned q369 [2,0,2,0,2,2,2]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split369 : Pass q369 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q369).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3] ∨ t = [3,0,1,0,1,2,3] ∨ t = [2,0,2,0,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] ∨ ns = [3,0,1,0,1,2,3] ∨ ns = [2,0,2,0,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin369_0 s⟩
  · exact fun s => ⟨_,pin369_1 s⟩
  · exact fun s => ⟨_,pin369_2 s⟩
  · exact fun s => ⟨_,pin369_3 s⟩
  · exact fun s => ⟨_,pin369_4 s⟩
  · exact fun s => ⟨_,pin369_5 s⟩
  · exact fun s => ⟨_,pin369_6 s⟩
  · exact fun s => ⟨_,pin369_7 s⟩
theorem roots370 : ∀ s : Fin 7, test q370 (boxFor q370) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots371 : ∀ s : Fin 7, test q371 (boxFor q371) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_28 (q : Key) (hq : q ∈ block125_28) : Pass q := by
  simp only [block125_28,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact split369
  · exact Or.inr (Or.inl (fun s => ⟨_,roots370 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots371 s⟩))

theorem pin372_0 : ∀ s : Fin 7, test q372 (pinned q372 [3,2,3,2,3,2,3]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin372_1 : ∀ s : Fin 7, test q372 (pinned q372 [2,2,2,2,2,2,2]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin372_2 : ∀ s : Fin 7, test q372 (pinned q372 [3,1,2,2,3,1,2]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin372_3 : ∀ s : Fin 7, test q372 (pinned q372 [2,1,3,2,2,1,3]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin372_4 : ∀ s : Fin 7, test q372 (pinned q372 [3,2,3,1,2,1,2]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin372_5 : ∀ s : Fin 7, test q372 (pinned q372 [2,2,2,1,3,1,3]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin372_6 : ∀ s : Fin 7, test q372 (pinned q372 [3,1,2,1,2,2,3]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin372_7 : ∀ s : Fin 7, test q372 (pinned q372 [2,1,3,1,3,2,2]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split372 : Pass q372 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q372).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin372_0 s⟩
  · exact fun s => ⟨_,pin372_1 s⟩
  · exact fun s => ⟨_,pin372_2 s⟩
  · exact fun s => ⟨_,pin372_3 s⟩
  · exact fun s => ⟨_,pin372_4 s⟩
  · exact fun s => ⟨_,pin372_5 s⟩
  · exact fun s => ⟨_,pin372_6 s⟩
  · exact fun s => ⟨_,pin372_7 s⟩

theorem pass125_29 (q : Key) (hq : q ∈ block125_29) : Pass q := by
  simp only [block125_29,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact split372

#check pin368_0
#check pin368_1
#check pin368_2
#check pin368_3
#check pin368_4
#check pin368_5
#check pin368_6
#check pin368_7
#check split368
#check pass125_27
#check pin369_0
#check pin369_1
#check pin369_2
#check pin369_3
#check pin369_4
#check pin369_5
#check pin369_6
#check pin369_7
#check split369
#check roots370
#check roots371
#check pass125_28
#check pin372_0
#check pin372_1
#check pin372_2
#check pin372_3
#check pin372_4
#check pin372_5
#check pin372_6
#check pin372_7
#check split372
#check pass125_29
#print axioms pin368_0
#print axioms pin368_1
#print axioms pin368_2
#print axioms pin368_3
#print axioms pin368_4
#print axioms pin368_5
#print axioms pin368_6
#print axioms pin368_7
#print axioms split368
#print axioms pass125_27
#print axioms pin369_0
#print axioms pin369_1
#print axioms pin369_2
#print axioms pin369_3
#print axioms pin369_4
#print axioms pin369_5
#print axioms pin369_6
#print axioms pin369_7
#print axioms split369
#print axioms roots370
#print axioms roots371
#print axioms pass125_28
#print axioms pin372_0
#print axioms pin372_1
#print axioms pin372_2
#print axioms pin372_3
#print axioms pin372_4
#print axioms pin372_5
#print axioms pin372_6
#print axioms pin372_7
#print axioms split372
#print axioms pass125_29

end Binary73.F2E4
