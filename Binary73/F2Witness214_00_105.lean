import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin586_0 : ∀ s : Fin 7, test q586 (pinned q586 [3,2,3,2,3,2,3]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin586_1 : ∀ s : Fin 7, test q586 (pinned q586 [2,2,2,2,2,2,2]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin586_2 : ∀ s : Fin 7, test q586 (pinned q586 [3,1,2,2,3,1,2]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin586_3 : ∀ s : Fin 7, test q586 (pinned q586 [2,1,3,2,2,1,3]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split586 : Pass q586 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q586).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin586_0 s⟩
  · exact fun s => ⟨_,pin586_1 s⟩
  · exact fun s => ⟨_,pin586_2 s⟩
  · exact fun s => ⟨_,pin586_3 s⟩
theorem pin587_0 : ∀ s : Fin 7, test q587 (pinned q587 [3,2,3,1,2,1,2]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin587_1 : ∀ s : Fin 7, test q587 (pinned q587 [2,2,2,1,1,1,1]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin587_2 : ∀ s : Fin 7, test q587 (pinned q587 [3,1,2,1,2,0,1]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin587_3 : ∀ s : Fin 7, test q587 (pinned q587 [2,1,3,1,1,0,2]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem split587 : Pass q587 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q587).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,1,2,1,2,0,1] ∨ t = [2,1,3,1,1,0,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,1,2,1,2,0,1] ∨ ns = [2,1,3,1,1,0,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin587_0 s⟩
  · exact fun s => ⟨_,pin587_1 s⟩
  · exact fun s => ⟨_,pin587_2 s⟩
  · exact fun s => ⟨_,pin587_3 s⟩

theorem pass214_0 (q : Key) (hq : q ∈ block214_0) : Pass q := by
  simp only [block214_0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split586
  · exact split587

theorem pin588_0 : ∀ s : Fin 7, test q588 (pinned q588 [3,2,3,2,3,2,3]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin588_1 : ∀ s : Fin 7, test q588 (pinned q588 [2,2,2,2,2,2,2]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin588_2 : ∀ s : Fin 7, test q588 (pinned q588 [3,1,2,1,2,2,3]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin588_3 : ∀ s : Fin 7, test q588 (pinned q588 [2,1,3,1,3,2,2]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem split588 : Pass q588 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q588).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin588_0 s⟩
  · exact fun s => ⟨_,pin588_1 s⟩
  · exact fun s => ⟨_,pin588_2 s⟩
  · exact fun s => ⟨_,pin588_3 s⟩
theorem pin589_0 : ∀ s : Fin 7, test q589 (pinned q589 [3,2,3,1,2,1,2]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin589_1 : ∀ s : Fin 7, test q589 (pinned q589 [2,2,2,1,1,1,1]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin589_2 : ∀ s : Fin 7, test q589 (pinned q589 [3,1,2,0,1,1,2]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin589_3 : ∀ s : Fin 7, test q589 (pinned q589 [2,1,3,0,2,1,1]) s
    ((![Route.ee 6 13,Route.ee 6 13,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split589 : Pass q589 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q589).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,3,0,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,3,0,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin589_0 s⟩
  · exact fun s => ⟨_,pin589_1 s⟩
  · exact fun s => ⟨_,pin589_2 s⟩
  · exact fun s => ⟨_,pin589_3 s⟩
theorem roots590 : ∀ s : Fin 7, test q590 (boxFor q590) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots591 : ∀ s : Fin 7, test q591 (boxFor q591) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_1 (q : Key) (hq : q ∈ block214_1) : Pass q := by
  simp only [block214_1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact split588
  · exact split589
  · exact Or.inr (Or.inl (fun s => ⟨_,roots590 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots591 s⟩))

theorem roots592 : ∀ s : Fin 7, test q592 (boxFor q592) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots593 : ∀ s : Fin 7, test q593 (boxFor q593) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots594 : ∀ s : Fin 7, test q594 (boxFor q594) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots595 : ∀ s : Fin 7, test q595 (boxFor q595) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots596 : ∀ s : Fin 7, test q596 (boxFor q596) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots597 : ∀ s : Fin 7, test q597 (boxFor q597) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots598 : ∀ s : Fin 7, test q598 (boxFor q598) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots599 : ∀ s : Fin 7, test q599 (boxFor q599) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots600 : ∀ s : Fin 7, test q600 (boxFor q600) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots601 : ∀ s : Fin 7, test q601 (boxFor q601) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_2 (q : Key) (hq : q ∈ block214_2) : Pass q := by
  simp only [block214_2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots592 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots593 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots594 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots595 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots596 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots597 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots598 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots599 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots600 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots601 s⟩))

#check pin586_0
#check pin586_1
#check pin586_2
#check pin586_3
#check split586
#check pin587_0
#check pin587_1
#check pin587_2
#check pin587_3
#check split587
#check pass214_0
#check pin588_0
#check pin588_1
#check pin588_2
#check pin588_3
#check split588
#check pin589_0
#check pin589_1
#check pin589_2
#check pin589_3
#check split589
#check roots590
#check roots591
#check pass214_1
#check roots592
#check roots593
#check roots594
#check roots595
#check roots596
#check roots597
#check roots598
#check roots599
#check roots600
#check roots601
#check pass214_2
#print axioms pin586_0
#print axioms pin586_1
#print axioms pin586_2
#print axioms pin586_3
#print axioms split586
#print axioms pin587_0
#print axioms pin587_1
#print axioms pin587_2
#print axioms pin587_3
#print axioms split587
#print axioms pass214_0
#print axioms pin588_0
#print axioms pin588_1
#print axioms pin588_2
#print axioms pin588_3
#print axioms split588
#print axioms pin589_0
#print axioms pin589_1
#print axioms pin589_2
#print axioms pin589_3
#print axioms split589
#print axioms roots590
#print axioms roots591
#print axioms pass214_1
#print axioms roots592
#print axioms roots593
#print axioms roots594
#print axioms roots595
#print axioms roots596
#print axioms roots597
#print axioms roots598
#print axioms roots599
#print axioms roots600
#print axioms roots601
#print axioms pass214_2

end Binary73.F2E4
