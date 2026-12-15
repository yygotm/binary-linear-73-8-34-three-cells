import Binary73.F2Roots105
import Binary73.F2Keys123_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots0 : ∀ s : Fin 7, test q0 (boxFor q0) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots1 : ∀ s : Fin 7, test q1 (boxFor q1) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots2 : ∀ s : Fin 7, test q2 (boxFor q2) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots3 : ∀ s : Fin 7, test q3 (boxFor q3) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots4 : ∀ s : Fin 7, test q4 (boxFor q4) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty5 : boxFor q5 4 = [] := by decide +kernel
theorem roots6 : ∀ s : Fin 7, test q6 (boxFor q6) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots7 : ∀ s : Fin 7, test q7 (boxFor q7) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots8 : ∀ s : Fin 7, test q8 (boxFor q8) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots9 : ∀ s : Fin 7, test q9 (boxFor q9) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass123_0 (q : Key) (hq : q ∈ block123_0) : Pass q := by
  simp only [block123_0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots0 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots1 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots2 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots3 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots4 s⟩))
  · exact Or.inl empty5
  · exact Or.inr (Or.inl (fun s => ⟨_,roots6 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots7 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots8 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots9 s⟩))

theorem roots10 : ∀ s : Fin 7, test q10 (boxFor q10) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots11 : ∀ s : Fin 7, test q11 (boxFor q11) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots12 : ∀ s : Fin 7, test q12 (boxFor q12) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots13 : ∀ s : Fin 7, test q13 (boxFor q13) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty14 : boxFor q14 4 = [] := by decide +kernel
theorem roots15 : ∀ s : Fin 7, test q15 (boxFor q15) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots16 : ∀ s : Fin 7, test q16 (boxFor q16) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots17 : ∀ s : Fin 7, test q17 (boxFor q17) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty18 : boxFor q18 4 = [] := by decide +kernel
theorem roots19 : ∀ s : Fin 7, test q19 (boxFor q19) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass123_1 (q : Key) (hq : q ∈ block123_1) : Pass q := by
  simp only [block123_1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots10 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots11 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots12 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots13 s⟩))
  · exact Or.inl empty14
  · exact Or.inr (Or.inl (fun s => ⟨_,roots15 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots16 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots17 s⟩))
  · exact Or.inl empty18
  · exact Or.inr (Or.inl (fun s => ⟨_,roots19 s⟩))

theorem roots20 : ∀ s : Fin 7, test q20 (boxFor q20) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots21 : ∀ s : Fin 7, test q21 (boxFor q21) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots22 : ∀ s : Fin 7, test q22 (boxFor q22) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty23 : boxFor q23 4 = [] := by decide +kernel
theorem roots24 : ∀ s : Fin 7, test q24 (boxFor q24) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots25 : ∀ s : Fin 7, test q25 (boxFor q25) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots26 : ∀ s : Fin 7, test q26 (boxFor q26) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots27 : ∀ s : Fin 7, test q27 (boxFor q27) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty28 : boxFor q28 4 = [] := by decide +kernel
theorem roots29 : ∀ s : Fin 7, test q29 (boxFor q29) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass123_2 (q : Key) (hq : q ∈ block123_2) : Pass q := by
  simp only [block123_2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots20 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots21 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots22 s⟩))
  · exact Or.inl empty23
  · exact Or.inr (Or.inl (fun s => ⟨_,roots24 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots25 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots26 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots27 s⟩))
  · exact Or.inl empty28
  · exact Or.inr (Or.inl (fun s => ⟨_,roots29 s⟩))

#check roots0
#check roots1
#check roots2
#check roots3
#check roots4
#check empty5
#check roots6
#check roots7
#check roots8
#check roots9
#check pass123_0
#check roots10
#check roots11
#check roots12
#check roots13
#check empty14
#check roots15
#check roots16
#check roots17
#check empty18
#check roots19
#check pass123_1
#check roots20
#check roots21
#check roots22
#check empty23
#check roots24
#check roots25
#check roots26
#check roots27
#check empty28
#check roots29
#check pass123_2
#print axioms roots0
#print axioms roots1
#print axioms roots2
#print axioms roots3
#print axioms roots4
#print axioms empty5
#print axioms roots6
#print axioms roots7
#print axioms roots8
#print axioms roots9
#print axioms pass123_0
#print axioms roots10
#print axioms roots11
#print axioms roots12
#print axioms roots13
#print axioms empty14
#print axioms roots15
#print axioms roots16
#print axioms roots17
#print axioms empty18
#print axioms roots19
#print axioms pass123_1
#print axioms roots20
#print axioms roots21
#print axioms roots22
#print axioms empty23
#print axioms roots24
#print axioms roots25
#print axioms roots26
#print axioms roots27
#print axioms empty28
#print axioms roots29
#print axioms pass123_2

end Binary73.F2E4
