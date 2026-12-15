import Binary73.F2Roots104

namespace Binary73.F2E5
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open F2E2 (Key boxFor)
open F2E6 (pinned choices)

theorem roots0 : ∀ s : Fin 7, test q0 (boxFor q0) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots1 : ∀ s : Fin 7, test q1 (boxFor q1) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots2 : ∀ s : Fin 7, test q2 (boxFor q2) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots3 : ∀ s : Fin 7, test q3 (boxFor q3) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin4_0 : ∀ s : Fin 7, test q4 (pinned q4 [3,1,2,1,2,2,3]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.ue 1,Route.ue 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin4_1 : ∀ s : Fin 7, test q4 (pinned q4 [2,1,3,1,3,2,2]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.ue 1,Route.ue 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split4 : Pass q4 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q4).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin4_0 s⟩
  · exact fun s => ⟨_,pin4_1 s⟩
theorem pin5_0 : ∀ s : Fin 7, test q5 (pinned q5 [3,2,3,1,2,1,2]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.ue 1,Route.ue 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin5_1 : ∀ s : Fin 7, test q5 (pinned q5 [2,2,2,1,1,1,1]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.ue 1,Route.ue 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split5 : Pass q5 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q5).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin5_0 s⟩
  · exact fun s => ⟨_,pin5_1 s⟩
theorem pin6_0 : ∀ s : Fin 7, test q6 (pinned q6 [3,1,2,2,3,1,2]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.ue 1,Route.ue 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin6_1 : ∀ s : Fin 7, test q6 (pinned q6 [2,1,3,2,2,1,3]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.ue 1,Route.ue 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split6 : Pass q6 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q6).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin6_0 s⟩
  · exact fun s => ⟨_,pin6_1 s⟩
theorem pin7_0 : ∀ s : Fin 7, test q7 (pinned q7 [3,2,3,1,2,1,2]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.ue 1,Route.ue 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin7_1 : ∀ s : Fin 7, test q7 (pinned q7 [2,2,2,1,1,1,1]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.ue 1,Route.ue 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split7 : Pass q7 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q7).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin7_0 s⟩
  · exact fun s => ⟨_,pin7_1 s⟩
theorem pin8_0 : ∀ s : Fin 7, test q8 (pinned q8 [3,1,2,1,2,2,3]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.fe 8 1,Route.fe 8 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin8_1 : ∀ s : Fin 7, test q8 (pinned q8 [2,1,3,1,3,2,2]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.fe 8 1,Route.fe 8 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split8 : Pass q8 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q8).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin8_0 s⟩
  · exact fun s => ⟨_,pin8_1 s⟩
theorem pin9_0 : ∀ s : Fin 7, test q9 (pinned q9 [3,2,3,1,2,1,2]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.fe 8 1,Route.fe 8 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin9_1 : ∀ s : Fin 7, test q9 (pinned q9 [2,2,2,1,1,1,1]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.fe 8 1,Route.fe 8 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split9 : Pass q9 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q9).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin9_0 s⟩
  · exact fun s => ⟨_,pin9_1 s⟩

theorem pass0 (q : Key) (hq : q ∈ block0) : Pass q := by
  simp only [block0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots0 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots1 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots2 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots3 s⟩))
  · exact split4
  · exact split5
  · exact split6
  · exact split7
  · exact split8
  · exact split9

theorem pin10_0 : ∀ s : Fin 7, test q10 (pinned q10 [3,1,2,2,3,1,2]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.fe 8 1,Route.fe 8 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin10_1 : ∀ s : Fin 7, test q10 (pinned q10 [2,1,3,2,2,1,3]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.fe 8 1,Route.fe 8 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split10 : Pass q10 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q10).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin10_0 s⟩
  · exact fun s => ⟨_,pin10_1 s⟩
theorem pin11_0 : ∀ s : Fin 7, test q11 (pinned q11 [3,2,3,1,2,1,2]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.fe 8 1,Route.fe 8 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin11_1 : ∀ s : Fin 7, test q11 (pinned q11 [2,2,2,1,1,1,1]) s
    ((![Route.ue 1,Route.fe 8 1,Route.fromE 1,Route.fe 8 1,Route.fe 8 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split11 : Pass q11 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q11).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin11_0 s⟩
  · exact fun s => ⟨_,pin11_1 s⟩
theorem roots12 : ∀ s : Fin 7, test q12 (boxFor q12) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots13 : ∀ s : Fin 7, test q13 (boxFor q13) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots14 : ∀ s : Fin 7, test q14 (boxFor q14) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots15 : ∀ s : Fin 7, test q15 (boxFor q15) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots16 : ∀ s : Fin 7, test q16 (boxFor q16) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots17 : ∀ s : Fin 7, test q17 (boxFor q17) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots18 : ∀ s : Fin 7, test q18 (boxFor q18) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots19 : ∀ s : Fin 7, test q19 (boxFor q19) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass1 (q : Key) (hq : q ∈ block1) : Pass q := by
  simp only [block1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split10
  · exact split11
  · exact Or.inr (Or.inl (fun s => ⟨_,roots12 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots13 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots14 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots15 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots16 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots17 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots18 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots19 s⟩))


#check roots0
#check roots1
#check roots2
#check roots3
#check pin4_0
#check pin4_1
#check split4
#check pin5_0
#check pin5_1
#check split5
#check pin6_0
#check pin6_1
#check split6
#check pin7_0
#check pin7_1
#check split7
#check pin8_0
#check pin8_1
#check split8
#check pin9_0
#check pin9_1
#check split9
#check pass0
#check pin10_0
#check pin10_1
#check split10
#check pin11_0
#check pin11_1
#check split11
#check roots12
#check roots13
#check roots14
#check roots15
#check roots16
#check roots17
#check roots18
#check roots19
#check pass1
#print axioms roots0
#print axioms roots1
#print axioms roots2
#print axioms roots3
#print axioms pin4_0
#print axioms pin4_1
#print axioms split4
#print axioms pin5_0
#print axioms pin5_1
#print axioms split5
#print axioms pin6_0
#print axioms pin6_1
#print axioms split6
#print axioms pin7_0
#print axioms pin7_1
#print axioms split7
#print axioms pin8_0
#print axioms pin8_1
#print axioms split8
#print axioms pin9_0
#print axioms pin9_1
#print axioms split9
#print axioms pass0
#print axioms pin10_0
#print axioms pin10_1
#print axioms split10
#print axioms pin11_0
#print axioms pin11_1
#print axioms split11
#print axioms roots12
#print axioms roots13
#print axioms roots14
#print axioms roots15
#print axioms roots16
#print axioms roots17
#print axioms roots18
#print axioms roots19
#print axioms pass1

end Binary73.F2E5
