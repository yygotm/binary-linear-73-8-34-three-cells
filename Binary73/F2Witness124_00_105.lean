import Binary73.F2Roots105
import Binary73.F2Keys124_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots68 : ∀ s : Fin 7, test q68 (boxFor q68) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots69 : ∀ s : Fin 7, test q69 (boxFor q69) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots70 : ∀ s : Fin 7, test q70 (boxFor q70) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots71 : ∀ s : Fin 7, test q71 (boxFor q71) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots72 : ∀ s : Fin 7, test q72 (boxFor q72) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots73 : ∀ s : Fin 7, test q73 (boxFor q73) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots74 : ∀ s : Fin 7, test q74 (boxFor q74) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots75 : ∀ s : Fin 7, test q75 (boxFor q75) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots76 : ∀ s : Fin 7, test q76 (boxFor q76) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots77 : ∀ s : Fin 7, test q77 (boxFor q77) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass124_0 (q : Key) (hq : q ∈ block124_0) : Pass q := by
  simp only [block124_0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots68 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots69 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots70 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots71 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots72 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots73 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots74 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots75 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots76 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots77 s⟩))

theorem roots78 : ∀ s : Fin 7, test q78 (boxFor q78) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots79 : ∀ s : Fin 7, test q79 (boxFor q79) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots80 : ∀ s : Fin 7, test q80 (boxFor q80) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots81 : ∀ s : Fin 7, test q81 (boxFor q81) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots82 : ∀ s : Fin 7, test q82 (boxFor q82) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots83 : ∀ s : Fin 7, test q83 (boxFor q83) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots84 : ∀ s : Fin 7, test q84 (boxFor q84) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots85 : ∀ s : Fin 7, test q85 (boxFor q85) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots86 : ∀ s : Fin 7, test q86 (boxFor q86) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots87 : ∀ s : Fin 7, test q87 (boxFor q87) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass124_1 (q : Key) (hq : q ∈ block124_1) : Pass q := by
  simp only [block124_1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots78 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots79 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots80 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots81 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots82 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots83 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots84 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots85 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots86 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots87 s⟩))

theorem roots88 : ∀ s : Fin 7, test q88 (boxFor q88) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots89 : ∀ s : Fin 7, test q89 (boxFor q89) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots90 : ∀ s : Fin 7, test q90 (boxFor q90) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots91 : ∀ s : Fin 7, test q91 (boxFor q91) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots92 : ∀ s : Fin 7, test q92 (boxFor q92) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots93 : ∀ s : Fin 7, test q93 (boxFor q93) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots94 : ∀ s : Fin 7, test q94 (boxFor q94) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots95 : ∀ s : Fin 7, test q95 (boxFor q95) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin96_0 : ∀ s : Fin 7, test q96 (pinned q96 [3,2,3,2,3,2,3]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ue 1 14,Route.ee 3 14,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin96_1 : ∀ s : Fin 7, test q96 (pinned q96 [2,2,2,2,2,2,2]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split96 : Pass q96 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q96).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin96_0 s⟩
  · exact fun s => ⟨_,pin96_1 s⟩

theorem pass124_2 (q : Key) (hq : q ∈ block124_2) : Pass q := by
  simp only [block124_2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots88 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots89 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots90 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots91 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots92 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots93 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots94 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots95 s⟩))
  · exact split96

#check roots68
#check roots69
#check roots70
#check roots71
#check roots72
#check roots73
#check roots74
#check roots75
#check roots76
#check roots77
#check pass124_0
#check roots78
#check roots79
#check roots80
#check roots81
#check roots82
#check roots83
#check roots84
#check roots85
#check roots86
#check roots87
#check pass124_1
#check roots88
#check roots89
#check roots90
#check roots91
#check roots92
#check roots93
#check roots94
#check roots95
#check pin96_0
#check pin96_1
#check split96
#check pass124_2
#print axioms roots68
#print axioms roots69
#print axioms roots70
#print axioms roots71
#print axioms roots72
#print axioms roots73
#print axioms roots74
#print axioms roots75
#print axioms roots76
#print axioms roots77
#print axioms pass124_0
#print axioms roots78
#print axioms roots79
#print axioms roots80
#print axioms roots81
#print axioms roots82
#print axioms roots83
#print axioms roots84
#print axioms roots85
#print axioms roots86
#print axioms roots87
#print axioms pass124_1
#print axioms roots88
#print axioms roots89
#print axioms roots90
#print axioms roots91
#print axioms roots92
#print axioms roots93
#print axioms roots94
#print axioms roots95
#print axioms pin96_0
#print axioms pin96_1
#print axioms split96
#print axioms pass124_2

end Binary73.F2E4
