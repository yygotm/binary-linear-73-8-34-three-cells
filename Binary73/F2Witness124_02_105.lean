import Binary73.F2Roots105
import Binary73.F2Keys124_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin112_0 : ∀ s : Fin 7, test q112 (pinned q112 [3,2,3,2,3,2,3]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin112_1 : ∀ s : Fin 7, test q112 (pinned q112 [2,2,2,2,2,2,2]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split112 : Pass q112 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q112).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin112_0 s⟩
  · exact fun s => ⟨_,pin112_1 s⟩
theorem pin113_0 : ∀ s : Fin 7, test q113 (pinned q113 [3,1,2,1,2,2,3]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin113_1 : ∀ s : Fin 7, test q113 (pinned q113 [2,1,1,1,1,2,2]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split113 : Pass q113 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q113).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin113_0 s⟩
  · exact fun s => ⟨_,pin113_1 s⟩
theorem pin114_0 : ∀ s : Fin 7, test q114 (pinned q114 [3,1,2,2,3,1,2]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin114_1 : ∀ s : Fin 7, test q114 (pinned q114 [2,1,1,2,2,1,1]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split114 : Pass q114 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q114).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin114_0 s⟩
  · exact fun s => ⟨_,pin114_1 s⟩
theorem pin115_0 : ∀ s : Fin 7, test q115 (pinned q115 [3,2,3,1,2,1,2]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin115_1 : ∀ s : Fin 7, test q115 (pinned q115 [2,2,2,1,1,1,1]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split115 : Pass q115 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q115).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin115_0 s⟩
  · exact fun s => ⟨_,pin115_1 s⟩
theorem roots116 : ∀ s : Fin 7, test q116 (boxFor q116) s
    ((![Route.ee 7 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ee 7 10,Route.fromE 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots117 : ∀ s : Fin 7, test q117 (boxFor q117) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass124_6 (q : Key) (hq : q ∈ block124_6) : Pass q := by
  simp only [block124_6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact split112
  · exact split113
  · exact split114
  · exact split115
  · exact Or.inr (Or.inl (fun s => ⟨_,roots116 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots117 s⟩))

theorem roots118 : ∀ s : Fin 7, test q118 (boxFor q118) s
    ((![Route.ee 7 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ee 7 10,Route.fromE 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots119 : ∀ s : Fin 7, test q119 (boxFor q119) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin120_0 : ∀ s : Fin 7, test q120 (pinned q120 [3,2,3,2,3,2,3]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin120_1 : ∀ s : Fin 7, test q120 (pinned q120 [2,2,2,2,2,2,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split120 : Pass q120 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q120).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin120_0 s⟩
  · exact fun s => ⟨_,pin120_1 s⟩
theorem pin121_0 : ∀ s : Fin 7, test q121 (pinned q121 [3,1,2,1,2,2,3]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin121_1 : ∀ s : Fin 7, test q121 (pinned q121 [2,1,1,1,1,2,2]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split121 : Pass q121 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q121).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin121_0 s⟩
  · exact fun s => ⟨_,pin121_1 s⟩
theorem pin122_0 : ∀ s : Fin 7, test q122 (pinned q122 [3,1,2,2,3,1,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin122_1 : ∀ s : Fin 7, test q122 (pinned q122 [2,1,1,2,2,1,1]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split122 : Pass q122 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q122).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin122_0 s⟩
  · exact fun s => ⟨_,pin122_1 s⟩
theorem pin123_0 : ∀ s : Fin 7, test q123 (pinned q123 [3,2,3,1,2,1,2]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin123_1 : ∀ s : Fin 7, test q123 (pinned q123 [2,2,2,1,1,1,1]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split123 : Pass q123 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q123).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin123_0 s⟩
  · exact fun s => ⟨_,pin123_1 s⟩

theorem pass124_7 (q : Key) (hq : q ∈ block124_7) : Pass q := by
  simp only [block124_7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots118 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots119 s⟩))
  · exact split120
  · exact split121
  · exact split122
  · exact split123

theorem roots124 : ∀ s : Fin 7, test q124 (boxFor q124) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots125 : ∀ s : Fin 7, test q125 (boxFor q125) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots126 : ∀ s : Fin 7, test q126 (boxFor q126) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots127 : ∀ s : Fin 7, test q127 (boxFor q127) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots128 : ∀ s : Fin 7, test q128 (boxFor q128) s
    ((![Route.ue 1 15,Route.fromE 15,Route.ue 1 15,Route.ue 1 15,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots129 : ∀ s : Fin 7, test q129 (boxFor q129) s
    ((![Route.ue 1 15,Route.fromE 15,Route.ue 1 15,Route.ue 1 15,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots130 : ∀ s : Fin 7, test q130 (boxFor q130) s
    ((![Route.ue 1 15,Route.fromE 15,Route.ue 1 15,Route.ue 1 15,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots131 : ∀ s : Fin 7, test q131 (boxFor q131) s
    ((![Route.ue 1 15,Route.fromE 15,Route.ue 1 15,Route.ue 1 15,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots132 : ∀ s : Fin 7, test q132 (boxFor q132) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots133 : ∀ s : Fin 7, test q133 (boxFor q133) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass124_8 (q : Key) (hq : q ∈ block124_8) : Pass q := by
  simp only [block124_8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots124 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots125 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots126 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots127 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots128 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots129 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots130 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots131 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots132 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots133 s⟩))

#check pin112_0
#check pin112_1
#check split112
#check pin113_0
#check pin113_1
#check split113
#check pin114_0
#check pin114_1
#check split114
#check pin115_0
#check pin115_1
#check split115
#check roots116
#check roots117
#check pass124_6
#check roots118
#check roots119
#check pin120_0
#check pin120_1
#check split120
#check pin121_0
#check pin121_1
#check split121
#check pin122_0
#check pin122_1
#check split122
#check pin123_0
#check pin123_1
#check split123
#check pass124_7
#check roots124
#check roots125
#check roots126
#check roots127
#check roots128
#check roots129
#check roots130
#check roots131
#check roots132
#check roots133
#check pass124_8
#print axioms pin112_0
#print axioms pin112_1
#print axioms split112
#print axioms pin113_0
#print axioms pin113_1
#print axioms split113
#print axioms pin114_0
#print axioms pin114_1
#print axioms split114
#print axioms pin115_0
#print axioms pin115_1
#print axioms split115
#print axioms roots116
#print axioms roots117
#print axioms pass124_6
#print axioms roots118
#print axioms roots119
#print axioms pin120_0
#print axioms pin120_1
#print axioms split120
#print axioms pin121_0
#print axioms pin121_1
#print axioms split121
#print axioms pin122_0
#print axioms pin122_1
#print axioms split122
#print axioms pin123_0
#print axioms pin123_1
#print axioms split123
#print axioms pass124_7
#print axioms roots124
#print axioms roots125
#print axioms roots126
#print axioms roots127
#print axioms roots128
#print axioms roots129
#print axioms roots130
#print axioms roots131
#print axioms roots132
#print axioms roots133
#print axioms pass124_8

end Binary73.F2E4
