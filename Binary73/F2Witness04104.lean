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

theorem roots110 : ∀ s : Fin 7, test q110 (boxFor q110) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots111 : ∀ s : Fin 7, test q111 (boxFor q111) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots112 : ∀ s : Fin 7, test q112 (boxFor q112) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots113 : ∀ s : Fin 7, test q113 (boxFor q113) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots114 : ∀ s : Fin 7, test q114 (boxFor q114) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots115 : ∀ s : Fin 7, test q115 (boxFor q115) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots116 : ∀ s : Fin 7, test q116 (boxFor q116) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots117 : ∀ s : Fin 7, test q117 (boxFor q117) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots118 : ∀ s : Fin 7, test q118 (boxFor q118) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots119 : ∀ s : Fin 7, test q119 (boxFor q119) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass11 (q : Key) (hq : q ∈ block11) : Pass q := by
  simp only [block11,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots110 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots111 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots112 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots113 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots114 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots115 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots116 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots117 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots118 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots119 s⟩))

theorem roots120 : ∀ s : Fin 7, test q120 (boxFor q120) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots121 : ∀ s : Fin 7, test q121 (boxFor q121) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots122 : ∀ s : Fin 7, test q122 (boxFor q122) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots123 : ∀ s : Fin 7, test q123 (boxFor q123) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots124 : ∀ s : Fin 7, test q124 (boxFor q124) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots125 : ∀ s : Fin 7, test q125 (boxFor q125) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots126 : ∀ s : Fin 7, test q126 (boxFor q126) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots127 : ∀ s : Fin 7, test q127 (boxFor q127) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty128 : boxFor q128 4 = [] := by decide +kernel
theorem empty129 : boxFor q129 4 = [] := by decide +kernel

theorem pass12 (q : Key) (hq : q ∈ block12) : Pass q := by
  simp only [block12,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots120 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots121 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots122 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots123 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots124 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots125 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots126 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots127 s⟩))
  · exact Or.inl empty128
  · exact Or.inl empty129

theorem empty130 : boxFor q130 4 = [] := by decide +kernel
theorem empty131 : boxFor q131 4 = [] := by decide +kernel
theorem roots132 : ∀ s : Fin 7, test q132 (boxFor q132) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots133 : ∀ s : Fin 7, test q133 (boxFor q133) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots134 : ∀ s : Fin 7, test q134 (boxFor q134) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots135 : ∀ s : Fin 7, test q135 (boxFor q135) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots136 : ∀ s : Fin 7, test q136 (boxFor q136) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots137 : ∀ s : Fin 7, test q137 (boxFor q137) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots138 : ∀ s : Fin 7, test q138 (boxFor q138) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots139 : ∀ s : Fin 7, test q139 (boxFor q139) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass13 (q : Key) (hq : q ∈ block13) : Pass q := by
  simp only [block13,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty130
  · exact Or.inl empty131
  · exact Or.inr (Or.inl (fun s => ⟨_,roots132 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots133 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots134 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots135 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots136 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots137 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots138 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots139 s⟩))


#check roots110
#check roots111
#check roots112
#check roots113
#check roots114
#check roots115
#check roots116
#check roots117
#check roots118
#check roots119
#check pass11
#check roots120
#check roots121
#check roots122
#check roots123
#check roots124
#check roots125
#check roots126
#check roots127
#check empty128
#check empty129
#check pass12
#check empty130
#check empty131
#check roots132
#check roots133
#check roots134
#check roots135
#check roots136
#check roots137
#check roots138
#check roots139
#check pass13
#print axioms roots110
#print axioms roots111
#print axioms roots112
#print axioms roots113
#print axioms roots114
#print axioms roots115
#print axioms roots116
#print axioms roots117
#print axioms roots118
#print axioms roots119
#print axioms pass11
#print axioms roots120
#print axioms roots121
#print axioms roots122
#print axioms roots123
#print axioms roots124
#print axioms roots125
#print axioms roots126
#print axioms roots127
#print axioms empty128
#print axioms empty129
#print axioms pass12
#print axioms empty130
#print axioms empty131
#print axioms roots132
#print axioms roots133
#print axioms roots134
#print axioms roots135
#print axioms roots136
#print axioms roots137
#print axioms roots138
#print axioms roots139
#print axioms pass13

end Binary73.F2E5
