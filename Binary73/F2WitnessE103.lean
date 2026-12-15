import Binary73.F2Roots103

namespace Binary73.F2E6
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

theorem roots100 : ∀ s : Fin 7, test q100 (boxFor q100) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots101 : ∀ s : Fin 7, test q101 (boxFor q101) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots102 : ∀ s : Fin 7, test q102 (boxFor q102) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots103 : ∀ s : Fin 7, test q103 (boxFor q103) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots104 : ∀ s : Fin 7, test q104 (boxFor q104) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots105 : ∀ s : Fin 7, test q105 (boxFor q105) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots106 : ∀ s : Fin 7, test q106 (boxFor q106) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots107 : ∀ s : Fin 7, test q107 (boxFor q107) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots108 : ∀ s : Fin 7, test q108 (boxFor q108) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots109 : ∀ s : Fin 7, test q109 (boxFor q109) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass10 (q : Key) (hq : q ∈ block10) : Pass q := by
  simp only [block10,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots100 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots101 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots102 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots103 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots104 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots105 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots106 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots107 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots108 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots109 s⟩))

theorem roots110 : ∀ s : Fin 7, test q110 (boxFor q110) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots111 : ∀ s : Fin 7, test q111 (boxFor q111) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots112 : ∀ s : Fin 7, test q112 (boxFor q112) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots113 : ∀ s : Fin 7, test q113 (boxFor q113) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots114 : ∀ s : Fin 7, test q114 (boxFor q114) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots115 : ∀ s : Fin 7, test q115 (boxFor q115) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots116 : ∀ s : Fin 7, test q116 (boxFor q116) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots117 : ∀ s : Fin 7, test q117 (boxFor q117) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots118 : ∀ s : Fin 7, test q118 (boxFor q118) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots119 : ∀ s : Fin 7, test q119 (boxFor q119) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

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
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots121 : ∀ s : Fin 7, test q121 (boxFor q121) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots122 : ∀ s : Fin 7, test q122 (boxFor q122) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots123 : ∀ s : Fin 7, test q123 (boxFor q123) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots124 : ∀ s : Fin 7, test q124 (boxFor q124) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots125 : ∀ s : Fin 7, test q125 (boxFor q125) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots126 : ∀ s : Fin 7, test q126 (boxFor q126) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots127 : ∀ s : Fin 7, test q127 (boxFor q127) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots128 : ∀ s : Fin 7, test q128 (boxFor q128) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots129 : ∀ s : Fin 7, test q129 (boxFor q129) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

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
  · exact Or.inr (Or.inl (fun s => ⟨_,roots128 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots129 s⟩))


#check roots100
#check roots101
#check roots102
#check roots103
#check roots104
#check roots105
#check roots106
#check roots107
#check roots108
#check roots109
#check pass10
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
#check roots128
#check roots129
#check pass12
#print axioms roots100
#print axioms roots101
#print axioms roots102
#print axioms roots103
#print axioms roots104
#print axioms roots105
#print axioms roots106
#print axioms roots107
#print axioms roots108
#print axioms roots109
#print axioms pass10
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
#print axioms roots128
#print axioms roots129
#print axioms pass12

end Binary73.F2E6
