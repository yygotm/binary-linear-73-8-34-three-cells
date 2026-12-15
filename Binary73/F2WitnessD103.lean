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

theorem roots70 : ∀ s : Fin 7, test q70 (boxFor q70) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots71 : ∀ s : Fin 7, test q71 (boxFor q71) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots72 : ∀ s : Fin 7, test q72 (boxFor q72) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots73 : ∀ s : Fin 7, test q73 (boxFor q73) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots74 : ∀ s : Fin 7, test q74 (boxFor q74) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots75 : ∀ s : Fin 7, test q75 (boxFor q75) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots76 : ∀ s : Fin 7, test q76 (boxFor q76) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots77 : ∀ s : Fin 7, test q77 (boxFor q77) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots78 : ∀ s : Fin 7, test q78 (boxFor q78) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots79 : ∀ s : Fin 7, test q79 (boxFor q79) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass7 (q : Key) (hq : q ∈ block7) : Pass q := by
  simp only [block7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots70 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots71 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots72 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots73 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots74 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots75 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots76 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots77 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots78 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots79 s⟩))

theorem roots80 : ∀ s : Fin 7, test q80 (boxFor q80) s
    ((![Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots81 : ∀ s : Fin 7, test q81 (boxFor q81) s
    ((![Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty82 : boxFor q82 4 = [] := by decide +kernel
theorem empty83 : boxFor q83 4 = [] := by decide +kernel
theorem roots84 : ∀ s : Fin 7, test q84 (boxFor q84) s
    ((![Route.fromE 12,Route.fromE 12,Route.fromE 12,Route.fromE 12,Route.fromE 12,Route.fromE 12,Route.fromE 12] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots85 : ∀ s : Fin 7, test q85 (boxFor q85) s
    ((![Route.fromE 12,Route.fromE 12,Route.fromE 12,Route.fromE 12,Route.fromE 12,Route.fromE 12,Route.fromE 12] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty86 : boxFor q86 4 = [] := by decide +kernel
theorem empty87 : boxFor q87 4 = [] := by decide +kernel
theorem roots88 : ∀ s : Fin 7, test q88 (boxFor q88) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots89 : ∀ s : Fin 7, test q89 (boxFor q89) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass8 (q : Key) (hq : q ∈ block8) : Pass q := by
  simp only [block8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots80 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots81 s⟩))
  · exact Or.inl empty82
  · exact Or.inl empty83
  · exact Or.inr (Or.inl (fun s => ⟨_,roots84 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots85 s⟩))
  · exact Or.inl empty86
  · exact Or.inl empty87
  · exact Or.inr (Or.inl (fun s => ⟨_,roots88 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots89 s⟩))

theorem roots90 : ∀ s : Fin 7, test q90 (boxFor q90) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots91 : ∀ s : Fin 7, test q91 (boxFor q91) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots92 : ∀ s : Fin 7, test q92 (boxFor q92) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots93 : ∀ s : Fin 7, test q93 (boxFor q93) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots94 : ∀ s : Fin 7, test q94 (boxFor q94) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots95 : ∀ s : Fin 7, test q95 (boxFor q95) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots96 : ∀ s : Fin 7, test q96 (boxFor q96) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots97 : ∀ s : Fin 7, test q97 (boxFor q97) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots98 : ∀ s : Fin 7, test q98 (boxFor q98) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots99 : ∀ s : Fin 7, test q99 (boxFor q99) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass9 (q : Key) (hq : q ∈ block9) : Pass q := by
  simp only [block9,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots90 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots91 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots92 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots93 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots94 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots95 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots96 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots97 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots98 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots99 s⟩))


#check roots70
#check roots71
#check roots72
#check roots73
#check roots74
#check roots75
#check roots76
#check roots77
#check roots78
#check roots79
#check pass7
#check roots80
#check roots81
#check empty82
#check empty83
#check roots84
#check roots85
#check empty86
#check empty87
#check roots88
#check roots89
#check pass8
#check roots90
#check roots91
#check roots92
#check roots93
#check roots94
#check roots95
#check roots96
#check roots97
#check roots98
#check roots99
#check pass9
#print axioms roots70
#print axioms roots71
#print axioms roots72
#print axioms roots73
#print axioms roots74
#print axioms roots75
#print axioms roots76
#print axioms roots77
#print axioms roots78
#print axioms roots79
#print axioms pass7
#print axioms roots80
#print axioms roots81
#print axioms empty82
#print axioms empty83
#print axioms roots84
#print axioms roots85
#print axioms empty86
#print axioms empty87
#print axioms roots88
#print axioms roots89
#print axioms pass8
#print axioms roots90
#print axioms roots91
#print axioms roots92
#print axioms roots93
#print axioms roots94
#print axioms roots95
#print axioms roots96
#print axioms roots97
#print axioms roots98
#print axioms roots99
#print axioms pass9

end Binary73.F2E6
