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

theorem roots80 : ∀ s : Fin 7, test q80 (boxFor q80) s
    ((![Route.fromE 9,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 9,Route.fromE 6,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots81 : ∀ s : Fin 7, test q81 (boxFor q81) s
    ((![Route.fromE 9,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 9,Route.fromE 6,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots82 : ∀ s : Fin 7, test q82 (boxFor q82) s
    ((![Route.ue 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots83 : ∀ s : Fin 7, test q83 (boxFor q83) s
    ((![Route.ue 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots84 : ∀ s : Fin 7, test q84 (boxFor q84) s
    ((![Route.ue 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots85 : ∀ s : Fin 7, test q85 (boxFor q85) s
    ((![Route.ue 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots86 : ∀ s : Fin 7, test q86 (boxFor q86) s
    ((![Route.ue 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots87 : ∀ s : Fin 7, test q87 (boxFor q87) s
    ((![Route.ue 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots88 : ∀ s : Fin 7, test q88 (boxFor q88) s
    ((![Route.ue 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots89 : ∀ s : Fin 7, test q89 (boxFor q89) s
    ((![Route.ue 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass8 (q : Key) (hq : q ∈ block8) : Pass q := by
  simp only [block8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots80 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots81 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots82 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots83 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots84 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots85 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots86 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots87 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots88 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots89 s⟩))

theorem roots90 : ∀ s : Fin 7, test q90 (boxFor q90) s
    ((![Route.ue 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots91 : ∀ s : Fin 7, test q91 (boxFor q91) s
    ((![Route.ue 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots92 : ∀ s : Fin 7, test q92 (boxFor q92) s
    ((![Route.ue 1,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 1,Route.fromE 14,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots93 : ∀ s : Fin 7, test q93 (boxFor q93) s
    ((![Route.ue 1,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 1,Route.fromE 14,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots94 : ∀ s : Fin 7, test q94 (boxFor q94) s
    ((![Route.ue 1,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 1,Route.fromE 14,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots95 : ∀ s : Fin 7, test q95 (boxFor q95) s
    ((![Route.ue 1,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 1,Route.fromE 14,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots96 : ∀ s : Fin 7, test q96 (boxFor q96) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots97 : ∀ s : Fin 7, test q97 (boxFor q97) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots98 : ∀ s : Fin 7, test q98 (boxFor q98) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots99 : ∀ s : Fin 7, test q99 (boxFor q99) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel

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

theorem roots100 : ∀ s : Fin 7, test q100 (boxFor q100) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots101 : ∀ s : Fin 7, test q101 (boxFor q101) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots102 : ∀ s : Fin 7, test q102 (boxFor q102) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots103 : ∀ s : Fin 7, test q103 (boxFor q103) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots104 : ∀ s : Fin 7, test q104 (boxFor q104) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots105 : ∀ s : Fin 7, test q105 (boxFor q105) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots106 : ∀ s : Fin 7, test q106 (boxFor q106) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots107 : ∀ s : Fin 7, test q107 (boxFor q107) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots108 : ∀ s : Fin 7, test q108 (boxFor q108) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots109 : ∀ s : Fin 7, test q109 (boxFor q109) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel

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


#check roots80
#check roots81
#check roots82
#check roots83
#check roots84
#check roots85
#check roots86
#check roots87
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
#print axioms roots80
#print axioms roots81
#print axioms roots82
#print axioms roots83
#print axioms roots84
#print axioms roots85
#print axioms roots86
#print axioms roots87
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

end Binary73.F2E5
