import Binary73.F2Roots102

namespace Binary73.F2E3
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

theorem roots80 : ∀ s : Fin 7, test q80 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots81 : ∀ s : Fin 7, test q81 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots82 : ∀ s : Fin 7, test q82 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots83 : ∀ s : Fin 7, test q83 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots84 : ∀ s : Fin 7, test q84 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots85 : ∀ s : Fin 7, test q85 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots86 : ∀ s : Fin 7, test q86 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots87 : ∀ s : Fin 7, test q87 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass10 (q : Key) (hq : q ∈ block10) : Pass q := by
  simp only [block10,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (fun s => ⟨_,roots80 s⟩)
  · exact Or.inr (fun s => ⟨_,roots81 s⟩)
  · exact Or.inr (fun s => ⟨_,roots82 s⟩)
  · exact Or.inr (fun s => ⟨_,roots83 s⟩)
  · exact Or.inr (fun s => ⟨_,roots84 s⟩)
  · exact Or.inr (fun s => ⟨_,roots85 s⟩)
  · exact Or.inr (fun s => ⟨_,roots86 s⟩)
  · exact Or.inr (fun s => ⟨_,roots87 s⟩)

theorem roots88 : ∀ s : Fin 7, test q88 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots89 : ∀ s : Fin 7, test q89 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots90 : ∀ s : Fin 7, test q90 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots91 : ∀ s : Fin 7, test q91 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass11 (q : Key) (hq : q ∈ block11) : Pass q := by
  simp only [block11,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact Or.inr (fun s => ⟨_,roots88 s⟩)
  · exact Or.inr (fun s => ⟨_,roots89 s⟩)
  · exact Or.inr (fun s => ⟨_,roots90 s⟩)
  · exact Or.inr (fun s => ⟨_,roots91 s⟩)


#check roots80
#check roots81
#check roots82
#check roots83
#check roots84
#check roots85
#check roots86
#check roots87
#check pass10
#check roots88
#check roots89
#check roots90
#check roots91
#check pass11
#print axioms roots80
#print axioms roots81
#print axioms roots82
#print axioms roots83
#print axioms roots84
#print axioms roots85
#print axioms roots86
#print axioms roots87
#print axioms pass10
#print axioms roots88
#print axioms roots89
#print axioms roots90
#print axioms roots91
#print axioms pass11

end Binary73.F2E3
