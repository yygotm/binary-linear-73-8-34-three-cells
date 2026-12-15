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

theorem roots0 : ∀ s : Fin 7, test q0 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots1 : ∀ s : Fin 7, test q1 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots2 : ∀ s : Fin 7, test q2 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots3 : ∀ s : Fin 7, test q3 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots4 : ∀ s : Fin 7, test q4 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots5 : ∀ s : Fin 7, test q5 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots6 : ∀ s : Fin 7, test q6 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots7 : ∀ s : Fin 7, test q7 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass0 (q : Key) (hq : q ∈ block0) : Pass q := by
  simp only [block0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (fun s => ⟨_,roots0 s⟩)
  · exact Or.inr (fun s => ⟨_,roots1 s⟩)
  · exact Or.inr (fun s => ⟨_,roots2 s⟩)
  · exact Or.inr (fun s => ⟨_,roots3 s⟩)
  · exact Or.inr (fun s => ⟨_,roots4 s⟩)
  · exact Or.inr (fun s => ⟨_,roots5 s⟩)
  · exact Or.inr (fun s => ⟨_,roots6 s⟩)
  · exact Or.inr (fun s => ⟨_,roots7 s⟩)

theorem roots8 : ∀ s : Fin 7, test q8 s
    ((![Route.fromF,Route.fromE 8,Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots9 : ∀ s : Fin 7, test q9 s
    ((![Route.fromF,Route.fromE 8,Route.fromF,Route.fromF,Route.fromF,Route.fromF,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots10 : ∀ s : Fin 7, test q10 s
    ((![Route.fromF,Route.fromE 8,Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots11 : ∀ s : Fin 7, test q11 s
    ((![Route.fromF,Route.fromE 8,Route.fromF,Route.fromF,Route.fromF,Route.fromF,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots12 : ∀ s : Fin 7, test q12 s
    ((![Route.fromF,Route.fromE 4,Route.fromF,Route.collision,Route.fromF,Route.collision,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots13 : ∀ s : Fin 7, test q13 s
    ((![Route.fromF,Route.fromE 4,Route.fromF,Route.collision,Route.fromF,Route.collision,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots14 : ∀ s : Fin 7, test q14 s
    ((![Route.fromF,Route.fromE 4,Route.fromF,Route.collision,Route.fromF,Route.collision,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots15 : ∀ s : Fin 7, test q15 s
    ((![Route.fromF,Route.fromE 4,Route.fromF,Route.collision,Route.fromF,Route.collision,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass1 (q : Key) (hq : q ∈ block1) : Pass q := by
  simp only [block1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (fun s => ⟨_,roots8 s⟩)
  · exact Or.inr (fun s => ⟨_,roots9 s⟩)
  · exact Or.inr (fun s => ⟨_,roots10 s⟩)
  · exact Or.inr (fun s => ⟨_,roots11 s⟩)
  · exact Or.inr (fun s => ⟨_,roots12 s⟩)
  · exact Or.inr (fun s => ⟨_,roots13 s⟩)
  · exact Or.inr (fun s => ⟨_,roots14 s⟩)
  · exact Or.inr (fun s => ⟨_,roots15 s⟩)


#check roots0
#check roots1
#check roots2
#check roots3
#check roots4
#check roots5
#check roots6
#check roots7
#check pass0
#check roots8
#check roots9
#check roots10
#check roots11
#check roots12
#check roots13
#check roots14
#check roots15
#check pass1
#print axioms roots0
#print axioms roots1
#print axioms roots2
#print axioms roots3
#print axioms roots4
#print axioms roots5
#print axioms roots6
#print axioms roots7
#print axioms pass0
#print axioms roots8
#print axioms roots9
#print axioms roots10
#print axioms roots11
#print axioms roots12
#print axioms roots13
#print axioms roots14
#print axioms roots15
#print axioms pass1

end Binary73.F2E3
