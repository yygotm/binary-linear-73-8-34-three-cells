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

theorem roots16 : ∀ s : Fin 7, test q16 s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots17 : ∀ s : Fin 7, test q17 s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots18 : ∀ s : Fin 7, test q18 s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots19 : ∀ s : Fin 7, test q19 s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots20 : ∀ s : Fin 7, test q20 s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots21 : ∀ s : Fin 7, test q21 s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots22 : ∀ s : Fin 7, test q22 s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots23 : ∀ s : Fin 7, test q23 s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass2 (q : Key) (hq : q ∈ block2) : Pass q := by
  simp only [block2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (fun s => ⟨_,roots16 s⟩)
  · exact Or.inr (fun s => ⟨_,roots17 s⟩)
  · exact Or.inr (fun s => ⟨_,roots18 s⟩)
  · exact Or.inr (fun s => ⟨_,roots19 s⟩)
  · exact Or.inr (fun s => ⟨_,roots20 s⟩)
  · exact Or.inr (fun s => ⟨_,roots21 s⟩)
  · exact Or.inr (fun s => ⟨_,roots22 s⟩)
  · exact Or.inr (fun s => ⟨_,roots23 s⟩)

theorem roots24 : ∀ s : Fin 7, test q24 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots25 : ∀ s : Fin 7, test q25 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots26 : ∀ s : Fin 7, test q26 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots27 : ∀ s : Fin 7, test q27 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots28 : ∀ s : Fin 7, test q28 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots29 : ∀ s : Fin 7, test q29 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots30 : ∀ s : Fin 7, test q30 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots31 : ∀ s : Fin 7, test q31 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass3 (q : Key) (hq : q ∈ block3) : Pass q := by
  simp only [block3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (fun s => ⟨_,roots24 s⟩)
  · exact Or.inr (fun s => ⟨_,roots25 s⟩)
  · exact Or.inr (fun s => ⟨_,roots26 s⟩)
  · exact Or.inr (fun s => ⟨_,roots27 s⟩)
  · exact Or.inr (fun s => ⟨_,roots28 s⟩)
  · exact Or.inr (fun s => ⟨_,roots29 s⟩)
  · exact Or.inr (fun s => ⟨_,roots30 s⟩)
  · exact Or.inr (fun s => ⟨_,roots31 s⟩)


#check roots16
#check roots17
#check roots18
#check roots19
#check roots20
#check roots21
#check roots22
#check roots23
#check pass2
#check roots24
#check roots25
#check roots26
#check roots27
#check roots28
#check roots29
#check roots30
#check roots31
#check pass3
#print axioms roots16
#print axioms roots17
#print axioms roots18
#print axioms roots19
#print axioms roots20
#print axioms roots21
#print axioms roots22
#print axioms roots23
#print axioms pass2
#print axioms roots24
#print axioms roots25
#print axioms roots26
#print axioms roots27
#print axioms roots28
#print axioms roots29
#print axioms roots30
#print axioms roots31
#print axioms pass3

end Binary73.F2E3
