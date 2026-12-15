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

theorem roots10 : ∀ s : Fin 7, test q10 (boxFor q10) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots11 : ∀ s : Fin 7, test q11 (boxFor q11) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots12 : ∀ s : Fin 7, test q12 (boxFor q12) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots13 : ∀ s : Fin 7, test q13 (boxFor q13) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots14 : ∀ s : Fin 7, test q14 (boxFor q14) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots15 : ∀ s : Fin 7, test q15 (boxFor q15) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots16 : ∀ s : Fin 7, test q16 (boxFor q16) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots17 : ∀ s : Fin 7, test q17 (boxFor q17) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots18 : ∀ s : Fin 7, test q18 (boxFor q18) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots19 : ∀ s : Fin 7, test q19 (boxFor q19) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass1 (q : Key) (hq : q ∈ block1) : Pass q := by
  simp only [block1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots10 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots11 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots12 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots13 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots14 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots15 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots16 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots17 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots18 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots19 s⟩))

theorem roots20 : ∀ s : Fin 7, test q20 (boxFor q20) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots21 : ∀ s : Fin 7, test q21 (boxFor q21) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots22 : ∀ s : Fin 7, test q22 (boxFor q22) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots23 : ∀ s : Fin 7, test q23 (boxFor q23) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots24 : ∀ s : Fin 7, test q24 (boxFor q24) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots25 : ∀ s : Fin 7, test q25 (boxFor q25) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots26 : ∀ s : Fin 7, test q26 (boxFor q26) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots27 : ∀ s : Fin 7, test q27 (boxFor q27) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots28 : ∀ s : Fin 7, test q28 (boxFor q28) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots29 : ∀ s : Fin 7, test q29 (boxFor q29) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass2 (q : Key) (hq : q ∈ block2) : Pass q := by
  simp only [block2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots20 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots21 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots22 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots23 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots24 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots25 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots26 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots27 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots28 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots29 s⟩))

theorem roots30 : ∀ s : Fin 7, test q30 (boxFor q30) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots31 : ∀ s : Fin 7, test q31 (boxFor q31) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots32 : ∀ s : Fin 7, test q32 (boxFor q32) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots33 : ∀ s : Fin 7, test q33 (boxFor q33) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots34 : ∀ s : Fin 7, test q34 (boxFor q34) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots35 : ∀ s : Fin 7, test q35 (boxFor q35) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots36 : ∀ s : Fin 7, test q36 (boxFor q36) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots37 : ∀ s : Fin 7, test q37 (boxFor q37) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots38 : ∀ s : Fin 7, test q38 (boxFor q38) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots39 : ∀ s : Fin 7, test q39 (boxFor q39) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass3 (q : Key) (hq : q ∈ block3) : Pass q := by
  simp only [block3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots30 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots31 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots32 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots33 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots34 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots35 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots36 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots37 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots38 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots39 s⟩))


#check roots10
#check roots11
#check roots12
#check roots13
#check roots14
#check roots15
#check roots16
#check roots17
#check roots18
#check roots19
#check pass1
#check roots20
#check roots21
#check roots22
#check roots23
#check roots24
#check roots25
#check roots26
#check roots27
#check roots28
#check roots29
#check pass2
#check roots30
#check roots31
#check roots32
#check roots33
#check roots34
#check roots35
#check roots36
#check roots37
#check roots38
#check roots39
#check pass3
#print axioms roots10
#print axioms roots11
#print axioms roots12
#print axioms roots13
#print axioms roots14
#print axioms roots15
#print axioms roots16
#print axioms roots17
#print axioms roots18
#print axioms roots19
#print axioms pass1
#print axioms roots20
#print axioms roots21
#print axioms roots22
#print axioms roots23
#print axioms roots24
#print axioms roots25
#print axioms roots26
#print axioms roots27
#print axioms roots28
#print axioms roots29
#print axioms pass2
#print axioms roots30
#print axioms roots31
#print axioms roots32
#print axioms roots33
#print axioms roots34
#print axioms roots35
#print axioms roots36
#print axioms roots37
#print axioms roots38
#print axioms roots39
#print axioms pass3

end Binary73.F2E6
