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

theorem roots20 : ∀ s : Fin 7, test q20 (boxFor q20) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots21 : ∀ s : Fin 7, test q21 (boxFor q21) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots22 : ∀ s : Fin 7, test q22 (boxFor q22) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots23 : ∀ s : Fin 7, test q23 (boxFor q23) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots24 : ∀ s : Fin 7, test q24 (boxFor q24) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots25 : ∀ s : Fin 7, test q25 (boxFor q25) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots26 : ∀ s : Fin 7, test q26 (boxFor q26) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots27 : ∀ s : Fin 7, test q27 (boxFor q27) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots28 : ∀ s : Fin 7, test q28 (boxFor q28) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots29 : ∀ s : Fin 7, test q29 (boxFor q29) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel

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
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots31 : ∀ s : Fin 7, test q31 (boxFor q31) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots32 : ∀ s : Fin 7, test q32 (boxFor q32) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots33 : ∀ s : Fin 7, test q33 (boxFor q33) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots34 : ∀ s : Fin 7, test q34 (boxFor q34) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots35 : ∀ s : Fin 7, test q35 (boxFor q35) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots36 : ∀ s : Fin 7, test q36 (boxFor q36) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots37 : ∀ s : Fin 7, test q37 (boxFor q37) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots38 : ∀ s : Fin 7, test q38 (boxFor q38) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots39 : ∀ s : Fin 7, test q39 (boxFor q39) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel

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

theorem roots40 : ∀ s : Fin 7, test q40 (boxFor q40) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots41 : ∀ s : Fin 7, test q41 (boxFor q41) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots42 : ∀ s : Fin 7, test q42 (boxFor q42) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots43 : ∀ s : Fin 7, test q43 (boxFor q43) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots44 : ∀ s : Fin 7, test q44 (boxFor q44) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots45 : ∀ s : Fin 7, test q45 (boxFor q45) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots46 : ∀ s : Fin 7, test q46 (boxFor q46) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots47 : ∀ s : Fin 7, test q47 (boxFor q47) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ue 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots48 : ∀ s : Fin 7, test q48 (boxFor q48) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots49 : ∀ s : Fin 7, test q49 (boxFor q49) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass4 (q : Key) (hq : q ∈ block4) : Pass q := by
  simp only [block4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots40 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots41 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots42 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots43 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots44 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots45 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots46 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots47 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots48 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots49 s⟩))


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
#check roots40
#check roots41
#check roots42
#check roots43
#check roots44
#check roots45
#check roots46
#check roots47
#check roots48
#check roots49
#check pass4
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
#print axioms roots40
#print axioms roots41
#print axioms roots42
#print axioms roots43
#print axioms roots44
#print axioms roots45
#print axioms roots46
#print axioms roots47
#print axioms roots48
#print axioms roots49
#print axioms pass4

end Binary73.F2E5
