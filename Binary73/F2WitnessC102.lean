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

theorem roots32 : ∀ s : Fin 7, test q32 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots33 : ∀ s : Fin 7, test q33 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots34 : ∀ s : Fin 7, test q34 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots35 : ∀ s : Fin 7, test q35 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots36 : ∀ s : Fin 7, test q36 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots37 : ∀ s : Fin 7, test q37 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots38 : ∀ s : Fin 7, test q38 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots39 : ∀ s : Fin 7, test q39 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass4 (q : Key) (hq : q ∈ block4) : Pass q := by
  simp only [block4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (fun s => ⟨_,roots32 s⟩)
  · exact Or.inr (fun s => ⟨_,roots33 s⟩)
  · exact Or.inr (fun s => ⟨_,roots34 s⟩)
  · exact Or.inr (fun s => ⟨_,roots35 s⟩)
  · exact Or.inr (fun s => ⟨_,roots36 s⟩)
  · exact Or.inr (fun s => ⟨_,roots37 s⟩)
  · exact Or.inr (fun s => ⟨_,roots38 s⟩)
  · exact Or.inr (fun s => ⟨_,roots39 s⟩)

theorem roots40 : ∀ s : Fin 7, test q40 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots41 : ∀ s : Fin 7, test q41 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots42 : ∀ s : Fin 7, test q42 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots43 : ∀ s : Fin 7, test q43 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots44 : ∀ s : Fin 7, test q44 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots45 : ∀ s : Fin 7, test q45 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots46 : ∀ s : Fin 7, test q46 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots47 : ∀ s : Fin 7, test q47 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass5 (q : Key) (hq : q ∈ block5) : Pass q := by
  simp only [block5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (fun s => ⟨_,roots40 s⟩)
  · exact Or.inr (fun s => ⟨_,roots41 s⟩)
  · exact Or.inr (fun s => ⟨_,roots42 s⟩)
  · exact Or.inr (fun s => ⟨_,roots43 s⟩)
  · exact Or.inr (fun s => ⟨_,roots44 s⟩)
  · exact Or.inr (fun s => ⟨_,roots45 s⟩)
  · exact Or.inr (fun s => ⟨_,roots46 s⟩)
  · exact Or.inr (fun s => ⟨_,roots47 s⟩)


#check roots32
#check roots33
#check roots34
#check roots35
#check roots36
#check roots37
#check roots38
#check roots39
#check pass4
#check roots40
#check roots41
#check roots42
#check roots43
#check roots44
#check roots45
#check roots46
#check roots47
#check pass5
#print axioms roots32
#print axioms roots33
#print axioms roots34
#print axioms roots35
#print axioms roots36
#print axioms roots37
#print axioms roots38
#print axioms roots39
#print axioms pass4
#print axioms roots40
#print axioms roots41
#print axioms roots42
#print axioms roots43
#print axioms roots44
#print axioms roots45
#print axioms roots46
#print axioms roots47
#print axioms pass5

end Binary73.F2E3
