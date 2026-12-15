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

theorem roots48 : ∀ s : Fin 7, test q48 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots49 : ∀ s : Fin 7, test q49 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots50 : ∀ s : Fin 7, test q50 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots51 : ∀ s : Fin 7, test q51 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots52 : ∀ s : Fin 7, test q52 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots53 : ∀ s : Fin 7, test q53 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots54 : ∀ s : Fin 7, test q54 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots55 : ∀ s : Fin 7, test q55 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass6 (q : Key) (hq : q ∈ block6) : Pass q := by
  simp only [block6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (fun s => ⟨_,roots48 s⟩)
  · exact Or.inr (fun s => ⟨_,roots49 s⟩)
  · exact Or.inr (fun s => ⟨_,roots50 s⟩)
  · exact Or.inr (fun s => ⟨_,roots51 s⟩)
  · exact Or.inr (fun s => ⟨_,roots52 s⟩)
  · exact Or.inr (fun s => ⟨_,roots53 s⟩)
  · exact Or.inr (fun s => ⟨_,roots54 s⟩)
  · exact Or.inr (fun s => ⟨_,roots55 s⟩)

theorem roots56 : ∀ s : Fin 7, test q56 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots57 : ∀ s : Fin 7, test q57 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots58 : ∀ s : Fin 7, test q58 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots59 : ∀ s : Fin 7, test q59 s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots60 : ∀ s : Fin 7, test q60 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots61 : ∀ s : Fin 7, test q61 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots62 : ∀ s : Fin 7, test q62 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots63 : ∀ s : Fin 7, test q63 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass7 (q : Key) (hq : q ∈ block7) : Pass q := by
  simp only [block7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (fun s => ⟨_,roots56 s⟩)
  · exact Or.inr (fun s => ⟨_,roots57 s⟩)
  · exact Or.inr (fun s => ⟨_,roots58 s⟩)
  · exact Or.inr (fun s => ⟨_,roots59 s⟩)
  · exact Or.inr (fun s => ⟨_,roots60 s⟩)
  · exact Or.inr (fun s => ⟨_,roots61 s⟩)
  · exact Or.inr (fun s => ⟨_,roots62 s⟩)
  · exact Or.inr (fun s => ⟨_,roots63 s⟩)


#check roots48
#check roots49
#check roots50
#check roots51
#check roots52
#check roots53
#check roots54
#check roots55
#check pass6
#check roots56
#check roots57
#check roots58
#check roots59
#check roots60
#check roots61
#check roots62
#check roots63
#check pass7
#print axioms roots48
#print axioms roots49
#print axioms roots50
#print axioms roots51
#print axioms roots52
#print axioms roots53
#print axioms roots54
#print axioms roots55
#print axioms pass6
#print axioms roots56
#print axioms roots57
#print axioms roots58
#print axioms roots59
#print axioms roots60
#print axioms roots61
#print axioms roots62
#print axioms roots63
#print axioms pass7

end Binary73.F2E3
