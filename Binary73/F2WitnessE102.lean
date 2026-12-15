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

theorem roots64 : ∀ s : Fin 7, test q64 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots65 : ∀ s : Fin 7, test q65 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots66 : ∀ s : Fin 7, test q66 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots67 : ∀ s : Fin 7, test q67 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots68 : ∀ s : Fin 7, test q68 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots69 : ∀ s : Fin 7, test q69 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots70 : ∀ s : Fin 7, test q70 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots71 : ∀ s : Fin 7, test q71 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass8 (q : Key) (hq : q ∈ block8) : Pass q := by
  simp only [block8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (fun s => ⟨_,roots64 s⟩)
  · exact Or.inr (fun s => ⟨_,roots65 s⟩)
  · exact Or.inr (fun s => ⟨_,roots66 s⟩)
  · exact Or.inr (fun s => ⟨_,roots67 s⟩)
  · exact Or.inr (fun s => ⟨_,roots68 s⟩)
  · exact Or.inr (fun s => ⟨_,roots69 s⟩)
  · exact Or.inr (fun s => ⟨_,roots70 s⟩)
  · exact Or.inr (fun s => ⟨_,roots71 s⟩)

theorem empty72 : boxFor q72 4 = [] := by decide +kernel
theorem empty73 : boxFor q73 4 = [] := by decide +kernel
theorem empty74 : boxFor q74 4 = [] := by decide +kernel
theorem empty75 : boxFor q75 4 = [] := by decide +kernel
theorem roots76 : ∀ s : Fin 7, test q76 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots77 : ∀ s : Fin 7, test q77 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots78 : ∀ s : Fin 7, test q78 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots79 : ∀ s : Fin 7, test q79 s
    ((![Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0,Route.fromE 0] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass9 (q : Key) (hq : q ∈ block9) : Pass q := by
  simp only [block9,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty72
  · exact Or.inl empty73
  · exact Or.inl empty74
  · exact Or.inl empty75
  · exact Or.inr (fun s => ⟨_,roots76 s⟩)
  · exact Or.inr (fun s => ⟨_,roots77 s⟩)
  · exact Or.inr (fun s => ⟨_,roots78 s⟩)
  · exact Or.inr (fun s => ⟨_,roots79 s⟩)


#check roots64
#check roots65
#check roots66
#check roots67
#check roots68
#check roots69
#check roots70
#check roots71
#check pass8
#check empty72
#check empty73
#check empty74
#check empty75
#check roots76
#check roots77
#check roots78
#check roots79
#check pass9
#print axioms roots64
#print axioms roots65
#print axioms roots66
#print axioms roots67
#print axioms roots68
#print axioms roots69
#print axioms roots70
#print axioms roots71
#print axioms pass8
#print axioms empty72
#print axioms empty73
#print axioms empty74
#print axioms empty75
#print axioms roots76
#print axioms roots77
#print axioms roots78
#print axioms roots79
#print axioms pass9

end Binary73.F2E3
