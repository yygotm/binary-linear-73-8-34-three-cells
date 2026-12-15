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

theorem roots750 : ∀ s : Fin 7, test q750 (boxFor q750) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots751 : ∀ s : Fin 7, test q751 (boxFor q751) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots752 : ∀ s : Fin 7, test q752 (boxFor q752) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots753 : ∀ s : Fin 7, test q753 (boxFor q753) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots754 : ∀ s : Fin 7, test q754 (boxFor q754) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots755 : ∀ s : Fin 7, test q755 (boxFor q755) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots756 : ∀ s : Fin 7, test q756 (boxFor q756) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots757 : ∀ s : Fin 7, test q757 (boxFor q757) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots758 : ∀ s : Fin 7, test q758 (boxFor q758) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots759 : ∀ s : Fin 7, test q759 (boxFor q759) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass75 (q : Key) (hq : q ∈ block75) : Pass q := by
  simp only [block75,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots750 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots751 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots752 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots753 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots754 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots755 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots756 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots757 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots758 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots759 s⟩))


#check roots750
#check roots751
#check roots752
#check roots753
#check roots754
#check roots755
#check roots756
#check roots757
#check roots758
#check roots759
#check pass75
#print axioms roots750
#print axioms roots751
#print axioms roots752
#print axioms roots753
#print axioms roots754
#print axioms roots755
#print axioms roots756
#print axioms roots757
#print axioms roots758
#print axioms roots759
#print axioms pass75

end Binary73.F2E5
