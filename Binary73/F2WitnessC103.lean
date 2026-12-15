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

theorem roots40 : ∀ s : Fin 7, test q40 (boxFor q40) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots41 : ∀ s : Fin 7, test q41 (boxFor q41) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots42 : ∀ s : Fin 7, test q42 (boxFor q42) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots43 : ∀ s : Fin 7, test q43 (boxFor q43) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots44 : ∀ s : Fin 7, test q44 (boxFor q44) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots45 : ∀ s : Fin 7, test q45 (boxFor q45) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots46 : ∀ s : Fin 7, test q46 (boxFor q46) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots47 : ∀ s : Fin 7, test q47 (boxFor q47) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots48 : ∀ s : Fin 7, test q48 (boxFor q48) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots49 : ∀ s : Fin 7, test q49 (boxFor q49) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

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

theorem roots50 : ∀ s : Fin 7, test q50 (boxFor q50) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots51 : ∀ s : Fin 7, test q51 (boxFor q51) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots52 : ∀ s : Fin 7, test q52 (boxFor q52) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots53 : ∀ s : Fin 7, test q53 (boxFor q53) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots54 : ∀ s : Fin 7, test q54 (boxFor q54) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots55 : ∀ s : Fin 7, test q55 (boxFor q55) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots56 : ∀ s : Fin 7, test q56 (boxFor q56) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots57 : ∀ s : Fin 7, test q57 (boxFor q57) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots58 : ∀ s : Fin 7, test q58 (boxFor q58) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots59 : ∀ s : Fin 7, test q59 (boxFor q59) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass5 (q : Key) (hq : q ∈ block5) : Pass q := by
  simp only [block5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots50 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots51 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots52 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots53 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots54 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots55 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots56 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots57 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots58 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots59 s⟩))

theorem roots60 : ∀ s : Fin 7, test q60 (boxFor q60) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots61 : ∀ s : Fin 7, test q61 (boxFor q61) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots62 : ∀ s : Fin 7, test q62 (boxFor q62) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots63 : ∀ s : Fin 7, test q63 (boxFor q63) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots64 : ∀ s : Fin 7, test q64 (boxFor q64) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots65 : ∀ s : Fin 7, test q65 (boxFor q65) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots66 : ∀ s : Fin 7, test q66 (boxFor q66) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots67 : ∀ s : Fin 7, test q67 (boxFor q67) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots68 : ∀ s : Fin 7, test q68 (boxFor q68) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots69 : ∀ s : Fin 7, test q69 (boxFor q69) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass6 (q : Key) (hq : q ∈ block6) : Pass q := by
  simp only [block6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots60 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots61 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots62 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots63 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots64 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots65 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots66 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots67 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots68 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots69 s⟩))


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
#check roots50
#check roots51
#check roots52
#check roots53
#check roots54
#check roots55
#check roots56
#check roots57
#check roots58
#check roots59
#check pass5
#check roots60
#check roots61
#check roots62
#check roots63
#check roots64
#check roots65
#check roots66
#check roots67
#check roots68
#check roots69
#check pass6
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
#print axioms roots50
#print axioms roots51
#print axioms roots52
#print axioms roots53
#print axioms roots54
#print axioms roots55
#print axioms roots56
#print axioms roots57
#print axioms roots58
#print axioms roots59
#print axioms pass5
#print axioms roots60
#print axioms roots61
#print axioms roots62
#print axioms roots63
#print axioms roots64
#print axioms roots65
#print axioms roots66
#print axioms roots67
#print axioms roots68
#print axioms roots69
#print axioms pass6

end Binary73.F2E6
