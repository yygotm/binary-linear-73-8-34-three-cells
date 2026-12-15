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

theorem pin770_0 : ∀ s : Fin 7, test q770 (pinned q770 [3,2,3,2,3,2,3]) s
    ((![Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin770_1 : ∀ s : Fin 7, test q770 (pinned q770 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin770_2 : ∀ s : Fin 7, test q770 (pinned q770 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin770_3 : ∀ s : Fin 7, test q770 (pinned q770 [2,1,3,1,3,2,2]) s
    ((![Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem split770 : Pass q770 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q770).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin770_0 s⟩
  · exact fun s => ⟨_,pin770_1 s⟩
  · exact fun s => ⟨_,pin770_2 s⟩
  · exact fun s => ⟨_,pin770_3 s⟩
theorem pin771_0 : ∀ s : Fin 7, test q771 (pinned q771 [3,1,2,2,3,1,2]) s
    ((![Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin771_1 : ∀ s : Fin 7, test q771 (pinned q771 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin771_2 : ∀ s : Fin 7, test q771 (pinned q771 [3,0,1,1,2,1,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin771_3 : ∀ s : Fin 7, test q771 (pinned q771 [2,0,2,1,3,1,1]) s
    ((![Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem split771 : Pass q771 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q771).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,3,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,3,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin771_0 s⟩
  · exact fun s => ⟨_,pin771_1 s⟩
  · exact fun s => ⟨_,pin771_2 s⟩
  · exact fun s => ⟨_,pin771_3 s⟩
theorem roots772 : ∀ s : Fin 7, test q772 (boxFor q772) s
    ((![Route.fe 10 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fe 10 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots773 : ∀ s : Fin 7, test q773 (boxFor q773) s
    ((![Route.fe 10 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fe 10 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots774 : ∀ s : Fin 7, test q774 (boxFor q774) s
    ((![Route.fe 10 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fe 10 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots775 : ∀ s : Fin 7, test q775 (boxFor q775) s
    ((![Route.fe 10 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fe 10 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots776 : ∀ s : Fin 7, test q776 (boxFor q776) s
    ((![Route.fe 10 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fe 10 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots777 : ∀ s : Fin 7, test q777 (boxFor q777) s
    ((![Route.fe 10 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fe 10 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots778 : ∀ s : Fin 7, test q778 (boxFor q778) s
    ((![Route.fe 10 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fe 10 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots779 : ∀ s : Fin 7, test q779 (boxFor q779) s
    ((![Route.fe 10 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fe 10 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass77 (q : Key) (hq : q ∈ block77) : Pass q := by
  simp only [block77,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split770
  · exact split771
  · exact Or.inr (Or.inl (fun s => ⟨_,roots772 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots773 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots774 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots775 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots776 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots777 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots778 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots779 s⟩))


#check pin770_0
#check pin770_1
#check pin770_2
#check pin770_3
#check split770
#check pin771_0
#check pin771_1
#check pin771_2
#check pin771_3
#check split771
#check roots772
#check roots773
#check roots774
#check roots775
#check roots776
#check roots777
#check roots778
#check roots779
#check pass77
#print axioms pin770_0
#print axioms pin770_1
#print axioms pin770_2
#print axioms pin770_3
#print axioms split770
#print axioms pin771_0
#print axioms pin771_1
#print axioms pin771_2
#print axioms pin771_3
#print axioms split771
#print axioms roots772
#print axioms roots773
#print axioms roots774
#print axioms roots775
#print axioms roots776
#print axioms roots777
#print axioms roots778
#print axioms roots779
#print axioms pass77

end Binary73.F2E5
