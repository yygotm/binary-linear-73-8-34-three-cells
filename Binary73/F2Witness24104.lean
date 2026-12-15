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

theorem roots700 : ∀ s : Fin 7, test q700 (boxFor q700) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots701 : ∀ s : Fin 7, test q701 (boxFor q701) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots702 : ∀ s : Fin 7, test q702 (boxFor q702) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots703 : ∀ s : Fin 7, test q703 (boxFor q703) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots704 : ∀ s : Fin 7, test q704 (boxFor q704) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots705 : ∀ s : Fin 7, test q705 (boxFor q705) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots706 : ∀ s : Fin 7, test q706 (boxFor q706) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots707 : ∀ s : Fin 7, test q707 (boxFor q707) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin708_0 : ∀ s : Fin 7, test q708 (pinned q708 [3,2,3,2,3,2,3]) s
    ((![Route.ue 15,Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin708_1 : ∀ s : Fin 7, test q708 (pinned q708 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin708_2 : ∀ s : Fin 7, test q708 (pinned q708 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin708_3 : ∀ s : Fin 7, test q708 (pinned q708 [2,1,3,2,2,1,3]) s
    ((![Route.ue 15,Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split708 : Pass q708 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q708).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin708_0 s⟩
  · exact fun s => ⟨_,pin708_1 s⟩
  · exact fun s => ⟨_,pin708_2 s⟩
  · exact fun s => ⟨_,pin708_3 s⟩
theorem pin709_0 : ∀ s : Fin 7, test q709 (pinned q709 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin709_1 : ∀ s : Fin 7, test q709 (pinned q709 [2,1,1,1,1,2,2]) s
    ((![Route.ue 15,Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin709_2 : ∀ s : Fin 7, test q709 (pinned q709 [3,0,1,1,2,1,2]) s
    ((![Route.ue 15,Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin709_3 : ∀ s : Fin 7, test q709 (pinned q709 [2,0,2,1,1,1,3]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split709 : Pass q709 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q709).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin709_0 s⟩
  · exact fun s => ⟨_,pin709_1 s⟩
  · exact fun s => ⟨_,pin709_2 s⟩
  · exact fun s => ⟨_,pin709_3 s⟩

theorem pass70 (q : Key) (hq : q ∈ block70) : Pass q := by
  simp only [block70,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots700 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots701 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots702 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots703 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots704 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots705 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots706 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots707 s⟩))
  · exact split708
  · exact split709


#check roots700
#check roots701
#check roots702
#check roots703
#check roots704
#check roots705
#check roots706
#check roots707
#check pin708_0
#check pin708_1
#check pin708_2
#check pin708_3
#check split708
#check pin709_0
#check pin709_1
#check pin709_2
#check pin709_3
#check split709
#check pass70
#print axioms roots700
#print axioms roots701
#print axioms roots702
#print axioms roots703
#print axioms roots704
#print axioms roots705
#print axioms roots706
#print axioms roots707
#print axioms pin708_0
#print axioms pin708_1
#print axioms pin708_2
#print axioms pin708_3
#print axioms split708
#print axioms pin709_0
#print axioms pin709_1
#print axioms pin709_2
#print axioms pin709_3
#print axioms split709
#print axioms pass70

end Binary73.F2E5
