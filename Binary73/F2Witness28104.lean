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

theorem pin760_0 : ∀ s : Fin 7, test q760 (pinned q760 [3,2,3,2,3,2,3]) s
    ((![Route.ue 7,Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin760_1 : ∀ s : Fin 7, test q760 (pinned q760 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin760_2 : ∀ s : Fin 7, test q760 (pinned q760 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin760_3 : ∀ s : Fin 7, test q760 (pinned q760 [2,1,3,1,3,2,2]) s
    ((![Route.ue 7,Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem split760 : Pass q760 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q760).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin760_0 s⟩
  · exact fun s => ⟨_,pin760_1 s⟩
  · exact fun s => ⟨_,pin760_2 s⟩
  · exact fun s => ⟨_,pin760_3 s⟩
theorem pin761_0 : ∀ s : Fin 7, test q761 (pinned q761 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin761_1 : ∀ s : Fin 7, test q761 (pinned q761 [2,1,1,2,2,1,1]) s
    ((![Route.ue 7,Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin761_2 : ∀ s : Fin 7, test q761 (pinned q761 [3,0,1,1,2,1,2]) s
    ((![Route.ue 7,Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin761_3 : ∀ s : Fin 7, test q761 (pinned q761 [2,0,2,1,3,1,1]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem split761 : Pass q761 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q761).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,3,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,3,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin761_0 s⟩
  · exact fun s => ⟨_,pin761_1 s⟩
  · exact fun s => ⟨_,pin761_2 s⟩
  · exact fun s => ⟨_,pin761_3 s⟩
theorem pin762_0 : ∀ s : Fin 7, test q762 (pinned q762 [3,2,3,2,3,2,3]) s
    ((![Route.ue 7,Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin762_1 : ∀ s : Fin 7, test q762 (pinned q762 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin762_2 : ∀ s : Fin 7, test q762 (pinned q762 [3,1,2,1,2,2,3]) s
    ((![Route.ue 7,Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin762_3 : ∀ s : Fin 7, test q762 (pinned q762 [2,1,3,1,3,2,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem split762 : Pass q762 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q762).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin762_0 s⟩
  · exact fun s => ⟨_,pin762_1 s⟩
  · exact fun s => ⟨_,pin762_2 s⟩
  · exact fun s => ⟨_,pin762_3 s⟩
theorem pin763_0 : ∀ s : Fin 7, test q763 (pinned q763 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin763_1 : ∀ s : Fin 7, test q763 (pinned q763 [2,1,1,2,2,1,1]) s
    ((![Route.ue 7,Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin763_2 : ∀ s : Fin 7, test q763 (pinned q763 [3,0,1,1,2,1,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin763_3 : ∀ s : Fin 7, test q763 (pinned q763 [2,0,2,1,3,1,1]) s
    ((![Route.ue 7,Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem split763 : Pass q763 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q763).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,3,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,3,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin763_0 s⟩
  · exact fun s => ⟨_,pin763_1 s⟩
  · exact fun s => ⟨_,pin763_2 s⟩
  · exact fun s => ⟨_,pin763_3 s⟩
theorem roots764 : ∀ s : Fin 7, test q764 (boxFor q764) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots765 : ∀ s : Fin 7, test q765 (boxFor q765) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots766 : ∀ s : Fin 7, test q766 (boxFor q766) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots767 : ∀ s : Fin 7, test q767 (boxFor q767) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin768_0 : ∀ s : Fin 7, test q768 (pinned q768 [3,2,3,2,3,2,3]) s
    ((![Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin768_1 : ∀ s : Fin 7, test q768 (pinned q768 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin768_2 : ∀ s : Fin 7, test q768 (pinned q768 [3,1,2,1,2,2,3]) s
    ((![Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin768_3 : ∀ s : Fin 7, test q768 (pinned q768 [2,1,3,1,3,2,2]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem split768 : Pass q768 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q768).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin768_0 s⟩
  · exact fun s => ⟨_,pin768_1 s⟩
  · exact fun s => ⟨_,pin768_2 s⟩
  · exact fun s => ⟨_,pin768_3 s⟩
theorem pin769_0 : ∀ s : Fin 7, test q769 (pinned q769 [3,1,2,2,3,1,2]) s
    ((![Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin769_1 : ∀ s : Fin 7, test q769 (pinned q769 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin769_2 : ∀ s : Fin 7, test q769 (pinned q769 [3,0,1,1,2,1,2]) s
    ((![Route.ue 7,Route.fromE 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7,Route.ue 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin769_3 : ∀ s : Fin 7, test q769 (pinned q769 [2,0,2,1,3,1,1]) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem split769 : Pass q769 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q769).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,3,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,3,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin769_0 s⟩
  · exact fun s => ⟨_,pin769_1 s⟩
  · exact fun s => ⟨_,pin769_2 s⟩
  · exact fun s => ⟨_,pin769_3 s⟩

theorem pass76 (q : Key) (hq : q ∈ block76) : Pass q := by
  simp only [block76,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split760
  · exact split761
  · exact split762
  · exact split763
  · exact Or.inr (Or.inl (fun s => ⟨_,roots764 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots765 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots766 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots767 s⟩))
  · exact split768
  · exact split769


#check pin760_0
#check pin760_1
#check pin760_2
#check pin760_3
#check split760
#check pin761_0
#check pin761_1
#check pin761_2
#check pin761_3
#check split761
#check pin762_0
#check pin762_1
#check pin762_2
#check pin762_3
#check split762
#check pin763_0
#check pin763_1
#check pin763_2
#check pin763_3
#check split763
#check roots764
#check roots765
#check roots766
#check roots767
#check pin768_0
#check pin768_1
#check pin768_2
#check pin768_3
#check split768
#check pin769_0
#check pin769_1
#check pin769_2
#check pin769_3
#check split769
#check pass76
#print axioms pin760_0
#print axioms pin760_1
#print axioms pin760_2
#print axioms pin760_3
#print axioms split760
#print axioms pin761_0
#print axioms pin761_1
#print axioms pin761_2
#print axioms pin761_3
#print axioms split761
#print axioms pin762_0
#print axioms pin762_1
#print axioms pin762_2
#print axioms pin762_3
#print axioms split762
#print axioms pin763_0
#print axioms pin763_1
#print axioms pin763_2
#print axioms pin763_3
#print axioms split763
#print axioms roots764
#print axioms roots765
#print axioms roots766
#print axioms roots767
#print axioms pin768_0
#print axioms pin768_1
#print axioms pin768_2
#print axioms pin768_3
#print axioms split768
#print axioms pin769_0
#print axioms pin769_1
#print axioms pin769_2
#print axioms pin769_3
#print axioms split769
#print axioms pass76

end Binary73.F2E5
