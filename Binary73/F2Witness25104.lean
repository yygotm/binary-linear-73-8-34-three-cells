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

theorem pin710_0 : ∀ s : Fin 7, test q710 (pinned q710 [3,2,3,2,3,2,3]) s
    ((![Route.ue 15,Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin710_1 : ∀ s : Fin 7, test q710 (pinned q710 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin710_2 : ∀ s : Fin 7, test q710 (pinned q710 [3,1,2,2,3,1,2]) s
    ((![Route.ue 15,Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin710_3 : ∀ s : Fin 7, test q710 (pinned q710 [2,1,3,2,2,1,3]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split710 : Pass q710 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q710).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin710_0 s⟩
  · exact fun s => ⟨_,pin710_1 s⟩
  · exact fun s => ⟨_,pin710_2 s⟩
  · exact fun s => ⟨_,pin710_3 s⟩
theorem pin711_0 : ∀ s : Fin 7, test q711 (pinned q711 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin711_1 : ∀ s : Fin 7, test q711 (pinned q711 [2,1,1,1,1,2,2]) s
    ((![Route.ue 15,Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin711_2 : ∀ s : Fin 7, test q711 (pinned q711 [3,0,1,1,2,1,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin711_3 : ∀ s : Fin 7, test q711 (pinned q711 [2,0,2,1,1,1,3]) s
    ((![Route.ue 15,Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split711 : Pass q711 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q711).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin711_0 s⟩
  · exact fun s => ⟨_,pin711_1 s⟩
  · exact fun s => ⟨_,pin711_2 s⟩
  · exact fun s => ⟨_,pin711_3 s⟩
theorem roots712 : ∀ s : Fin 7, test q712 (boxFor q712) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots713 : ∀ s : Fin 7, test q713 (boxFor q713) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots714 : ∀ s : Fin 7, test q714 (boxFor q714) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots715 : ∀ s : Fin 7, test q715 (boxFor q715) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin716_0 : ∀ s : Fin 7, test q716 (pinned q716 [3,2,3,2,3,2,3]) s
    ((![Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin716_1 : ∀ s : Fin 7, test q716 (pinned q716 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin716_2 : ∀ s : Fin 7, test q716 (pinned q716 [3,1,2,2,3,1,2]) s
    ((![Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin716_3 : ∀ s : Fin 7, test q716 (pinned q716 [2,1,3,2,2,1,3]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split716 : Pass q716 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q716).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin716_0 s⟩
  · exact fun s => ⟨_,pin716_1 s⟩
  · exact fun s => ⟨_,pin716_2 s⟩
  · exact fun s => ⟨_,pin716_3 s⟩
theorem pin717_0 : ∀ s : Fin 7, test q717 (pinned q717 [3,1,2,1,2,2,3]) s
    ((![Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin717_1 : ∀ s : Fin 7, test q717 (pinned q717 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin717_2 : ∀ s : Fin 7, test q717 (pinned q717 [3,0,1,1,2,1,2]) s
    ((![Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin717_3 : ∀ s : Fin 7, test q717 (pinned q717 [2,0,2,1,1,1,3]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split717 : Pass q717 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q717).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin717_0 s⟩
  · exact fun s => ⟨_,pin717_1 s⟩
  · exact fun s => ⟨_,pin717_2 s⟩
  · exact fun s => ⟨_,pin717_3 s⟩
theorem pin718_0 : ∀ s : Fin 7, test q718 (pinned q718 [3,2,3,2,3,2,3]) s
    ((![Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin718_1 : ∀ s : Fin 7, test q718 (pinned q718 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin718_2 : ∀ s : Fin 7, test q718 (pinned q718 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin718_3 : ∀ s : Fin 7, test q718 (pinned q718 [2,1,3,2,2,1,3]) s
    ((![Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split718 : Pass q718 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q718).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin718_0 s⟩
  · exact fun s => ⟨_,pin718_1 s⟩
  · exact fun s => ⟨_,pin718_2 s⟩
  · exact fun s => ⟨_,pin718_3 s⟩
theorem pin719_0 : ∀ s : Fin 7, test q719 (pinned q719 [3,1,2,1,2,2,3]) s
    ((![Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin719_1 : ∀ s : Fin 7, test q719 (pinned q719 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin719_2 : ∀ s : Fin 7, test q719 (pinned q719 [3,0,1,1,2,1,2]) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin719_3 : ∀ s : Fin 7, test q719 (pinned q719 [2,0,2,1,1,1,3]) s
    ((![Route.ue 15,Route.fromE 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15,Route.ue 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split719 : Pass q719 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q719).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin719_0 s⟩
  · exact fun s => ⟨_,pin719_1 s⟩
  · exact fun s => ⟨_,pin719_2 s⟩
  · exact fun s => ⟨_,pin719_3 s⟩

theorem pass71 (q : Key) (hq : q ∈ block71) : Pass q := by
  simp only [block71,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split710
  · exact split711
  · exact Or.inr (Or.inl (fun s => ⟨_,roots712 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots713 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots714 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots715 s⟩))
  · exact split716
  · exact split717
  · exact split718
  · exact split719


#check pin710_0
#check pin710_1
#check pin710_2
#check pin710_3
#check split710
#check pin711_0
#check pin711_1
#check pin711_2
#check pin711_3
#check split711
#check roots712
#check roots713
#check roots714
#check roots715
#check pin716_0
#check pin716_1
#check pin716_2
#check pin716_3
#check split716
#check pin717_0
#check pin717_1
#check pin717_2
#check pin717_3
#check split717
#check pin718_0
#check pin718_1
#check pin718_2
#check pin718_3
#check split718
#check pin719_0
#check pin719_1
#check pin719_2
#check pin719_3
#check split719
#check pass71
#print axioms pin710_0
#print axioms pin710_1
#print axioms pin710_2
#print axioms pin710_3
#print axioms split710
#print axioms pin711_0
#print axioms pin711_1
#print axioms pin711_2
#print axioms pin711_3
#print axioms split711
#print axioms roots712
#print axioms roots713
#print axioms roots714
#print axioms roots715
#print axioms pin716_0
#print axioms pin716_1
#print axioms pin716_2
#print axioms pin716_3
#print axioms split716
#print axioms pin717_0
#print axioms pin717_1
#print axioms pin717_2
#print axioms pin717_3
#print axioms split717
#print axioms pin718_0
#print axioms pin718_1
#print axioms pin718_2
#print axioms pin718_3
#print axioms split718
#print axioms pin719_0
#print axioms pin719_1
#print axioms pin719_2
#print axioms pin719_3
#print axioms split719
#print axioms pass71

end Binary73.F2E5
