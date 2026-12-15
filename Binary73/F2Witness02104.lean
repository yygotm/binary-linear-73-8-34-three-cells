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

theorem roots50 : ∀ s : Fin 7, test q50 (boxFor q50) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots51 : ∀ s : Fin 7, test q51 (boxFor q51) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots52 : ∀ s : Fin 7, test q52 (boxFor q52) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots53 : ∀ s : Fin 7, test q53 (boxFor q53) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots54 : ∀ s : Fin 7, test q54 (boxFor q54) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots55 : ∀ s : Fin 7, test q55 (boxFor q55) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots56 : ∀ s : Fin 7, test q56 (boxFor q56) s
    ((![Route.ue 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots57 : ∀ s : Fin 7, test q57 (boxFor q57) s
    ((![Route.ue 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots58 : ∀ s : Fin 7, test q58 (boxFor q58) s
    ((![Route.ue 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots59 : ∀ s : Fin 7, test q59 (boxFor q59) s
    ((![Route.ue 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel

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

theorem pin60_0 : ∀ s : Fin 7, test q60 (pinned q60 [3,1,2,1,2,2,3]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 4 1,Route.ue 1,Route.fe 4 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin60_1 : ∀ s : Fin 7, test q60 (pinned q60 [2,1,3,1,3,2,2]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 4 1,Route.ue 1,Route.fe 4 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split60 : Pass q60 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q60).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin60_0 s⟩
  · exact fun s => ⟨_,pin60_1 s⟩
theorem pin61_0 : ∀ s : Fin 7, test q61 (pinned q61 [3,1,2,1,2,2,3]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 4 1,Route.ue 1,Route.fe 4 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin61_1 : ∀ s : Fin 7, test q61 (pinned q61 [2,1,1,1,1,2,2]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 4 1,Route.ue 1,Route.fe 4 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split61 : Pass q61 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q61).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin61_0 s⟩
  · exact fun s => ⟨_,pin61_1 s⟩
theorem pin62_0 : ∀ s : Fin 7, test q62 (pinned q62 [3,1,2,2,3,1,2]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 4 1,Route.ue 1,Route.fe 4 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin62_1 : ∀ s : Fin 7, test q62 (pinned q62 [2,1,1,2,2,1,1]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 4 1,Route.ue 1,Route.fe 4 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split62 : Pass q62 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q62).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin62_0 s⟩
  · exact fun s => ⟨_,pin62_1 s⟩
theorem pin63_0 : ∀ s : Fin 7, test q63 (pinned q63 [3,1,2,0,1,1,2]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 4 1,Route.ue 1,Route.fe 4 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin63_1 : ∀ s : Fin 7, test q63 (pinned q63 [2,1,3,0,2,1,1]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 4 1,Route.ue 1,Route.fe 4 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split63 : Pass q63 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q63).all fun t =>
      decide (t = [3,1,2,0,1,1,2] ∨ t = [2,1,3,0,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,3,0,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin63_0 s⟩
  · exact fun s => ⟨_,pin63_1 s⟩
theorem roots64 : ∀ s : Fin 7, test q64 (boxFor q64) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 4 9,Route.fromE 9,Route.fe 0 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots65 : ∀ s : Fin 7, test q65 (boxFor q65) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 4 9,Route.fromE 9,Route.fe 0 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots66 : ∀ s : Fin 7, test q66 (boxFor q66) s
    ((![Route.ue 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fe 4 9,Route.fromE 9,Route.fe 0 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots67 : ∀ s : Fin 7, test q67 (boxFor q67) s
    ((![Route.ue 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fe 4 9,Route.fromE 9,Route.fe 0 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots68 : ∀ s : Fin 7, test q68 (boxFor q68) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots69 : ∀ s : Fin 7, test q69 (boxFor q69) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass6 (q : Key) (hq : q ∈ block6) : Pass q := by
  simp only [block6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split60
  · exact split61
  · exact split62
  · exact split63
  · exact Or.inr (Or.inl (fun s => ⟨_,roots64 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots65 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots66 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots67 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots68 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots69 s⟩))

theorem roots70 : ∀ s : Fin 7, test q70 (boxFor q70) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots71 : ∀ s : Fin 7, test q71 (boxFor q71) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots72 : ∀ s : Fin 7, test q72 (boxFor q72) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 4 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots73 : ∀ s : Fin 7, test q73 (boxFor q73) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 4 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots74 : ∀ s : Fin 7, test q74 (boxFor q74) s
    ((![Route.ue 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 0 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots75 : ∀ s : Fin 7, test q75 (boxFor q75) s
    ((![Route.ue 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 0 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots76 : ∀ s : Fin 7, test q76 (boxFor q76) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots77 : ∀ s : Fin 7, test q77 (boxFor q77) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots78 : ∀ s : Fin 7, test q78 (boxFor q78) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots79 : ∀ s : Fin 7, test q79 (boxFor q79) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass7 (q : Key) (hq : q ∈ block7) : Pass q := by
  simp only [block7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots70 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots71 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots72 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots73 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots74 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots75 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots76 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots77 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots78 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots79 s⟩))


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
#check pin60_0
#check pin60_1
#check split60
#check pin61_0
#check pin61_1
#check split61
#check pin62_0
#check pin62_1
#check split62
#check pin63_0
#check pin63_1
#check split63
#check roots64
#check roots65
#check roots66
#check roots67
#check roots68
#check roots69
#check pass6
#check roots70
#check roots71
#check roots72
#check roots73
#check roots74
#check roots75
#check roots76
#check roots77
#check roots78
#check roots79
#check pass7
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
#print axioms pin60_0
#print axioms pin60_1
#print axioms split60
#print axioms pin61_0
#print axioms pin61_1
#print axioms split61
#print axioms pin62_0
#print axioms pin62_1
#print axioms split62
#print axioms pin63_0
#print axioms pin63_1
#print axioms split63
#print axioms roots64
#print axioms roots65
#print axioms roots66
#print axioms roots67
#print axioms roots68
#print axioms roots69
#print axioms pass6
#print axioms roots70
#print axioms roots71
#print axioms roots72
#print axioms roots73
#print axioms roots74
#print axioms roots75
#print axioms roots76
#print axioms roots77
#print axioms roots78
#print axioms roots79
#print axioms pass7

end Binary73.F2E5
