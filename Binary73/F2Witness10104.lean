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

theorem roots290 : ∀ s : Fin 7, test q290 (boxFor q290) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots291 : ∀ s : Fin 7, test q291 (boxFor q291) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots292 : ∀ s : Fin 7, test q292 (boxFor q292) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots293 : ∀ s : Fin 7, test q293 (boxFor q293) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots294 : ∀ s : Fin 7, test q294 (boxFor q294) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots295 : ∀ s : Fin 7, test q295 (boxFor q295) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots296 : ∀ s : Fin 7, test q296 (boxFor q296) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 12 9,Route.fromE 9,Route.fe 0 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots297 : ∀ s : Fin 7, test q297 (boxFor q297) s
    ((![Route.ue 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fe 12 9,Route.fromE 9,Route.fe 0 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots298 : ∀ s : Fin 7, test q298 (boxFor q298) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fe 12 9,Route.fromE 9,Route.fe 0 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots299 : ∀ s : Fin 7, test q299 (boxFor q299) s
    ((![Route.ue 9,Route.fromE 9,Route.fe 0 9,Route.fromE 9,Route.fe 12 9,Route.fromE 9,Route.fe 0 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass29 (q : Key) (hq : q ∈ block29) : Pass q := by
  simp only [block29,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots290 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots291 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots292 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots293 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots294 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots295 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots296 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots297 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots298 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots299 s⟩))

theorem roots300 : ∀ s : Fin 7, test q300 (boxFor q300) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots301 : ∀ s : Fin 7, test q301 (boxFor q301) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots302 : ∀ s : Fin 7, test q302 (boxFor q302) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots303 : ∀ s : Fin 7, test q303 (boxFor q303) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots304 : ∀ s : Fin 7, test q304 (boxFor q304) s
    ((![Route.ue 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots305 : ∀ s : Fin 7, test q305 (boxFor q305) s
    ((![Route.ue 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots306 : ∀ s : Fin 7, test q306 (boxFor q306) s
    ((![Route.ue 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots307 : ∀ s : Fin 7, test q307 (boxFor q307) s
    ((![Route.ue 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin308_0 : ∀ s : Fin 7, test q308 (pinned q308 [3,1,2,2,3,1,2]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 12 1,Route.ue 1,Route.fe 12 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin308_1 : ∀ s : Fin 7, test q308 (pinned q308 [2,1,3,2,2,1,3]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 12 1,Route.ue 1,Route.fe 12 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split308 : Pass q308 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q308).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin308_0 s⟩
  · exact fun s => ⟨_,pin308_1 s⟩
theorem pin309_0 : ∀ s : Fin 7, test q309 (pinned q309 [3,1,2,1,2,2,3]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 12 1,Route.ue 1,Route.fe 12 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin309_1 : ∀ s : Fin 7, test q309 (pinned q309 [2,1,1,1,1,2,2]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 12 1,Route.ue 1,Route.fe 12 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split309 : Pass q309 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q309).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin309_0 s⟩
  · exact fun s => ⟨_,pin309_1 s⟩

theorem pass30 (q : Key) (hq : q ∈ block30) : Pass q := by
  simp only [block30,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots300 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots301 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots302 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots303 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots304 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots305 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots306 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots307 s⟩))
  · exact split308
  · exact split309

theorem pin310_0 : ∀ s : Fin 7, test q310 (pinned q310 [3,1,2,2,3,1,2]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 12 1,Route.ue 1,Route.fe 12 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin310_1 : ∀ s : Fin 7, test q310 (pinned q310 [2,1,1,2,2,1,1]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 12 1,Route.ue 1,Route.fe 12 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split310 : Pass q310 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q310).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin310_0 s⟩
  · exact fun s => ⟨_,pin310_1 s⟩
theorem pin311_0 : ∀ s : Fin 7, test q311 (pinned q311 [3,1,2,1,2,0,1]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 12 1,Route.ue 1,Route.fe 12 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin311_1 : ∀ s : Fin 7, test q311 (pinned q311 [2,1,3,1,1,0,2]) s
    ((![Route.ue 1,Route.fromE 1,Route.fe 12 1,Route.ue 1,Route.fe 12 1,Route.ue 1,Route.ue 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split311 : Pass q311 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q311).all fun t =>
      decide (t = [3,1,2,1,2,0,1] ∨ t = [2,1,3,1,1,0,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,0,1] ∨ ns = [2,1,3,1,1,0,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin311_0 s⟩
  · exact fun s => ⟨_,pin311_1 s⟩
theorem roots312 : ∀ s : Fin 7, test q312 (boxFor q312) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots313 : ∀ s : Fin 7, test q313 (boxFor q313) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots314 : ∀ s : Fin 7, test q314 (boxFor q314) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots315 : ∀ s : Fin 7, test q315 (boxFor q315) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 12 5,Route.fromE 5,Route.fe 12 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots316 : ∀ s : Fin 7, test q316 (boxFor q316) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 12 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots317 : ∀ s : Fin 7, test q317 (boxFor q317) s
    ((![Route.ue 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 0 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots318 : ∀ s : Fin 7, test q318 (boxFor q318) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 12 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots319 : ∀ s : Fin 7, test q319 (boxFor q319) s
    ((![Route.ue 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 12 13,Route.fromE 13,Route.fe 0 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass31 (q : Key) (hq : q ∈ block31) : Pass q := by
  simp only [block31,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split310
  · exact split311
  · exact Or.inr (Or.inl (fun s => ⟨_,roots312 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots313 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots314 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots315 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots316 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots317 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots318 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots319 s⟩))


#check roots290
#check roots291
#check roots292
#check roots293
#check roots294
#check roots295
#check roots296
#check roots297
#check roots298
#check roots299
#check pass29
#check roots300
#check roots301
#check roots302
#check roots303
#check roots304
#check roots305
#check roots306
#check roots307
#check pin308_0
#check pin308_1
#check split308
#check pin309_0
#check pin309_1
#check split309
#check pass30
#check pin310_0
#check pin310_1
#check split310
#check pin311_0
#check pin311_1
#check split311
#check roots312
#check roots313
#check roots314
#check roots315
#check roots316
#check roots317
#check roots318
#check roots319
#check pass31
#print axioms roots290
#print axioms roots291
#print axioms roots292
#print axioms roots293
#print axioms roots294
#print axioms roots295
#print axioms roots296
#print axioms roots297
#print axioms roots298
#print axioms roots299
#print axioms pass29
#print axioms roots300
#print axioms roots301
#print axioms roots302
#print axioms roots303
#print axioms roots304
#print axioms roots305
#print axioms roots306
#print axioms roots307
#print axioms pin308_0
#print axioms pin308_1
#print axioms split308
#print axioms pin309_0
#print axioms pin309_1
#print axioms split309
#print axioms pass30
#print axioms pin310_0
#print axioms pin310_1
#print axioms split310
#print axioms pin311_0
#print axioms pin311_1
#print axioms split311
#print axioms roots312
#print axioms roots313
#print axioms roots314
#print axioms roots315
#print axioms roots316
#print axioms roots317
#print axioms roots318
#print axioms roots319
#print axioms pass31

end Binary73.F2E5
