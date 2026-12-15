import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots402 : ∀ s : Fin 7, test q402 (boxFor q402) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots403 : ∀ s : Fin 7, test q403 (boxFor q403) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin404_0 : ∀ s : Fin 7, test q404 (pinned q404 [3,2,3,2,3,2,3]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin404_1 : ∀ s : Fin 7, test q404 (pinned q404 [2,2,2,2,2,2,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split404 : Pass q404 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q404).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin404_0 s⟩
  · exact fun s => ⟨_,pin404_1 s⟩
theorem pin405_0 : ∀ s : Fin 7, test q405 (pinned q405 [3,1,2,1,2,2,3]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin405_1 : ∀ s : Fin 7, test q405 (pinned q405 [2,1,1,1,1,2,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split405 : Pass q405 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q405).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin405_0 s⟩
  · exact fun s => ⟨_,pin405_1 s⟩
theorem pin406_0 : ∀ s : Fin 7, test q406 (pinned q406 [3,1,2,2,3,1,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin406_1 : ∀ s : Fin 7, test q406 (pinned q406 [2,1,1,2,2,1,1]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split406 : Pass q406 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q406).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin406_0 s⟩
  · exact fun s => ⟨_,pin406_1 s⟩
theorem pin407_0 : ∀ s : Fin 7, test q407 (pinned q407 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin407_1 : ∀ s : Fin 7, test q407 (pinned q407 [2,2,2,1,1,1,1]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split407 : Pass q407 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q407).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin407_0 s⟩
  · exact fun s => ⟨_,pin407_1 s⟩

theorem pass125_37 (q : Key) (hq : q ∈ block125_37) : Pass q := by
  simp only [block125_37,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots402 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots403 s⟩))
  · exact split404
  · exact split405
  · exact split406
  · exact split407

theorem roots408 : ∀ s : Fin 7, test q408 (boxFor q408) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots409 : ∀ s : Fin 7, test q409 (boxFor q409) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots410 : ∀ s : Fin 7, test q410 (boxFor q410) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots411 : ∀ s : Fin 7, test q411 (boxFor q411) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin412_0 : ∀ s : Fin 7, test q412 (pinned q412 [3,2,3,2,3,2,3]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin412_1 : ∀ s : Fin 7, test q412 (pinned q412 [2,2,2,2,2,2,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split412 : Pass q412 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q412).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin412_0 s⟩
  · exact fun s => ⟨_,pin412_1 s⟩
theorem pin413_0 : ∀ s : Fin 7, test q413 (pinned q413 [3,1,2,1,2,2,3]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin413_1 : ∀ s : Fin 7, test q413 (pinned q413 [2,1,1,1,1,2,2]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split413 : Pass q413 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q413).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin413_0 s⟩
  · exact fun s => ⟨_,pin413_1 s⟩
theorem pin414_0 : ∀ s : Fin 7, test q414 (pinned q414 [3,1,2,2,3,1,2]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin414_1 : ∀ s : Fin 7, test q414 (pinned q414 [2,1,1,2,2,1,1]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split414 : Pass q414 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q414).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin414_0 s⟩
  · exact fun s => ⟨_,pin414_1 s⟩

theorem pass125_38 (q : Key) (hq : q ∈ block125_38) : Pass q := by
  simp only [block125_38,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots408 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots409 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots410 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots411 s⟩))
  · exact split412
  · exact split413
  · exact split414

theorem pin415_0 : ∀ s : Fin 7, test q415 (pinned q415 [3,2,3,1,2,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin415_1 : ∀ s : Fin 7, test q415 (pinned q415 [2,2,2,1,1,1,1]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split415 : Pass q415 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q415).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin415_0 s⟩
  · exact fun s => ⟨_,pin415_1 s⟩
theorem roots416 : ∀ s : Fin 7, test q416 (boxFor q416) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots417 : ∀ s : Fin 7, test q417 (boxFor q417) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty418 : boxFor q418 4 = [] := by decide +kernel
theorem empty419 : boxFor q419 4 = [] := by decide +kernel
theorem roots420 : ∀ s : Fin 7, test q420 (boxFor q420) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots421 : ∀ s : Fin 7, test q421 (boxFor q421) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots422 : ∀ s : Fin 7, test q422 (boxFor q422) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots423 : ∀ s : Fin 7, test q423 (boxFor q423) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_39 (q : Key) (hq : q ∈ block125_39) : Pass q := by
  simp only [block125_39,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split415
  · exact Or.inr (Or.inl (fun s => ⟨_,roots416 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots417 s⟩))
  · exact Or.inl empty418
  · exact Or.inl empty419
  · exact Or.inr (Or.inl (fun s => ⟨_,roots420 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots421 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots422 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots423 s⟩))

#check roots402
#check roots403
#check pin404_0
#check pin404_1
#check split404
#check pin405_0
#check pin405_1
#check split405
#check pin406_0
#check pin406_1
#check split406
#check pin407_0
#check pin407_1
#check split407
#check pass125_37
#check roots408
#check roots409
#check roots410
#check roots411
#check pin412_0
#check pin412_1
#check split412
#check pin413_0
#check pin413_1
#check split413
#check pin414_0
#check pin414_1
#check split414
#check pass125_38
#check pin415_0
#check pin415_1
#check split415
#check roots416
#check roots417
#check empty418
#check empty419
#check roots420
#check roots421
#check roots422
#check roots423
#check pass125_39
#print axioms roots402
#print axioms roots403
#print axioms pin404_0
#print axioms pin404_1
#print axioms split404
#print axioms pin405_0
#print axioms pin405_1
#print axioms split405
#print axioms pin406_0
#print axioms pin406_1
#print axioms split406
#print axioms pin407_0
#print axioms pin407_1
#print axioms split407
#print axioms pass125_37
#print axioms roots408
#print axioms roots409
#print axioms roots410
#print axioms roots411
#print axioms pin412_0
#print axioms pin412_1
#print axioms split412
#print axioms pin413_0
#print axioms pin413_1
#print axioms split413
#print axioms pin414_0
#print axioms pin414_1
#print axioms split414
#print axioms pass125_38
#print axioms pin415_0
#print axioms pin415_1
#print axioms split415
#print axioms roots416
#print axioms roots417
#print axioms empty418
#print axioms empty419
#print axioms roots420
#print axioms roots421
#print axioms roots422
#print axioms roots423
#print axioms pass125_39

end Binary73.F2E4
