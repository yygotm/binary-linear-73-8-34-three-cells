import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin382_0 : ∀ s : Fin 7, test q382 (pinned q382 [3,1,2,2,3,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin382_1 : ∀ s : Fin 7, test q382 (pinned q382 [2,1,1,2,2,1,1]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin382_2 : ∀ s : Fin 7, test q382 (pinned q382 [3,0,1,1,2,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin382_3 : ∀ s : Fin 7, test q382 (pinned q382 [2,0,2,1,3,1,1]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split382 : Pass q382 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q382).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,3,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,3,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin382_0 s⟩
  · exact fun s => ⟨_,pin382_1 s⟩
  · exact fun s => ⟨_,pin382_2 s⟩
  · exact fun s => ⟨_,pin382_3 s⟩
theorem pin383_0 : ∀ s : Fin 7, test q383 (pinned q383 [3,2,3,1,2,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin383_1 : ∀ s : Fin 7, test q383 (pinned q383 [2,2,2,1,1,1,1]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin383_2 : ∀ s : Fin 7, test q383 (pinned q383 [3,1,2,0,1,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin383_3 : ∀ s : Fin 7, test q383 (pinned q383 [2,1,3,0,2,1,1]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split383 : Pass q383 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q383).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,3,0,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,3,0,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin383_0 s⟩
  · exact fun s => ⟨_,pin383_1 s⟩
  · exact fun s => ⟨_,pin383_2 s⟩
  · exact fun s => ⟨_,pin383_3 s⟩
theorem roots384 : ∀ s : Fin 7, test q384 (boxFor q384) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots385 : ∀ s : Fin 7, test q385 (boxFor q385) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_34 (q : Key) (hq : q ∈ block125_34) : Pass q := by
  simp only [block125_34,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact split382
  · exact split383
  · exact Or.inr (Or.inl (fun s => ⟨_,roots384 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots385 s⟩))

theorem pin386_0 : ∀ s : Fin 7, test q386 (pinned q386 [3,1,2,2,3,1,2]) s
    ((![Route.ee 6 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.ee 6 11,Route.fromE 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin386_1 : ∀ s : Fin 7, test q386 (pinned q386 [2,1,1,2,2,1,1]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split386 : Pass q386 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q386).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin386_0 s⟩
  · exact fun s => ⟨_,pin386_1 s⟩
theorem pin387_0 : ∀ s : Fin 7, test q387 (pinned q387 [3,2,3,1,2,1,2]) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin387_1 : ∀ s : Fin 7, test q387 (pinned q387 [2,2,2,1,1,1,1]) s
    ((![Route.ee 6 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.ee 6 11,Route.fromE 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split387 : Pass q387 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q387).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin387_0 s⟩
  · exact fun s => ⟨_,pin387_1 s⟩
theorem roots388 : ∀ s : Fin 7, test q388 (boxFor q388) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots389 : ∀ s : Fin 7, test q389 (boxFor q389) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots390 : ∀ s : Fin 7, test q390 (boxFor q390) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots391 : ∀ s : Fin 7, test q391 (boxFor q391) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots392 : ∀ s : Fin 7, test q392 (boxFor q392) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots393 : ∀ s : Fin 7, test q393 (boxFor q393) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_35 (q : Key) (hq : q ∈ block125_35) : Pass q := by
  simp only [block125_35,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split386
  · exact split387
  · exact Or.inr (Or.inl (fun s => ⟨_,roots388 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots389 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots390 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots391 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots392 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots393 s⟩))

theorem pin394_0 : ∀ s : Fin 7, test q394 (pinned q394 [3,1,2,2,3,1,2]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin394_1 : ∀ s : Fin 7, test q394 (pinned q394 [2,1,1,2,2,1,1]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split394 : Pass q394 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q394).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin394_0 s⟩
  · exact fun s => ⟨_,pin394_1 s⟩
theorem pin395_0 : ∀ s : Fin 7, test q395 (pinned q395 [3,2,3,1,2,1,2]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin395_1 : ∀ s : Fin 7, test q395 (pinned q395 [2,2,2,1,1,1,1]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split395 : Pass q395 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q395).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin395_0 s⟩
  · exact fun s => ⟨_,pin395_1 s⟩
theorem roots396 : ∀ s : Fin 7, test q396 (boxFor q396) s
    ((![Route.ee 7 10,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots397 : ∀ s : Fin 7, test q397 (boxFor q397) s
    ((![Route.ee 7 10,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots398 : ∀ s : Fin 7, test q398 (boxFor q398) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots399 : ∀ s : Fin 7, test q399 (boxFor q399) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots400 : ∀ s : Fin 7, test q400 (boxFor q400) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots401 : ∀ s : Fin 7, test q401 (boxFor q401) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_36 (q : Key) (hq : q ∈ block125_36) : Pass q := by
  simp only [block125_36,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split394
  · exact split395
  · exact Or.inr (Or.inl (fun s => ⟨_,roots396 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots397 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots398 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots399 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots400 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots401 s⟩))

#check pin382_0
#check pin382_1
#check pin382_2
#check pin382_3
#check split382
#check pin383_0
#check pin383_1
#check pin383_2
#check pin383_3
#check split383
#check roots384
#check roots385
#check pass125_34
#check pin386_0
#check pin386_1
#check split386
#check pin387_0
#check pin387_1
#check split387
#check roots388
#check roots389
#check roots390
#check roots391
#check roots392
#check roots393
#check pass125_35
#check pin394_0
#check pin394_1
#check split394
#check pin395_0
#check pin395_1
#check split395
#check roots396
#check roots397
#check roots398
#check roots399
#check roots400
#check roots401
#check pass125_36
#print axioms pin382_0
#print axioms pin382_1
#print axioms pin382_2
#print axioms pin382_3
#print axioms split382
#print axioms pin383_0
#print axioms pin383_1
#print axioms pin383_2
#print axioms pin383_3
#print axioms split383
#print axioms roots384
#print axioms roots385
#print axioms pass125_34
#print axioms pin386_0
#print axioms pin386_1
#print axioms split386
#print axioms pin387_0
#print axioms pin387_1
#print axioms split387
#print axioms roots388
#print axioms roots389
#print axioms roots390
#print axioms roots391
#print axioms roots392
#print axioms roots393
#print axioms pass125_35
#print axioms pin394_0
#print axioms pin394_1
#print axioms split394
#print axioms pin395_0
#print axioms pin395_1
#print axioms split395
#print axioms roots396
#print axioms roots397
#print axioms roots398
#print axioms roots399
#print axioms roots400
#print axioms roots401
#print axioms pass125_36

end Binary73.F2E4
