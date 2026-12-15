import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin373_0 : ∀ s : Fin 7, test q373 (pinned q373 [3,1,2,1,2,2,3]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin373_1 : ∀ s : Fin 7, test q373 (pinned q373 [2,1,1,1,1,2,2]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin373_2 : ∀ s : Fin 7, test q373 (pinned q373 [3,0,1,1,2,1,2]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin373_3 : ∀ s : Fin 7, test q373 (pinned q373 [2,0,2,1,1,1,3]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin373_4 : ∀ s : Fin 7, test q373 (pinned q373 [3,1,2,0,1,1,2]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin373_5 : ∀ s : Fin 7, test q373 (pinned q373 [2,1,1,0,2,1,3]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin373_6 : ∀ s : Fin 7, test q373 (pinned q373 [3,0,1,0,1,2,3]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin373_7 : ∀ s : Fin 7, test q373 (pinned q373 [2,0,2,0,2,2,2]) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.fromE 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split373 : Pass q373 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q373).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3] ∨ t = [3,0,1,0,1,2,3] ∨ t = [2,0,2,0,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] ∨ ns = [3,0,1,0,1,2,3] ∨ ns = [2,0,2,0,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin373_0 s⟩
  · exact fun s => ⟨_,pin373_1 s⟩
  · exact fun s => ⟨_,pin373_2 s⟩
  · exact fun s => ⟨_,pin373_3 s⟩
  · exact fun s => ⟨_,pin373_4 s⟩
  · exact fun s => ⟨_,pin373_5 s⟩
  · exact fun s => ⟨_,pin373_6 s⟩
  · exact fun s => ⟨_,pin373_7 s⟩
theorem roots374 : ∀ s : Fin 7, test q374 (boxFor q374) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots375 : ∀ s : Fin 7, test q375 (boxFor q375) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_30 (q : Key) (hq : q ∈ block125_30) : Pass q := by
  simp only [block125_30,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact split373
  · exact Or.inr (Or.inl (fun s => ⟨_,roots374 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots375 s⟩))

theorem pin376_0 : ∀ s : Fin 7, test q376 (pinned q376 [3,1,2,2,3,1,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin376_1 : ∀ s : Fin 7, test q376 (pinned q376 [2,1,3,2,2,1,3]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin376_2 : ∀ s : Fin 7, test q376 (pinned q376 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin376_3 : ∀ s : Fin 7, test q376 (pinned q376 [2,2,2,1,3,1,3]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split376 : Pass q376 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q376).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin376_0 s⟩
  · exact fun s => ⟨_,pin376_1 s⟩
  · exact fun s => ⟨_,pin376_2 s⟩
  · exact fun s => ⟨_,pin376_3 s⟩
theorem pin377_0 : ∀ s : Fin 7, test q377 (pinned q377 [3,0,1,1,2,1,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin377_1 : ∀ s : Fin 7, test q377 (pinned q377 [2,0,2,1,1,1,3]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin377_2 : ∀ s : Fin 7, test q377 (pinned q377 [3,1,2,0,1,1,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin377_3 : ∀ s : Fin 7, test q377 (pinned q377 [2,1,1,0,2,1,3]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split377 : Pass q377 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q377).all fun t =>
      decide (t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin377_0 s⟩
  · exact fun s => ⟨_,pin377_1 s⟩
  · exact fun s => ⟨_,pin377_2 s⟩
  · exact fun s => ⟨_,pin377_3 s⟩

theorem pass125_31 (q : Key) (hq : q ∈ block125_31) : Pass q := by
  simp only [block125_31,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split376
  · exact split377

theorem pin378_0 : ∀ s : Fin 7, test q378 (pinned q378 [3,1,2,2,3,1,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin378_1 : ∀ s : Fin 7, test q378 (pinned q378 [2,1,1,2,2,1,1]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin378_2 : ∀ s : Fin 7, test q378 (pinned q378 [3,0,1,1,2,1,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin378_3 : ∀ s : Fin 7, test q378 (pinned q378 [2,0,2,1,3,1,1]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split378 : Pass q378 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q378).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,3,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,3,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin378_0 s⟩
  · exact fun s => ⟨_,pin378_1 s⟩
  · exact fun s => ⟨_,pin378_2 s⟩
  · exact fun s => ⟨_,pin378_3 s⟩
theorem pin379_0 : ∀ s : Fin 7, test q379 (pinned q379 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin379_1 : ∀ s : Fin 7, test q379 (pinned q379 [2,2,2,1,1,1,1]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin379_2 : ∀ s : Fin 7, test q379 (pinned q379 [3,1,2,0,1,1,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin379_3 : ∀ s : Fin 7, test q379 (pinned q379 [2,1,3,0,2,1,1]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split379 : Pass q379 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q379).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,3,0,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,3,0,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin379_0 s⟩
  · exact fun s => ⟨_,pin379_1 s⟩
  · exact fun s => ⟨_,pin379_2 s⟩
  · exact fun s => ⟨_,pin379_3 s⟩

theorem pass125_32 (q : Key) (hq : q ∈ block125_32) : Pass q := by
  simp only [block125_32,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split378
  · exact split379

theorem pin380_0 : ∀ s : Fin 7, test q380 (pinned q380 [3,1,2,2,3,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin380_1 : ∀ s : Fin 7, test q380 (pinned q380 [2,1,3,2,2,1,3]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin380_2 : ∀ s : Fin 7, test q380 (pinned q380 [3,2,3,1,2,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin380_3 : ∀ s : Fin 7, test q380 (pinned q380 [2,2,2,1,3,1,3]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split380 : Pass q380 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q380).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin380_0 s⟩
  · exact fun s => ⟨_,pin380_1 s⟩
  · exact fun s => ⟨_,pin380_2 s⟩
  · exact fun s => ⟨_,pin380_3 s⟩
theorem pin381_0 : ∀ s : Fin 7, test q381 (pinned q381 [3,0,1,1,2,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin381_1 : ∀ s : Fin 7, test q381 (pinned q381 [2,0,2,1,1,1,3]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin381_2 : ∀ s : Fin 7, test q381 (pinned q381 [3,1,2,0,1,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin381_3 : ∀ s : Fin 7, test q381 (pinned q381 [2,1,1,0,2,1,3]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split381 : Pass q381 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q381).all fun t =>
      decide (t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin381_0 s⟩
  · exact fun s => ⟨_,pin381_1 s⟩
  · exact fun s => ⟨_,pin381_2 s⟩
  · exact fun s => ⟨_,pin381_3 s⟩

theorem pass125_33 (q : Key) (hq : q ∈ block125_33) : Pass q := by
  simp only [block125_33,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split380
  · exact split381

#check pin373_0
#check pin373_1
#check pin373_2
#check pin373_3
#check pin373_4
#check pin373_5
#check pin373_6
#check pin373_7
#check split373
#check roots374
#check roots375
#check pass125_30
#check pin376_0
#check pin376_1
#check pin376_2
#check pin376_3
#check split376
#check pin377_0
#check pin377_1
#check pin377_2
#check pin377_3
#check split377
#check pass125_31
#check pin378_0
#check pin378_1
#check pin378_2
#check pin378_3
#check split378
#check pin379_0
#check pin379_1
#check pin379_2
#check pin379_3
#check split379
#check pass125_32
#check pin380_0
#check pin380_1
#check pin380_2
#check pin380_3
#check split380
#check pin381_0
#check pin381_1
#check pin381_2
#check pin381_3
#check split381
#check pass125_33
#print axioms pin373_0
#print axioms pin373_1
#print axioms pin373_2
#print axioms pin373_3
#print axioms pin373_4
#print axioms pin373_5
#print axioms pin373_6
#print axioms pin373_7
#print axioms split373
#print axioms roots374
#print axioms roots375
#print axioms pass125_30
#print axioms pin376_0
#print axioms pin376_1
#print axioms pin376_2
#print axioms pin376_3
#print axioms split376
#print axioms pin377_0
#print axioms pin377_1
#print axioms pin377_2
#print axioms pin377_3
#print axioms split377
#print axioms pass125_31
#print axioms pin378_0
#print axioms pin378_1
#print axioms pin378_2
#print axioms pin378_3
#print axioms split378
#print axioms pin379_0
#print axioms pin379_1
#print axioms pin379_2
#print axioms pin379_3
#print axioms split379
#print axioms pass125_32
#print axioms pin380_0
#print axioms pin380_1
#print axioms pin380_2
#print axioms pin380_3
#print axioms split380
#print axioms pin381_0
#print axioms pin381_1
#print axioms pin381_2
#print axioms pin381_3
#print axioms split381
#print axioms pass125_33

end Binary73.F2E4
