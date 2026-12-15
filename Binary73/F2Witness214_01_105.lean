import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots602 : ∀ s : Fin 7, test q602 (boxFor q602) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots603 : ∀ s : Fin 7, test q603 (boxFor q603) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots604 : ∀ s : Fin 7, test q604 (boxFor q604) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots605 : ∀ s : Fin 7, test q605 (boxFor q605) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots606 : ∀ s : Fin 7, test q606 (boxFor q606) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots607 : ∀ s : Fin 7, test q607 (boxFor q607) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin608_0 : ∀ s : Fin 7, test q608 (pinned q608 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin608_1 : ∀ s : Fin 7, test q608 (pinned q608 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin608_2 : ∀ s : Fin 7, test q608 (pinned q608 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin608_3 : ∀ s : Fin 7, test q608 (pinned q608 [2,2,2,1,3,1,3]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split608 : Pass q608 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q608).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin608_0 s⟩
  · exact fun s => ⟨_,pin608_1 s⟩
  · exact fun s => ⟨_,pin608_2 s⟩
  · exact fun s => ⟨_,pin608_3 s⟩

theorem pass214_3 (q : Key) (hq : q ∈ block214_3) : Pass q := by
  simp only [block214_3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots602 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots603 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots604 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots605 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots606 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots607 s⟩))
  · exact split608

theorem pin609_0 : ∀ s : Fin 7, test q609 (pinned q609 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin609_1 : ∀ s : Fin 7, test q609 (pinned q609 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin609_2 : ∀ s : Fin 7, test q609 (pinned q609 [3,1,2,0,1,1,2]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin609_3 : ∀ s : Fin 7, test q609 (pinned q609 [2,1,1,0,2,1,3]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split609 : Pass q609 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q609).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin609_0 s⟩
  · exact fun s => ⟨_,pin609_1 s⟩
  · exact fun s => ⟨_,pin609_2 s⟩
  · exact fun s => ⟨_,pin609_3 s⟩
theorem pin610_0 : ∀ s : Fin 7, test q610 (pinned q610 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin610_1 : ∀ s : Fin 7, test q610 (pinned q610 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin610_2 : ∀ s : Fin 7, test q610 (pinned q610 [3,1,2,1,2,0,1]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin610_3 : ∀ s : Fin 7, test q610 (pinned q610 [2,1,1,1,3,0,2]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split610 : Pass q610 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q610).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,1,2,1,2,0,1] ∨ t = [2,1,1,1,3,0,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,1,2,1,2,0,1] ∨ ns = [2,1,1,1,3,0,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin610_0 s⟩
  · exact fun s => ⟨_,pin610_1 s⟩
  · exact fun s => ⟨_,pin610_2 s⟩
  · exact fun s => ⟨_,pin610_3 s⟩

theorem pass214_4 (q : Key) (hq : q ∈ block214_4) : Pass q := by
  simp only [block214_4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split609
  · exact split610

theorem pin611_0 : ∀ s : Fin 7, test q611 (pinned q611 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin611_1 : ∀ s : Fin 7, test q611 (pinned q611 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin611_2 : ∀ s : Fin 7, test q611 (pinned q611 [3,2,3,0,1,0,1]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin611_3 : ∀ s : Fin 7, test q611 (pinned q611 [2,2,2,0,2,0,2]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split611 : Pass q611 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q611).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,2,3,0,1,0,1] ∨ t = [2,2,2,0,2,0,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,2,3,0,1,0,1] ∨ ns = [2,2,2,0,2,0,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin611_0 s⟩
  · exact fun s => ⟨_,pin611_1 s⟩
  · exact fun s => ⟨_,pin611_2 s⟩
  · exact fun s => ⟨_,pin611_3 s⟩
theorem pin612_0 : ∀ s : Fin 7, test q612 (pinned q612 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin612_1 : ∀ s : Fin 7, test q612 (pinned q612 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin612_2 : ∀ s : Fin 7, test q612 (pinned q612 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin612_3 : ∀ s : Fin 7, test q612 (pinned q612 [2,2,2,1,3,1,3]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split612 : Pass q612 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q612).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin612_0 s⟩
  · exact fun s => ⟨_,pin612_1 s⟩
  · exact fun s => ⟨_,pin612_2 s⟩
  · exact fun s => ⟨_,pin612_3 s⟩

theorem pass214_5 (q : Key) (hq : q ∈ block214_5) : Pass q := by
  simp only [block214_5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split611
  · exact split612

theorem pin613_0 : ∀ s : Fin 7, test q613 (pinned q613 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin613_1 : ∀ s : Fin 7, test q613 (pinned q613 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin613_2 : ∀ s : Fin 7, test q613 (pinned q613 [3,1,2,0,1,1,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin613_3 : ∀ s : Fin 7, test q613 (pinned q613 [2,1,1,0,2,1,3]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split613 : Pass q613 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q613).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,1,0,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,1,0,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin613_0 s⟩
  · exact fun s => ⟨_,pin613_1 s⟩
  · exact fun s => ⟨_,pin613_2 s⟩
  · exact fun s => ⟨_,pin613_3 s⟩
theorem pin614_0 : ∀ s : Fin 7, test q614 (pinned q614 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin614_1 : ∀ s : Fin 7, test q614 (pinned q614 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin614_2 : ∀ s : Fin 7, test q614 (pinned q614 [3,1,2,1,2,0,1]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin614_3 : ∀ s : Fin 7, test q614 (pinned q614 [2,1,1,1,3,0,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split614 : Pass q614 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q614).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,1,2,1,2,0,1] ∨ t = [2,1,1,1,3,0,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,1,2,1,2,0,1] ∨ ns = [2,1,1,1,3,0,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin614_0 s⟩
  · exact fun s => ⟨_,pin614_1 s⟩
  · exact fun s => ⟨_,pin614_2 s⟩
  · exact fun s => ⟨_,pin614_3 s⟩

theorem pass214_6 (q : Key) (hq : q ∈ block214_6) : Pass q := by
  simp only [block214_6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split613
  · exact split614

#check roots602
#check roots603
#check roots604
#check roots605
#check roots606
#check roots607
#check pin608_0
#check pin608_1
#check pin608_2
#check pin608_3
#check split608
#check pass214_3
#check pin609_0
#check pin609_1
#check pin609_2
#check pin609_3
#check split609
#check pin610_0
#check pin610_1
#check pin610_2
#check pin610_3
#check split610
#check pass214_4
#check pin611_0
#check pin611_1
#check pin611_2
#check pin611_3
#check split611
#check pin612_0
#check pin612_1
#check pin612_2
#check pin612_3
#check split612
#check pass214_5
#check pin613_0
#check pin613_1
#check pin613_2
#check pin613_3
#check split613
#check pin614_0
#check pin614_1
#check pin614_2
#check pin614_3
#check split614
#check pass214_6
#print axioms roots602
#print axioms roots603
#print axioms roots604
#print axioms roots605
#print axioms roots606
#print axioms roots607
#print axioms pin608_0
#print axioms pin608_1
#print axioms pin608_2
#print axioms pin608_3
#print axioms split608
#print axioms pass214_3
#print axioms pin609_0
#print axioms pin609_1
#print axioms pin609_2
#print axioms pin609_3
#print axioms split609
#print axioms pin610_0
#print axioms pin610_1
#print axioms pin610_2
#print axioms pin610_3
#print axioms split610
#print axioms pass214_4
#print axioms pin611_0
#print axioms pin611_1
#print axioms pin611_2
#print axioms pin611_3
#print axioms split611
#print axioms pin612_0
#print axioms pin612_1
#print axioms pin612_2
#print axioms pin612_3
#print axioms split612
#print axioms pass214_5
#print axioms pin613_0
#print axioms pin613_1
#print axioms pin613_2
#print axioms pin613_3
#print axioms split613
#print axioms pin614_0
#print axioms pin614_1
#print axioms pin614_2
#print axioms pin614_3
#print axioms split614
#print axioms pass214_6

end Binary73.F2E4
