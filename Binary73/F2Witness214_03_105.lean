import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots630 : ∀ s : Fin 7, test q630 (boxFor q630) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots631 : ∀ s : Fin 7, test q631 (boxFor q631) s
    ((![Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots632 : ∀ s : Fin 7, test q632 (boxFor q632) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots633 : ∀ s : Fin 7, test q633 (boxFor q633) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots634 : ∀ s : Fin 7, test q634 (boxFor q634) s
    ((![Route.ee 2 9,Route.fromE 2,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots635 : ∀ s : Fin 7, test q635 (boxFor q635) s
    ((![Route.ee 2 9,Route.fromE 2,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin636_0 : ∀ s : Fin 7, test q636 (pinned q636 [3,2,3,2,3,2,3]) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin636_1 : ∀ s : Fin 7, test q636 (pinned q636 [2,2,2,2,2,2,2]) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split636 : Pass q636 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q636).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin636_0 s⟩
  · exact fun s => ⟨_,pin636_1 s⟩
theorem pin637_0 : ∀ s : Fin 7, test q637 (pinned q637 [3,1,2,1,2,2,3]) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin637_1 : ∀ s : Fin 7, test q637 (pinned q637 [2,1,1,1,1,2,2]) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split637 : Pass q637 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q637).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin637_0 s⟩
  · exact fun s => ⟨_,pin637_1 s⟩

theorem pass214_10 (q : Key) (hq : q ∈ block214_10) : Pass q := by
  simp only [block214_10,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots630 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots631 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots632 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots633 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots634 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots635 s⟩))
  · exact split636
  · exact split637

theorem pin638_0 : ∀ s : Fin 7, test q638 (pinned q638 [3,1,2,2,3,1,2]) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin638_1 : ∀ s : Fin 7, test q638 (pinned q638 [2,1,1,2,2,1,1]) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split638 : Pass q638 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q638).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin638_0 s⟩
  · exact fun s => ⟨_,pin638_1 s⟩
theorem pin639_0 : ∀ s : Fin 7, test q639 (pinned q639 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin639_1 : ∀ s : Fin 7, test q639 (pinned q639 [2,2,2,1,1,1,1]) s
    ((![Route.ee 2 9,Route.fromE 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9,Route.ee 2 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split639 : Pass q639 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q639).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin639_0 s⟩
  · exact fun s => ⟨_,pin639_1 s⟩
theorem pin640_0 : ∀ s : Fin 7, test q640 (pinned q640 [3,1,2,2,3,1,2]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 7 10,Route.ee 1 10,Route.ee 7 10,Route.ee 7 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin640_1 : ∀ s : Fin 7, test q640 (pinned q640 [2,1,3,2,2,1,3]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 7 10,Route.ee 1 10,Route.ee 7 10,Route.ee 7 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split640 : Pass q640 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q640).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin640_0 s⟩
  · exact fun s => ⟨_,pin640_1 s⟩
theorem pin641_0 : ∀ s : Fin 7, test q641 (pinned q641 [3,0,1,1,2,1,2]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 7 10,Route.ee 1 10,Route.ee 7 10,Route.ee 7 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin641_1 : ∀ s : Fin 7, test q641 (pinned q641 [2,0,2,1,1,1,3]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 7 10,Route.ee 1 10,Route.ee 7 10,Route.ee 7 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split641 : Pass q641 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q641).all fun t =>
      decide (t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin641_0 s⟩
  · exact fun s => ⟨_,pin641_1 s⟩
theorem pin642_0 : ∀ s : Fin 7, test q642 (pinned q642 [3,1,2,2,3,1,2]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 7 10,Route.ee 1 10,Route.ee 7 10,Route.ee 7 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin642_1 : ∀ s : Fin 7, test q642 (pinned q642 [2,1,1,2,2,1,1]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 7 10,Route.ee 1 10,Route.ee 7 10,Route.ee 7 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split642 : Pass q642 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q642).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin642_0 s⟩
  · exact fun s => ⟨_,pin642_1 s⟩

theorem pass214_11 (q : Key) (hq : q ∈ block214_11) : Pass q := by
  simp only [block214_11,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split638
  · exact split639
  · exact split640
  · exact split641
  · exact split642

theorem pin643_0 : ∀ s : Fin 7, test q643 (pinned q643 [3,2,3,1,2,1,2]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 7 10,Route.ee 1 10,Route.ee 7 10,Route.ee 7 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin643_1 : ∀ s : Fin 7, test q643 (pinned q643 [2,2,2,1,1,1,1]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 7 10,Route.ee 1 10,Route.ee 7 10,Route.ee 7 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split643 : Pass q643 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q643).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin643_0 s⟩
  · exact fun s => ⟨_,pin643_1 s⟩
theorem pin644_0 : ∀ s : Fin 7, test q644 (pinned q644 [3,2,3,2,3,2,3]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin644_1 : ∀ s : Fin 7, test q644 (pinned q644 [2,2,2,2,2,2,2]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split644 : Pass q644 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q644).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin644_0 s⟩
  · exact fun s => ⟨_,pin644_1 s⟩
theorem pin645_0 : ∀ s : Fin 7, test q645 (pinned q645 [3,1,2,1,2,2,3]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin645_1 : ∀ s : Fin 7, test q645 (pinned q645 [2,1,1,1,1,2,2]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split645 : Pass q645 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q645).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin645_0 s⟩
  · exact fun s => ⟨_,pin645_1 s⟩
theorem pin646_0 : ∀ s : Fin 7, test q646 (pinned q646 [3,1,2,2,3,1,2]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin646_1 : ∀ s : Fin 7, test q646 (pinned q646 [2,1,1,2,2,1,1]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split646 : Pass q646 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q646).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin646_0 s⟩
  · exact fun s => ⟨_,pin646_1 s⟩
theorem pin647_0 : ∀ s : Fin 7, test q647 (pinned q647 [3,2,3,1,2,1,2]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin647_1 : ∀ s : Fin 7, test q647 (pinned q647 [2,2,2,1,1,1,1]) s
    ((![Route.ee 1 10,Route.fromE 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split647 : Pass q647 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q647).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin647_0 s⟩
  · exact fun s => ⟨_,pin647_1 s⟩

theorem pass214_12 (q : Key) (hq : q ∈ block214_12) : Pass q := by
  simp only [block214_12,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split643
  · exact split644
  · exact split645
  · exact split646
  · exact split647

#check roots630
#check roots631
#check roots632
#check roots633
#check roots634
#check roots635
#check pin636_0
#check pin636_1
#check split636
#check pin637_0
#check pin637_1
#check split637
#check pass214_10
#check pin638_0
#check pin638_1
#check split638
#check pin639_0
#check pin639_1
#check split639
#check pin640_0
#check pin640_1
#check split640
#check pin641_0
#check pin641_1
#check split641
#check pin642_0
#check pin642_1
#check split642
#check pass214_11
#check pin643_0
#check pin643_1
#check split643
#check pin644_0
#check pin644_1
#check split644
#check pin645_0
#check pin645_1
#check split645
#check pin646_0
#check pin646_1
#check split646
#check pin647_0
#check pin647_1
#check split647
#check pass214_12
#print axioms roots630
#print axioms roots631
#print axioms roots632
#print axioms roots633
#print axioms roots634
#print axioms roots635
#print axioms pin636_0
#print axioms pin636_1
#print axioms split636
#print axioms pin637_0
#print axioms pin637_1
#print axioms split637
#print axioms pass214_10
#print axioms pin638_0
#print axioms pin638_1
#print axioms split638
#print axioms pin639_0
#print axioms pin639_1
#print axioms split639
#print axioms pin640_0
#print axioms pin640_1
#print axioms split640
#print axioms pin641_0
#print axioms pin641_1
#print axioms split641
#print axioms pin642_0
#print axioms pin642_1
#print axioms split642
#print axioms pass214_11
#print axioms pin643_0
#print axioms pin643_1
#print axioms split643
#print axioms pin644_0
#print axioms pin644_1
#print axioms split644
#print axioms pin645_0
#print axioms pin645_1
#print axioms split645
#print axioms pin646_0
#print axioms pin646_1
#print axioms split646
#print axioms pin647_0
#print axioms pin647_1
#print axioms split647
#print axioms pass214_12

end Binary73.F2E4
