import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots738 : ∀ s : Fin 7, test q738 (boxFor q738) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots739 : ∀ s : Fin 7, test q739 (boxFor q739) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots740 : ∀ s : Fin 7, test q740 (boxFor q740) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots741 : ∀ s : Fin 7, test q741 (boxFor q741) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots742 : ∀ s : Fin 7, test q742 (boxFor q742) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots743 : ∀ s : Fin 7, test q743 (boxFor q743) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots744 : ∀ s : Fin 7, test q744 (boxFor q744) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots745 : ∀ s : Fin 7, test q745 (boxFor q745) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots746 : ∀ s : Fin 7, test q746 (boxFor q746) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots747 : ∀ s : Fin 7, test q747 (boxFor q747) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass214_22 (q : Key) (hq : q ∈ block214_22) : Pass q := by
  simp only [block214_22,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots738 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots739 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots740 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots741 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots742 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots743 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots744 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots745 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots746 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots747 s⟩))

theorem roots748 : ∀ s : Fin 7, test q748 (boxFor q748) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots749 : ∀ s : Fin 7, test q749 (boxFor q749) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots750 : ∀ s : Fin 7, test q750 (boxFor q750) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots751 : ∀ s : Fin 7, test q751 (boxFor q751) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots752 : ∀ s : Fin 7, test q752 (boxFor q752) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots753 : ∀ s : Fin 7, test q753 (boxFor q753) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin754_0 : ∀ s : Fin 7, test q754 (pinned q754 [3,2,3,2,3,2,3]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin754_1 : ∀ s : Fin 7, test q754 (pinned q754 [2,2,2,2,2,2,2]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin754_2 : ∀ s : Fin 7, test q754 (pinned q754 [3,1,2,1,2,2,3]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin754_3 : ∀ s : Fin 7, test q754 (pinned q754 [2,1,3,1,3,2,2]) s
    ((![Route.ee 5 14,Route.ee 3 14,Route.fromE 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split754 : Pass q754 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q754).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin754_0 s⟩
  · exact fun s => ⟨_,pin754_1 s⟩
  · exact fun s => ⟨_,pin754_2 s⟩
  · exact fun s => ⟨_,pin754_3 s⟩

theorem pass214_23 (q : Key) (hq : q ∈ block214_23) : Pass q := by
  simp only [block214_23,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots748 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots749 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots750 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots751 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots752 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots753 s⟩))
  · exact split754

theorem roots755 : ∀ s : Fin 7, test q755 (boxFor q755) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin756_0 : ∀ s : Fin 7, test q756 (pinned q756 [3,1,2,2,3,1,2]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin756_1 : ∀ s : Fin 7, test q756 (pinned q756 [2,1,1,2,2,1,1]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin756_2 : ∀ s : Fin 7, test q756 (pinned q756 [3,0,1,1,2,1,2]) s
    ((![Route.ee 5 14,Route.ee 3 14,Route.fromE 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin756_3 : ∀ s : Fin 7, test q756 (pinned q756 [2,0,2,1,3,1,1]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split756 : Pass q756 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q756).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,3,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,3,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin756_0 s⟩
  · exact fun s => ⟨_,pin756_1 s⟩
  · exact fun s => ⟨_,pin756_2 s⟩
  · exact fun s => ⟨_,pin756_3 s⟩
theorem roots757 : ∀ s : Fin 7, test q757 (boxFor q757) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin758_0 : ∀ s : Fin 7, test q758 (pinned q758 [3,2,3,2,3,2,3]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin758_1 : ∀ s : Fin 7, test q758 (pinned q758 [2,2,2,2,2,2,2]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin758_2 : ∀ s : Fin 7, test q758 (pinned q758 [3,1,2,1,2,2,3]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin758_3 : ∀ s : Fin 7, test q758 (pinned q758 [2,1,3,1,3,2,2]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split758 : Pass q758 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q758).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin758_0 s⟩
  · exact fun s => ⟨_,pin758_1 s⟩
  · exact fun s => ⟨_,pin758_2 s⟩
  · exact fun s => ⟨_,pin758_3 s⟩

theorem pass214_24 (q : Key) (hq : q ∈ block214_24) : Pass q := by
  simp only [block214_24,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots755 s⟩))
  · exact split756
  · exact Or.inr (Or.inl (fun s => ⟨_,roots757 s⟩))
  · exact split758

#check roots738
#check roots739
#check roots740
#check roots741
#check roots742
#check roots743
#check roots744
#check roots745
#check roots746
#check roots747
#check pass214_22
#check roots748
#check roots749
#check roots750
#check roots751
#check roots752
#check roots753
#check pin754_0
#check pin754_1
#check pin754_2
#check pin754_3
#check split754
#check pass214_23
#check roots755
#check pin756_0
#check pin756_1
#check pin756_2
#check pin756_3
#check split756
#check roots757
#check pin758_0
#check pin758_1
#check pin758_2
#check pin758_3
#check split758
#check pass214_24
#print axioms roots738
#print axioms roots739
#print axioms roots740
#print axioms roots741
#print axioms roots742
#print axioms roots743
#print axioms roots744
#print axioms roots745
#print axioms roots746
#print axioms roots747
#print axioms pass214_22
#print axioms roots748
#print axioms roots749
#print axioms roots750
#print axioms roots751
#print axioms roots752
#print axioms roots753
#print axioms pin754_0
#print axioms pin754_1
#print axioms pin754_2
#print axioms pin754_3
#print axioms split754
#print axioms pass214_23
#print axioms roots755
#print axioms pin756_0
#print axioms pin756_1
#print axioms pin756_2
#print axioms pin756_3
#print axioms split756
#print axioms roots757
#print axioms pin758_0
#print axioms pin758_1
#print axioms pin758_2
#print axioms pin758_3
#print axioms split758
#print axioms pass214_24

end Binary73.F2E4
