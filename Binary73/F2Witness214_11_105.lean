import Binary73.F2Roots105
import Binary73.F2Keys214_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots812 : ∀ s : Fin 7, test q812 (boxFor q812) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots813 : ∀ s : Fin 7, test q813 (boxFor q813) s
    ((![Route.ee 6 13,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 13,Route.ee 6 13,Route.ee 6 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin814_0 : ∀ s : Fin 7, test q814 (pinned q814 [3,2,3,2,3,2,3]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin814_1 : ∀ s : Fin 7, test q814 (pinned q814 [2,2,2,2,2,2,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin814_2 : ∀ s : Fin 7, test q814 (pinned q814 [3,1,2,1,2,2,3]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin814_3 : ∀ s : Fin 7, test q814 (pinned q814 [2,1,3,1,3,2,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split814 : Pass q814 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q814).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,1,2,2,3] ∨ t = [2,1,3,1,3,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,3,1,3,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin814_0 s⟩
  · exact fun s => ⟨_,pin814_1 s⟩
  · exact fun s => ⟨_,pin814_2 s⟩
  · exact fun s => ⟨_,pin814_3 s⟩
theorem pin815_0 : ∀ s : Fin 7, test q815 (pinned q815 [3,2,3,1,2,1,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin815_1 : ∀ s : Fin 7, test q815 (pinned q815 [2,2,2,1,1,1,1]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin815_2 : ∀ s : Fin 7, test q815 (pinned q815 [3,1,2,0,1,1,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin815_3 : ∀ s : Fin 7, test q815 (pinned q815 [2,1,3,0,2,1,1]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split815 : Pass q815 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q815).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,1,2,0,1,1,2] ∨ t = [2,1,3,0,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,1,2,0,1,1,2] ∨ ns = [2,1,3,0,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin815_0 s⟩
  · exact fun s => ⟨_,pin815_1 s⟩
  · exact fun s => ⟨_,pin815_2 s⟩
  · exact fun s => ⟨_,pin815_3 s⟩

theorem pass214_35 (q : Key) (hq : q ∈ block214_35) : Pass q := by
  simp only [block214_35,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots812 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots813 s⟩))
  · exact split814
  · exact split815

theorem pin816_0 : ∀ s : Fin 7, test q816 (pinned q816 [3,2,3,2,3,2,3]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin816_1 : ∀ s : Fin 7, test q816 (pinned q816 [2,2,2,2,2,2,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin816_2 : ∀ s : Fin 7, test q816 (pinned q816 [3,1,2,2,3,1,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin816_3 : ∀ s : Fin 7, test q816 (pinned q816 [2,1,3,2,2,1,3]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split816 : Pass q816 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q816).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin816_0 s⟩
  · exact fun s => ⟨_,pin816_1 s⟩
  · exact fun s => ⟨_,pin816_2 s⟩
  · exact fun s => ⟨_,pin816_3 s⟩
theorem pin817_0 : ∀ s : Fin 7, test q817 (pinned q817 [3,2,3,1,2,1,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin817_1 : ∀ s : Fin 7, test q817 (pinned q817 [2,2,2,1,1,1,1]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin817_2 : ∀ s : Fin 7, test q817 (pinned q817 [3,1,2,1,2,0,1]) s
    ((![Route.ee 5 14,Route.ee 5 14,Route.ee 5 14,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin817_3 : ∀ s : Fin 7, test q817 (pinned q817 [2,1,3,1,1,0,2]) s
    ((![Route.ee 5 14,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ee 5 14,Route.ee 5 14,Route.ee 5 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split817 : Pass q817 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q817).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1] ∨ t = [3,1,2,1,2,0,1] ∨ t = [2,1,3,1,1,0,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] ∨ ns = [3,1,2,1,2,0,1] ∨ ns = [2,1,3,1,1,0,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin817_0 s⟩
  · exact fun s => ⟨_,pin817_1 s⟩
  · exact fun s => ⟨_,pin817_2 s⟩
  · exact fun s => ⟨_,pin817_3 s⟩

theorem pass214_36 (q : Key) (hq : q ∈ block214_36) : Pass q := by
  simp only [block214_36,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact split816
  · exact split817

#check roots812
#check roots813
#check pin814_0
#check pin814_1
#check pin814_2
#check pin814_3
#check split814
#check pin815_0
#check pin815_1
#check pin815_2
#check pin815_3
#check split815
#check pass214_35
#check pin816_0
#check pin816_1
#check pin816_2
#check pin816_3
#check split816
#check pin817_0
#check pin817_1
#check pin817_2
#check pin817_3
#check split817
#check pass214_36
#print axioms roots812
#print axioms roots813
#print axioms pin814_0
#print axioms pin814_1
#print axioms pin814_2
#print axioms pin814_3
#print axioms split814
#print axioms pin815_0
#print axioms pin815_1
#print axioms pin815_2
#print axioms pin815_3
#print axioms split815
#print axioms pass214_35
#print axioms pin816_0
#print axioms pin816_1
#print axioms pin816_2
#print axioms pin816_3
#print axioms split816
#print axioms pin817_0
#print axioms pin817_1
#print axioms pin817_2
#print axioms pin817_3
#print axioms split817
#print axioms pass214_36

end Binary73.F2E4
