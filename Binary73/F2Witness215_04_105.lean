import Binary73.F2Roots105
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin873_0 : ∀ s : Fin 7, test q873 (pinned q873 [3,1,2,1,2,2,3]) s
    ((![Route.ue 1 14,Route.ee 13 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ue 3 13,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin873_1 : ∀ s : Fin 7, test q873 (pinned q873 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split873 : Pass q873 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q873).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin873_0 s⟩
  · exact fun s => ⟨_,pin873_1 s⟩
theorem pin874_0 : ∀ s : Fin 7, test q874 (pinned q874 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin874_1 : ∀ s : Fin 7, test q874 (pinned q874 [2,1,1,2,2,1,1]) s
    ((![Route.ue 1 14,Route.ee 13 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ue 3 13,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split874 : Pass q874 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q874).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin874_0 s⟩
  · exact fun s => ⟨_,pin874_1 s⟩
theorem pin875_0 : ∀ s : Fin 7, test q875 (pinned q875 [3,2,3,1,2,1,2]) s
    ((![Route.ue 1 14,Route.ee 13 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ue 3 13,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin875_1 : ∀ s : Fin 7, test q875 (pinned q875 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split875 : Pass q875 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q875).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin875_0 s⟩
  · exact fun s => ⟨_,pin875_1 s⟩
theorem roots876 : ∀ s : Fin 7, test q876 (boxFor q876) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots877 : ∀ s : Fin 7, test q877 (boxFor q877) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty878 : boxFor q878 4 = [] := by decide +kernel
theorem empty879 : boxFor q879 4 = [] := by decide +kernel

theorem pass215_12 (q : Key) (hq : q ∈ block215_12) : Pass q := by
  simp only [block215_12,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split873
  · exact split874
  · exact split875
  · exact Or.inr (Or.inl (fun s => ⟨_,roots876 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots877 s⟩))
  · exact Or.inl empty878
  · exact Or.inl empty879

theorem roots880 : ∀ s : Fin 7, test q880 (boxFor q880) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots881 : ∀ s : Fin 7, test q881 (boxFor q881) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty882 : boxFor q882 4 = [] := by decide +kernel
theorem empty883 : boxFor q883 4 = [] := by decide +kernel
theorem empty884 : boxFor q884 4 = [] := by decide +kernel
theorem empty885 : boxFor q885 4 = [] := by decide +kernel
theorem empty886 : boxFor q886 4 = [] := by decide +kernel
theorem empty887 : boxFor q887 4 = [] := by decide +kernel
theorem empty888 : boxFor q888 4 = [] := by decide +kernel
theorem empty889 : boxFor q889 4 = [] := by decide +kernel

theorem pass215_13 (q : Key) (hq : q ∈ block215_13) : Pass q := by
  simp only [block215_13,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots880 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots881 s⟩))
  · exact Or.inl empty882
  · exact Or.inl empty883
  · exact Or.inl empty884
  · exact Or.inl empty885
  · exact Or.inl empty886
  · exact Or.inl empty887
  · exact Or.inl empty888
  · exact Or.inl empty889

theorem empty890 : boxFor q890 4 = [] := by decide +kernel
theorem empty891 : boxFor q891 4 = [] := by decide +kernel
theorem pin892_0 : ∀ s : Fin 7, test q892 (pinned q892 [3,2,3,2,3,2,3]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin892_1 : ∀ s : Fin 7, test q892 (pinned q892 [2,2,2,2,2,2,2]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin892_2 : ∀ s : Fin 7, test q892 (pinned q892 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ue 3 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin892_3 : ∀ s : Fin 7, test q892 (pinned q892 [2,1,3,2,2,1,3]) s
    ((![Route.ue 1 6,Route.fromE 6,Route.ee 6 11,Route.ue 1 6,Route.ue 1 6,Route.ue 1 6,Route.ue 1 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem split892 : Pass q892 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q892).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2] ∨ t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] ∨ ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin892_0 s⟩
  · exact fun s => ⟨_,pin892_1 s⟩
  · exact fun s => ⟨_,pin892_2 s⟩
  · exact fun s => ⟨_,pin892_3 s⟩
theorem pin893_0 : ∀ s : Fin 7, test q893 (pinned q893 [3,1,2,1,2,2,3]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin893_1 : ∀ s : Fin 7, test q893 (pinned q893 [2,1,1,1,1,2,2]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin893_2 : ∀ s : Fin 7, test q893 (pinned q893 [3,0,1,1,2,1,2]) s
    ((![Route.ue 3 5,Route.fromE 5,Route.ue 3 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5,Route.ue 1 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin893_3 : ∀ s : Fin 7, test q893 (pinned q893 [2,0,2,1,1,1,3]) s
    ((![Route.ue 1 6,Route.fromE 6,Route.ee 6 11,Route.ue 1 6,Route.ue 1 6,Route.ue 1 6,Route.ue 1 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem split893 : Pass q893 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q893).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2] ∨ t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] ∨ ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,pin893_0 s⟩
  · exact fun s => ⟨_,pin893_1 s⟩
  · exact fun s => ⟨_,pin893_2 s⟩
  · exact fun s => ⟨_,pin893_3 s⟩

theorem pass215_14 (q : Key) (hq : q ∈ block215_14) : Pass q := by
  simp only [block215_14,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact Or.inl empty890
  · exact Or.inl empty891
  · exact split892
  · exact split893

#check pin873_0
#check pin873_1
#check split873
#check pin874_0
#check pin874_1
#check split874
#check pin875_0
#check pin875_1
#check split875
#check roots876
#check roots877
#check empty878
#check empty879
#check pass215_12
#check roots880
#check roots881
#check empty882
#check empty883
#check empty884
#check empty885
#check empty886
#check empty887
#check empty888
#check empty889
#check pass215_13
#check empty890
#check empty891
#check pin892_0
#check pin892_1
#check pin892_2
#check pin892_3
#check split892
#check pin893_0
#check pin893_1
#check pin893_2
#check pin893_3
#check split893
#check pass215_14
#print axioms pin873_0
#print axioms pin873_1
#print axioms split873
#print axioms pin874_0
#print axioms pin874_1
#print axioms split874
#print axioms pin875_0
#print axioms pin875_1
#print axioms split875
#print axioms roots876
#print axioms roots877
#print axioms empty878
#print axioms empty879
#print axioms pass215_12
#print axioms roots880
#print axioms roots881
#print axioms empty882
#print axioms empty883
#print axioms empty884
#print axioms empty885
#print axioms empty886
#print axioms empty887
#print axioms empty888
#print axioms empty889
#print axioms pass215_13
#print axioms empty890
#print axioms empty891
#print axioms pin892_0
#print axioms pin892_1
#print axioms pin892_2
#print axioms pin892_3
#print axioms split892
#print axioms pin893_0
#print axioms pin893_1
#print axioms pin893_2
#print axioms pin893_3
#print axioms split893
#print axioms pass215_14

end Binary73.F2E4
