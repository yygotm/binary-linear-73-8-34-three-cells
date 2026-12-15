import Binary73.F2Roots105
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin858_0 : ∀ s : Fin 7, test q858 (pinned q858 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin858_1 : ∀ s : Fin 7, test q858 (pinned q858 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split858 : Pass q858 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q858).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin858_0 s⟩
  · exact fun s => ⟨_,pin858_1 s⟩
theorem pin859_0 : ∀ s : Fin 7, test q859 (pinned q859 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin859_1 : ∀ s : Fin 7, test q859 (pinned q859 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split859 : Pass q859 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q859).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin859_0 s⟩
  · exact fun s => ⟨_,pin859_1 s⟩
theorem pin860_0 : ∀ s : Fin 7, test q860 (pinned q860 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin860_1 : ∀ s : Fin 7, test q860 (pinned q860 [2,1,3,2,2,1,3]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split860 : Pass q860 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q860).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin860_0 s⟩
  · exact fun s => ⟨_,pin860_1 s⟩
theorem pin861_0 : ∀ s : Fin 7, test q861 (pinned q861 [3,0,1,1,2,1,2]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin861_1 : ∀ s : Fin 7, test q861 (pinned q861 [2,0,2,1,1,1,3]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split861 : Pass q861 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q861).all fun t =>
      decide (t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin861_0 s⟩
  · exact fun s => ⟨_,pin861_1 s⟩
theorem pin862_0 : ∀ s : Fin 7, test q862 (pinned q862 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin862_1 : ∀ s : Fin 7, test q862 (pinned q862 [2,1,1,2,2,1,1]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split862 : Pass q862 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q862).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin862_0 s⟩
  · exact fun s => ⟨_,pin862_1 s⟩

theorem pass215_9 (q : Key) (hq : q ∈ block215_9) : Pass q := by
  simp only [block215_9,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split858
  · exact split859
  · exact split860
  · exact split861
  · exact split862

theorem pin863_0 : ∀ s : Fin 7, test q863 (pinned q863 [3,2,3,1,2,1,2]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin863_1 : ∀ s : Fin 7, test q863 (pinned q863 [2,2,2,1,1,1,1]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split863 : Pass q863 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q863).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin863_0 s⟩
  · exact fun s => ⟨_,pin863_1 s⟩
theorem pin864_0 : ∀ s : Fin 7, test q864 (pinned q864 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin864_1 : ∀ s : Fin 7, test q864 (pinned q864 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split864 : Pass q864 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q864).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin864_0 s⟩
  · exact fun s => ⟨_,pin864_1 s⟩
theorem pin865_0 : ∀ s : Fin 7, test q865 (pinned q865 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin865_1 : ∀ s : Fin 7, test q865 (pinned q865 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split865 : Pass q865 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q865).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin865_0 s⟩
  · exact fun s => ⟨_,pin865_1 s⟩
theorem pin866_0 : ∀ s : Fin 7, test q866 (pinned q866 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin866_1 : ∀ s : Fin 7, test q866 (pinned q866 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split866 : Pass q866 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q866).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin866_0 s⟩
  · exact fun s => ⟨_,pin866_1 s⟩
theorem pin867_0 : ∀ s : Fin 7, test q867 (pinned q867 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin867_1 : ∀ s : Fin 7, test q867 (pinned q867 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split867 : Pass q867 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q867).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin867_0 s⟩
  · exact fun s => ⟨_,pin867_1 s⟩

theorem pass215_10 (q : Key) (hq : q ∈ block215_10) : Pass q := by
  simp only [block215_10,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split863
  · exact split864
  · exact split865
  · exact split866
  · exact split867

theorem pin868_0 : ∀ s : Fin 7, test q868 (pinned q868 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 13,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin868_1 : ∀ s : Fin 7, test q868 (pinned q868 [2,2,2,2,2,2,2]) s
    ((![Route.ue 1 14,Route.ee 13 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 3 14,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split868 : Pass q868 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q868).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin868_0 s⟩
  · exact fun s => ⟨_,pin868_1 s⟩
theorem pin869_0 : ∀ s : Fin 7, test q869 (pinned q869 [3,1,2,1,2,2,3]) s
    ((![Route.ue 1 14,Route.ee 13 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 3 14,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin869_1 : ∀ s : Fin 7, test q869 (pinned q869 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 13,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split869 : Pass q869 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q869).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin869_0 s⟩
  · exact fun s => ⟨_,pin869_1 s⟩
theorem pin870_0 : ∀ s : Fin 7, test q870 (pinned q870 [3,1,2,2,3,1,2]) s
    ((![Route.ue 1 14,Route.ee 13 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 3 14,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin870_1 : ∀ s : Fin 7, test q870 (pinned q870 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 13,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split870 : Pass q870 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q870).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin870_0 s⟩
  · exact fun s => ⟨_,pin870_1 s⟩
theorem pin871_0 : ∀ s : Fin 7, test q871 (pinned q871 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 14,Route.fromE 14,Route.fromE 13,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.fromE 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin871_1 : ∀ s : Fin 7, test q871 (pinned q871 [2,2,2,1,1,1,1]) s
    ((![Route.ue 1 14,Route.ee 13 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ee 3 14,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split871 : Pass q871 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q871).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin871_0 s⟩
  · exact fun s => ⟨_,pin871_1 s⟩
theorem pin872_0 : ∀ s : Fin 7, test q872 (pinned q872 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin872_1 : ∀ s : Fin 7, test q872 (pinned q872 [2,2,2,2,2,2,2]) s
    ((![Route.ue 1 14,Route.ee 13 14,Route.fromE 13,Route.ee 13 14,Route.ee 13 14,Route.ue 3 13,Route.ue 3 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem split872 : Pass q872 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q872).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin872_0 s⟩
  · exact fun s => ⟨_,pin872_1 s⟩

theorem pass215_11 (q : Key) (hq : q ∈ block215_11) : Pass q := by
  simp only [block215_11,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split868
  · exact split869
  · exact split870
  · exact split871
  · exact split872

#check pin858_0
#check pin858_1
#check split858
#check pin859_0
#check pin859_1
#check split859
#check pin860_0
#check pin860_1
#check split860
#check pin861_0
#check pin861_1
#check split861
#check pin862_0
#check pin862_1
#check split862
#check pass215_9
#check pin863_0
#check pin863_1
#check split863
#check pin864_0
#check pin864_1
#check split864
#check pin865_0
#check pin865_1
#check split865
#check pin866_0
#check pin866_1
#check split866
#check pin867_0
#check pin867_1
#check split867
#check pass215_10
#check pin868_0
#check pin868_1
#check split868
#check pin869_0
#check pin869_1
#check split869
#check pin870_0
#check pin870_1
#check split870
#check pin871_0
#check pin871_1
#check split871
#check pin872_0
#check pin872_1
#check split872
#check pass215_11
#print axioms pin858_0
#print axioms pin858_1
#print axioms split858
#print axioms pin859_0
#print axioms pin859_1
#print axioms split859
#print axioms pin860_0
#print axioms pin860_1
#print axioms split860
#print axioms pin861_0
#print axioms pin861_1
#print axioms split861
#print axioms pin862_0
#print axioms pin862_1
#print axioms split862
#print axioms pass215_9
#print axioms pin863_0
#print axioms pin863_1
#print axioms split863
#print axioms pin864_0
#print axioms pin864_1
#print axioms split864
#print axioms pin865_0
#print axioms pin865_1
#print axioms split865
#print axioms pin866_0
#print axioms pin866_1
#print axioms split866
#print axioms pin867_0
#print axioms pin867_1
#print axioms split867
#print axioms pass215_10
#print axioms pin868_0
#print axioms pin868_1
#print axioms split868
#print axioms pin869_0
#print axioms pin869_1
#print axioms split869
#print axioms pin870_0
#print axioms pin870_1
#print axioms split870
#print axioms pin871_0
#print axioms pin871_1
#print axioms split871
#print axioms pin872_0
#print axioms pin872_1
#print axioms split872
#print axioms pass215_11

end Binary73.F2E4
