import Binary73.F2Roots105
import Binary73.F2Keys124_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin97_0 : ∀ s : Fin 7, test q97 (pinned q97 [3,1,2,1,2,2,3]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin97_1 : ∀ s : Fin 7, test q97 (pinned q97 [2,1,1,1,1,2,2]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split97 : Pass q97 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q97).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin97_0 s⟩
  · exact fun s => ⟨_,pin97_1 s⟩
theorem pin98_0 : ∀ s : Fin 7, test q98 (pinned q98 [3,1,2,2,3,1,2]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin98_1 : ∀ s : Fin 7, test q98 (pinned q98 [2,1,1,2,2,1,1]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ue 1 14,Route.ee 3 14,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split98 : Pass q98 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q98).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin98_0 s⟩
  · exact fun s => ⟨_,pin98_1 s⟩
theorem pin99_0 : ∀ s : Fin 7, test q99 (pinned q99 [3,2,3,1,2,1,2]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin99_1 : ∀ s : Fin 7, test q99 (pinned q99 [2,2,2,1,1,1,1]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split99 : Pass q99 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q99).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin99_0 s⟩
  · exact fun s => ⟨_,pin99_1 s⟩
theorem pin100_0 : ∀ s : Fin 7, test q100 (pinned q100 [3,2,3,2,3,2,3]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin100_1 : ∀ s : Fin 7, test q100 (pinned q100 [2,2,2,2,2,2,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split100 : Pass q100 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q100).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin100_0 s⟩
  · exact fun s => ⟨_,pin100_1 s⟩
theorem pin101_0 : ∀ s : Fin 7, test q101 (pinned q101 [3,1,2,1,2,2,3]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin101_1 : ∀ s : Fin 7, test q101 (pinned q101 [2,1,1,1,1,2,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split101 : Pass q101 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q101).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin101_0 s⟩
  · exact fun s => ⟨_,pin101_1 s⟩

theorem pass124_3 (q : Key) (hq : q ∈ block124_3) : Pass q := by
  simp only [block124_3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split97
  · exact split98
  · exact split99
  · exact split100
  · exact split101

theorem pin102_0 : ∀ s : Fin 7, test q102 (pinned q102 [3,1,2,2,3,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin102_1 : ∀ s : Fin 7, test q102 (pinned q102 [2,1,1,2,2,1,1]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split102 : Pass q102 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q102).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin102_0 s⟩
  · exact fun s => ⟨_,pin102_1 s⟩
theorem pin103_0 : ∀ s : Fin 7, test q103 (pinned q103 [3,2,3,1,2,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin103_1 : ∀ s : Fin 7, test q103 (pinned q103 [2,2,2,1,1,1,1]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split103 : Pass q103 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q103).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin103_0 s⟩
  · exact fun s => ⟨_,pin103_1 s⟩
theorem pin104_0 : ∀ s : Fin 7, test q104 (pinned q104 [3,2,3,2,3,2,3]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin104_1 : ∀ s : Fin 7, test q104 (pinned q104 [2,2,2,2,2,2,2]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split104 : Pass q104 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q104).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin104_0 s⟩
  · exact fun s => ⟨_,pin104_1 s⟩
theorem pin105_0 : ∀ s : Fin 7, test q105 (pinned q105 [3,1,2,1,2,2,3]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin105_1 : ∀ s : Fin 7, test q105 (pinned q105 [2,1,1,1,1,2,2]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split105 : Pass q105 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q105).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin105_0 s⟩
  · exact fun s => ⟨_,pin105_1 s⟩
theorem pin106_0 : ∀ s : Fin 7, test q106 (pinned q106 [3,1,2,2,3,1,2]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin106_1 : ∀ s : Fin 7, test q106 (pinned q106 [2,1,1,2,2,1,1]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split106 : Pass q106 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q106).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin106_0 s⟩
  · exact fun s => ⟨_,pin106_1 s⟩

theorem pass124_4 (q : Key) (hq : q ∈ block124_4) : Pass q := by
  simp only [block124_4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split102
  · exact split103
  · exact split104
  · exact split105
  · exact split106

theorem pin107_0 : ∀ s : Fin 7, test q107 (pinned q107 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin107_1 : ∀ s : Fin 7, test q107 (pinned q107 [2,2,2,1,1,1,1]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split107 : Pass q107 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q107).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin107_0 s⟩
  · exact fun s => ⟨_,pin107_1 s⟩
theorem pin108_0 : ∀ s : Fin 7, test q108 (pinned q108 [3,2,3,2,3,2,3]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin108_1 : ∀ s : Fin 7, test q108 (pinned q108 [2,2,2,2,2,2,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split108 : Pass q108 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q108).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin108_0 s⟩
  · exact fun s => ⟨_,pin108_1 s⟩
theorem pin109_0 : ∀ s : Fin 7, test q109 (pinned q109 [3,1,2,1,2,2,3]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin109_1 : ∀ s : Fin 7, test q109 (pinned q109 [2,1,1,1,1,2,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split109 : Pass q109 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q109).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin109_0 s⟩
  · exact fun s => ⟨_,pin109_1 s⟩
theorem pin110_0 : ∀ s : Fin 7, test q110 (pinned q110 [3,1,2,2,3,1,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin110_1 : ∀ s : Fin 7, test q110 (pinned q110 [2,1,1,2,2,1,1]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split110 : Pass q110 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q110).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin110_0 s⟩
  · exact fun s => ⟨_,pin110_1 s⟩
theorem pin111_0 : ∀ s : Fin 7, test q111 (pinned q111 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin111_1 : ∀ s : Fin 7, test q111 (pinned q111 [2,2,2,1,1,1,1]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split111 : Pass q111 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q111).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin111_0 s⟩
  · exact fun s => ⟨_,pin111_1 s⟩

theorem pass124_5 (q : Key) (hq : q ∈ block124_5) : Pass q := by
  simp only [block124_5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split107
  · exact split108
  · exact split109
  · exact split110
  · exact split111

#check pin97_0
#check pin97_1
#check split97
#check pin98_0
#check pin98_1
#check split98
#check pin99_0
#check pin99_1
#check split99
#check pin100_0
#check pin100_1
#check split100
#check pin101_0
#check pin101_1
#check split101
#check pass124_3
#check pin102_0
#check pin102_1
#check split102
#check pin103_0
#check pin103_1
#check split103
#check pin104_0
#check pin104_1
#check split104
#check pin105_0
#check pin105_1
#check split105
#check pin106_0
#check pin106_1
#check split106
#check pass124_4
#check pin107_0
#check pin107_1
#check split107
#check pin108_0
#check pin108_1
#check split108
#check pin109_0
#check pin109_1
#check split109
#check pin110_0
#check pin110_1
#check split110
#check pin111_0
#check pin111_1
#check split111
#check pass124_5
#print axioms pin97_0
#print axioms pin97_1
#print axioms split97
#print axioms pin98_0
#print axioms pin98_1
#print axioms split98
#print axioms pin99_0
#print axioms pin99_1
#print axioms split99
#print axioms pin100_0
#print axioms pin100_1
#print axioms split100
#print axioms pin101_0
#print axioms pin101_1
#print axioms split101
#print axioms pass124_3
#print axioms pin102_0
#print axioms pin102_1
#print axioms split102
#print axioms pin103_0
#print axioms pin103_1
#print axioms split103
#print axioms pin104_0
#print axioms pin104_1
#print axioms split104
#print axioms pin105_0
#print axioms pin105_1
#print axioms split105
#print axioms pin106_0
#print axioms pin106_1
#print axioms split106
#print axioms pass124_4
#print axioms pin107_0
#print axioms pin107_1
#print axioms split107
#print axioms pin108_0
#print axioms pin108_1
#print axioms split108
#print axioms pin109_0
#print axioms pin109_1
#print axioms split109
#print axioms pin110_0
#print axioms pin110_1
#print axioms split110
#print axioms pin111_0
#print axioms pin111_1
#print axioms split111
#print axioms pass124_5

end Binary73.F2E4
