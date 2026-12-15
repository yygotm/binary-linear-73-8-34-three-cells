import Binary73.F2Roots105
import Binary73.F2Keys124_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin158_0 : ∀ s : Fin 7, test q158 (pinned q158 [3,1,2,2,3,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin158_1 : ∀ s : Fin 7, test q158 (pinned q158 [2,1,1,2,2,1,1]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split158 : Pass q158 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q158).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin158_0 s⟩
  · exact fun s => ⟨_,pin158_1 s⟩
theorem pin159_0 : ∀ s : Fin 7, test q159 (pinned q159 [3,2,3,1,2,1,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin159_1 : ∀ s : Fin 7, test q159 (pinned q159 [2,2,2,1,1,1,1]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split159 : Pass q159 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q159).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin159_0 s⟩
  · exact fun s => ⟨_,pin159_1 s⟩
theorem pin160_0 : ∀ s : Fin 7, test q160 (pinned q160 [3,2,3,2,3,2,3]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin160_1 : ∀ s : Fin 7, test q160 (pinned q160 [2,2,2,2,2,2,2]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split160 : Pass q160 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q160).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin160_0 s⟩
  · exact fun s => ⟨_,pin160_1 s⟩
theorem pin161_0 : ∀ s : Fin 7, test q161 (pinned q161 [3,1,2,1,2,2,3]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin161_1 : ∀ s : Fin 7, test q161 (pinned q161 [2,1,1,1,1,2,2]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split161 : Pass q161 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q161).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin161_0 s⟩
  · exact fun s => ⟨_,pin161_1 s⟩
theorem pin162_0 : ∀ s : Fin 7, test q162 (pinned q162 [3,1,2,2,3,1,2]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin162_1 : ∀ s : Fin 7, test q162 (pinned q162 [2,1,1,2,2,1,1]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split162 : Pass q162 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q162).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin162_0 s⟩
  · exact fun s => ⟨_,pin162_1 s⟩

theorem pass124_12 (q : Key) (hq : q ∈ block124_12) : Pass q := by
  simp only [block124_12,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split158
  · exact split159
  · exact split160
  · exact split161
  · exact split162

theorem pin163_0 : ∀ s : Fin 7, test q163 (pinned q163 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin163_1 : ∀ s : Fin 7, test q163 (pinned q163 [2,2,2,1,1,1,1]) s
    ((![Route.ee 2 15,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.ee 2 15,Route.fromE 2,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split163 : Pass q163 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q163).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin163_0 s⟩
  · exact fun s => ⟨_,pin163_1 s⟩
theorem pin164_0 : ∀ s : Fin 7, test q164 (pinned q164 [3,2,3,2,3,2,3]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin164_1 : ∀ s : Fin 7, test q164 (pinned q164 [2,2,2,2,2,2,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split164 : Pass q164 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q164).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin164_0 s⟩
  · exact fun s => ⟨_,pin164_1 s⟩
theorem pin165_0 : ∀ s : Fin 7, test q165 (pinned q165 [3,1,2,1,2,2,3]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin165_1 : ∀ s : Fin 7, test q165 (pinned q165 [2,1,1,1,1,2,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split165 : Pass q165 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q165).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin165_0 s⟩
  · exact fun s => ⟨_,pin165_1 s⟩
theorem pin166_0 : ∀ s : Fin 7, test q166 (pinned q166 [3,1,2,2,3,1,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin166_1 : ∀ s : Fin 7, test q166 (pinned q166 [2,1,1,2,2,1,1]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split166 : Pass q166 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q166).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin166_0 s⟩
  · exact fun s => ⟨_,pin166_1 s⟩
theorem pin167_0 : ∀ s : Fin 7, test q167 (pinned q167 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin167_1 : ∀ s : Fin 7, test q167 (pinned q167 [2,2,2,1,1,1,1]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split167 : Pass q167 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q167).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin167_0 s⟩
  · exact fun s => ⟨_,pin167_1 s⟩

theorem pass124_13 (q : Key) (hq : q ∈ block124_13) : Pass q := by
  simp only [block124_13,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split163
  · exact split164
  · exact split165
  · exact split166
  · exact split167

theorem pin168_0 : ∀ s : Fin 7, test q168 (pinned q168 [3,2,3,2,3,2,3]) s
    ((![Route.ee 7 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ee 7 10,Route.fromE 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin168_1 : ∀ s : Fin 7, test q168 (pinned q168 [2,2,2,2,2,2,2]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split168 : Pass q168 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q168).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin168_0 s⟩
  · exact fun s => ⟨_,pin168_1 s⟩
theorem pin169_0 : ∀ s : Fin 7, test q169 (pinned q169 [3,1,2,1,2,2,3]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin169_1 : ∀ s : Fin 7, test q169 (pinned q169 [2,1,1,1,1,2,2]) s
    ((![Route.ee 7 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ee 7 10,Route.fromE 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split169 : Pass q169 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q169).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin169_0 s⟩
  · exact fun s => ⟨_,pin169_1 s⟩
theorem pin170_0 : ∀ s : Fin 7, test q170 (pinned q170 [3,1,2,2,3,1,2]) s
    ((![Route.ee 7 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ee 7 10,Route.fromE 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin170_1 : ∀ s : Fin 7, test q170 (pinned q170 [2,1,1,2,2,1,1]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split170 : Pass q170 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q170).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin170_0 s⟩
  · exact fun s => ⟨_,pin170_1 s⟩
theorem pin171_0 : ∀ s : Fin 7, test q171 (pinned q171 [3,2,3,1,2,1,2]) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin171_1 : ∀ s : Fin 7, test q171 (pinned q171 [2,2,2,1,1,1,1]) s
    ((![Route.ee 7 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ee 7 10,Route.fromE 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split171 : Pass q171 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q171).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin171_0 s⟩
  · exact fun s => ⟨_,pin171_1 s⟩
theorem roots172 : ∀ s : Fin 7, test q172 (boxFor q172) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots173 : ∀ s : Fin 7, test q173 (boxFor q173) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass124_14 (q : Key) (hq : q ∈ block124_14) : Pass q := by
  simp only [block124_14,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact split168
  · exact split169
  · exact split170
  · exact split171
  · exact Or.inr (Or.inl (fun s => ⟨_,roots172 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots173 s⟩))

#check pin158_0
#check pin158_1
#check split158
#check pin159_0
#check pin159_1
#check split159
#check pin160_0
#check pin160_1
#check split160
#check pin161_0
#check pin161_1
#check split161
#check pin162_0
#check pin162_1
#check split162
#check pass124_12
#check pin163_0
#check pin163_1
#check split163
#check pin164_0
#check pin164_1
#check split164
#check pin165_0
#check pin165_1
#check split165
#check pin166_0
#check pin166_1
#check split166
#check pin167_0
#check pin167_1
#check split167
#check pass124_13
#check pin168_0
#check pin168_1
#check split168
#check pin169_0
#check pin169_1
#check split169
#check pin170_0
#check pin170_1
#check split170
#check pin171_0
#check pin171_1
#check split171
#check roots172
#check roots173
#check pass124_14
#print axioms pin158_0
#print axioms pin158_1
#print axioms split158
#print axioms pin159_0
#print axioms pin159_1
#print axioms split159
#print axioms pin160_0
#print axioms pin160_1
#print axioms split160
#print axioms pin161_0
#print axioms pin161_1
#print axioms split161
#print axioms pin162_0
#print axioms pin162_1
#print axioms split162
#print axioms pass124_12
#print axioms pin163_0
#print axioms pin163_1
#print axioms split163
#print axioms pin164_0
#print axioms pin164_1
#print axioms split164
#print axioms pin165_0
#print axioms pin165_1
#print axioms split165
#print axioms pin166_0
#print axioms pin166_1
#print axioms split166
#print axioms pin167_0
#print axioms pin167_1
#print axioms split167
#print axioms pass124_13
#print axioms pin168_0
#print axioms pin168_1
#print axioms split168
#print axioms pin169_0
#print axioms pin169_1
#print axioms split169
#print axioms pin170_0
#print axioms pin170_1
#print axioms split170
#print axioms pin171_0
#print axioms pin171_1
#print axioms split171
#print axioms roots172
#print axioms roots173
#print axioms pass124_14

end Binary73.F2E4
