import Binary73.F2Roots105
import Binary73.F2Keys124_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots134 : ∀ s : Fin 7, test q134 (boxFor q134) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots135 : ∀ s : Fin 7, test q135 (boxFor q135) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots136 : ∀ s : Fin 7, test q136 (boxFor q136) s
    ((![Route.ue 1 14,Route.fromE 14,Route.uf 0,Route.ue 1 14,Route.ee 3 14,Route.ue 1 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots137 : ∀ s : Fin 7, test q137 (boxFor q137) s
    ((![Route.uf 0,Route.ee 3 14,Route.uf 0,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots138 : ∀ s : Fin 7, test q138 (boxFor q138) s
    ((![Route.ue 1 14,Route.fromE 14,Route.uf 0,Route.ue 1 14,Route.ee 3 14,Route.ue 1 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots139 : ∀ s : Fin 7, test q139 (boxFor q139) s
    ((![Route.uf 0,Route.ee 3 14,Route.uf 0,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots140 : ∀ s : Fin 7, test q140 (boxFor q140) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots141 : ∀ s : Fin 7, test q141 (boxFor q141) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots142 : ∀ s : Fin 7, test q142 (boxFor q142) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots143 : ∀ s : Fin 7, test q143 (boxFor q143) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass124_9 (q : Key) (hq : q ∈ block124_9) : Pass q := by
  simp only [block124_9,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots134 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots135 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots136 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots137 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots138 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots139 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots140 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots141 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots142 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots143 s⟩))

theorem roots144 : ∀ s : Fin 7, test q144 (boxFor q144) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots145 : ∀ s : Fin 7, test q145 (boxFor q145) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots146 : ∀ s : Fin 7, test q146 (boxFor q146) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots147 : ∀ s : Fin 7, test q147 (boxFor q147) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots148 : ∀ s : Fin 7, test q148 (boxFor q148) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots149 : ∀ s : Fin 7, test q149 (boxFor q149) s
    ((![Route.ee 6 11,Route.fromE 11,Route.ee 6 11,Route.fromE 11,Route.ee 6 11,Route.fromE 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots150 : ∀ s : Fin 7, test q150 (boxFor q150) s
    ((![Route.ee 6 11,Route.fromE 11,Route.ee 6 11,Route.fromE 11,Route.ee 6 11,Route.fromE 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots151 : ∀ s : Fin 7, test q151 (boxFor q151) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin152_0 : ∀ s : Fin 7, test q152 (pinned q152 [3,2,3,2,3,2,3]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ue 1 14,Route.ee 3 14,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin152_1 : ∀ s : Fin 7, test q152 (pinned q152 [2,2,2,2,2,2,2]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split152 : Pass q152 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q152).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin152_0 s⟩
  · exact fun s => ⟨_,pin152_1 s⟩

theorem pass124_10 (q : Key) (hq : q ∈ block124_10) : Pass q := by
  simp only [block124_10,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots144 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots145 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots146 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots147 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots148 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots149 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots150 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots151 s⟩))
  · exact split152

theorem pin153_0 : ∀ s : Fin 7, test q153 (pinned q153 [3,1,2,1,2,2,3]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin153_1 : ∀ s : Fin 7, test q153 (pinned q153 [2,1,1,1,1,2,2]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split153 : Pass q153 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q153).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin153_0 s⟩
  · exact fun s => ⟨_,pin153_1 s⟩
theorem pin154_0 : ∀ s : Fin 7, test q154 (pinned q154 [3,1,2,2,3,1,2]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin154_1 : ∀ s : Fin 7, test q154 (pinned q154 [2,1,1,2,2,1,1]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split154 : Pass q154 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q154).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin154_0 s⟩
  · exact fun s => ⟨_,pin154_1 s⟩
theorem pin155_0 : ∀ s : Fin 7, test q155 (pinned q155 [3,2,3,1,2,1,2]) s
    ((![Route.ee 3 14,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.ee 3 14,Route.fromE 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin155_1 : ∀ s : Fin 7, test q155 (pinned q155 [2,2,2,1,1,1,1]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ue 1 14,Route.ee 3 14,Route.ue 1 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split155 : Pass q155 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q155).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin155_0 s⟩
  · exact fun s => ⟨_,pin155_1 s⟩
theorem pin156_0 : ∀ s : Fin 7, test q156 (pinned q156 [3,2,3,2,3,2,3]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin156_1 : ∀ s : Fin 7, test q156 (pinned q156 [2,2,2,2,2,2,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split156 : Pass q156 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q156).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin156_0 s⟩
  · exact fun s => ⟨_,pin156_1 s⟩
theorem pin157_0 : ∀ s : Fin 7, test q157 (pinned q157 [3,1,2,1,2,2,3]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin157_1 : ∀ s : Fin 7, test q157 (pinned q157 [2,1,1,1,1,2,2]) s
    ((![Route.ee 3 14,Route.fromE 14,Route.fromE 14,Route.fromE 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split157 : Pass q157 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q157).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin157_0 s⟩
  · exact fun s => ⟨_,pin157_1 s⟩

theorem pass124_11 (q : Key) (hq : q ∈ block124_11) : Pass q := by
  simp only [block124_11,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split153
  · exact split154
  · exact split155
  · exact split156
  · exact split157

#check roots134
#check roots135
#check roots136
#check roots137
#check roots138
#check roots139
#check roots140
#check roots141
#check roots142
#check roots143
#check pass124_9
#check roots144
#check roots145
#check roots146
#check roots147
#check roots148
#check roots149
#check roots150
#check roots151
#check pin152_0
#check pin152_1
#check split152
#check pass124_10
#check pin153_0
#check pin153_1
#check split153
#check pin154_0
#check pin154_1
#check split154
#check pin155_0
#check pin155_1
#check split155
#check pin156_0
#check pin156_1
#check split156
#check pin157_0
#check pin157_1
#check split157
#check pass124_11
#print axioms roots134
#print axioms roots135
#print axioms roots136
#print axioms roots137
#print axioms roots138
#print axioms roots139
#print axioms roots140
#print axioms roots141
#print axioms roots142
#print axioms roots143
#print axioms pass124_9
#print axioms roots144
#print axioms roots145
#print axioms roots146
#print axioms roots147
#print axioms roots148
#print axioms roots149
#print axioms roots150
#print axioms roots151
#print axioms pin152_0
#print axioms pin152_1
#print axioms split152
#print axioms pass124_10
#print axioms pin153_0
#print axioms pin153_1
#print axioms split153
#print axioms pin154_0
#print axioms pin154_1
#print axioms split154
#print axioms pin155_0
#print axioms pin155_1
#print axioms split155
#print axioms pin156_0
#print axioms pin156_1
#print axioms split156
#print axioms pin157_0
#print axioms pin157_1
#print axioms split157
#print axioms pass124_11

end Binary73.F2E4
