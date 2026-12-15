import Binary73.F2Roots105
import Binary73.F2Keys124_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots174 : ∀ s : Fin 7, test q174 (boxFor q174) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots175 : ∀ s : Fin 7, test q175 (boxFor q175) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin176_0 : ∀ s : Fin 7, test q176 (pinned q176 [3,2,3,2,3,2,3]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin176_1 : ∀ s : Fin 7, test q176 (pinned q176 [2,2,2,2,2,2,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split176 : Pass q176 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q176).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin176_0 s⟩
  · exact fun s => ⟨_,pin176_1 s⟩
theorem pin177_0 : ∀ s : Fin 7, test q177 (pinned q177 [3,1,2,1,2,2,3]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin177_1 : ∀ s : Fin 7, test q177 (pinned q177 [2,1,1,1,1,2,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split177 : Pass q177 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q177).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin177_0 s⟩
  · exact fun s => ⟨_,pin177_1 s⟩
theorem pin178_0 : ∀ s : Fin 7, test q178 (pinned q178 [3,1,2,2,3,1,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin178_1 : ∀ s : Fin 7, test q178 (pinned q178 [2,1,1,2,2,1,1]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split178 : Pass q178 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q178).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin178_0 s⟩
  · exact fun s => ⟨_,pin178_1 s⟩
theorem pin179_0 : ∀ s : Fin 7, test q179 (pinned q179 [3,2,3,1,2,1,2]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin179_1 : ∀ s : Fin 7, test q179 (pinned q179 [2,2,2,1,1,1,1]) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem split179 : Pass q179 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q179).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin179_0 s⟩
  · exact fun s => ⟨_,pin179_1 s⟩

theorem pass124_15 (q : Key) (hq : q ∈ block124_15) : Pass q := by
  simp only [block124_15,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots174 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots175 s⟩))
  · exact split176
  · exact split177
  · exact split178
  · exact split179

theorem roots180 : ∀ s : Fin 7, test q180 (boxFor q180) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots181 : ∀ s : Fin 7, test q181 (boxFor q181) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots182 : ∀ s : Fin 7, test q182 (boxFor q182) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots183 : ∀ s : Fin 7, test q183 (boxFor q183) s
    ((![Route.ee 6 11,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.fromE 6,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots184 : ∀ s : Fin 7, test q184 (boxFor q184) s
    ((![Route.ee 5 14,Route.fromE 14,Route.ee 5 14,Route.ue 1 14,Route.ee 3 14,Route.ue 1 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots185 : ∀ s : Fin 7, test q185 (boxFor q185) s
    ((![Route.uf 0,Route.ee 3 14,Route.uf 0,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots186 : ∀ s : Fin 7, test q186 (boxFor q186) s
    ((![Route.uf 0,Route.ee 3 14,Route.uf 0,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots187 : ∀ s : Fin 7, test q187 (boxFor q187) s
    ((![Route.ee 5 14,Route.fromE 14,Route.ee 5 14,Route.ue 1 14,Route.ee 3 14,Route.ue 1 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots188 : ∀ s : Fin 7, test q188 (boxFor q188) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots189 : ∀ s : Fin 7, test q189 (boxFor q189) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass124_16 (q : Key) (hq : q ∈ block124_16) : Pass q := by
  simp only [block124_16,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots180 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots181 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots182 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots183 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots184 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots185 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots186 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots187 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots188 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots189 s⟩))

theorem roots190 : ∀ s : Fin 7, test q190 (boxFor q190) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots191 : ∀ s : Fin 7, test q191 (boxFor q191) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots192 : ∀ s : Fin 7, test q192 (boxFor q192) s
    ((![Route.ue 1 15,Route.fromE 15,Route.ue 1 15,Route.ue 1 15,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots193 : ∀ s : Fin 7, test q193 (boxFor q193) s
    ((![Route.ue 1 15,Route.fromE 15,Route.ue 1 15,Route.ue 1 15,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots194 : ∀ s : Fin 7, test q194 (boxFor q194) s
    ((![Route.ue 1 15,Route.fromE 15,Route.ue 1 15,Route.ue 1 15,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots195 : ∀ s : Fin 7, test q195 (boxFor q195) s
    ((![Route.ue 1 15,Route.fromE 15,Route.ue 1 15,Route.ue 1 15,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots196 : ∀ s : Fin 7, test q196 (boxFor q196) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots197 : ∀ s : Fin 7, test q197 (boxFor q197) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots198 : ∀ s : Fin 7, test q198 (boxFor q198) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots199 : ∀ s : Fin 7, test q199 (boxFor q199) s
    ((![Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass124_17 (q : Key) (hq : q ∈ block124_17) : Pass q := by
  simp only [block124_17,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots190 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots191 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots192 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots193 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots194 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots195 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots196 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots197 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots198 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots199 s⟩))

#check roots174
#check roots175
#check pin176_0
#check pin176_1
#check split176
#check pin177_0
#check pin177_1
#check split177
#check pin178_0
#check pin178_1
#check split178
#check pin179_0
#check pin179_1
#check split179
#check pass124_15
#check roots180
#check roots181
#check roots182
#check roots183
#check roots184
#check roots185
#check roots186
#check roots187
#check roots188
#check roots189
#check pass124_16
#check roots190
#check roots191
#check roots192
#check roots193
#check roots194
#check roots195
#check roots196
#check roots197
#check roots198
#check roots199
#check pass124_17
#print axioms roots174
#print axioms roots175
#print axioms pin176_0
#print axioms pin176_1
#print axioms split176
#print axioms pin177_0
#print axioms pin177_1
#print axioms split177
#print axioms pin178_0
#print axioms pin178_1
#print axioms split178
#print axioms pin179_0
#print axioms pin179_1
#print axioms split179
#print axioms pass124_15
#print axioms roots180
#print axioms roots181
#print axioms roots182
#print axioms roots183
#print axioms roots184
#print axioms roots185
#print axioms roots186
#print axioms roots187
#print axioms roots188
#print axioms roots189
#print axioms pass124_16
#print axioms roots190
#print axioms roots191
#print axioms roots192
#print axioms roots193
#print axioms roots194
#print axioms roots195
#print axioms roots196
#print axioms roots197
#print axioms roots198
#print axioms roots199
#print axioms pass124_17

end Binary73.F2E4
