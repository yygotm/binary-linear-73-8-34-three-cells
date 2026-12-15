import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots223 : ∀ s : Fin 7, test q223 (boxFor q223) s
    ((![Route.ee 6 11,Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots224 : ∀ s : Fin 7, test q224 (boxFor q224) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots225 : ∀ s : Fin 7, test q225 (boxFor q225) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty226 : boxFor q226 4 = [] := by decide +kernel
theorem empty227 : boxFor q227 4 = [] := by decide +kernel
theorem roots228 : ∀ s : Fin 7, test q228 (boxFor q228) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots229 : ∀ s : Fin 7, test q229 (boxFor q229) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots230 : ∀ s : Fin 7, test q230 (boxFor q230) s
    ((![Route.ue 13 7,Route.ee 7 10,Route.ee 7 10,Route.ee 9 10,Route.ee 7 10,Route.ue 13 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots231 : ∀ s : Fin 7, test q231 (boxFor q231) s
    ((![Route.ue 13 7,Route.ee 7 10,Route.ee 7 10,Route.ee 9 10,Route.ee 7 10,Route.ue 13 7,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots232 : ∀ s : Fin 7, test q232 (boxFor q232) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_11 (q : Key) (hq : q ∈ block125_11) : Pass q := by
  simp only [block125_11,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots223 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots224 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots225 s⟩))
  · exact Or.inl empty226
  · exact Or.inl empty227
  · exact Or.inr (Or.inl (fun s => ⟨_,roots228 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots229 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots230 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots231 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots232 s⟩))

theorem roots233 : ∀ s : Fin 7, test q233 (boxFor q233) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty234 : boxFor q234 4 = [] := by decide +kernel
theorem empty235 : boxFor q235 4 = [] := by decide +kernel
theorem roots236 : ∀ s : Fin 7, test q236 (boxFor q236) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots237 : ∀ s : Fin 7, test q237 (boxFor q237) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots238 : ∀ s : Fin 7, test q238 (boxFor q238) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots239 : ∀ s : Fin 7, test q239 (boxFor q239) s
    ((![Route.ee 7 10,Route.ee 7 10,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin240_0 : ∀ s : Fin 7, test q240 (pinned q240 [3,1,2,2,3,1,2]) s
    ((![Route.ue 1 15,Route.ee 2 15,Route.fromE 15,Route.uf 2,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin240_1 : ∀ s : Fin 7, test q240 (pinned q240 [2,1,3,2,2,1,3]) s
    ((![Route.ue 1 15,Route.ee 2 15,Route.fromE 15,Route.uf 2,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split240 : Pass q240 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q240).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin240_0 s⟩
  · exact fun s => ⟨_,pin240_1 s⟩
theorem empty241 : boxFor q241 4 = [] := by decide +kernel

theorem pass125_12 (q : Key) (hq : q ∈ block125_12) : Pass q := by
  simp only [block125_12,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots233 s⟩))
  · exact Or.inl empty234
  · exact Or.inl empty235
  · exact Or.inr (Or.inl (fun s => ⟨_,roots236 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots237 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots238 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots239 s⟩))
  · exact split240
  · exact Or.inl empty241

theorem pin242_0 : ∀ s : Fin 7, test q242 (pinned q242 [3,1,2,2,3,1,2]) s
    ((![Route.ue 1 15,Route.ee 2 15,Route.fromE 15,Route.uf 2,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin242_1 : ∀ s : Fin 7, test q242 (pinned q242 [2,1,1,2,2,1,1]) s
    ((![Route.ue 1 15,Route.ee 2 15,Route.fromE 15,Route.uf 2,Route.ee 2 15,Route.ue 1 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split242 : Pass q242 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q242).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin242_0 s⟩
  · exact fun s => ⟨_,pin242_1 s⟩
theorem empty243 : boxFor q243 4 = [] := by decide +kernel
theorem roots244 : ∀ s : Fin 7, test q244 (boxFor q244) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots245 : ∀ s : Fin 7, test q245 (boxFor q245) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.fromE 2,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots246 : ∀ s : Fin 7, test q246 (boxFor q246) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots247 : ∀ s : Fin 7, test q247 (boxFor q247) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.fromE 2,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots248 : ∀ s : Fin 7, test q248 (boxFor q248) s
    ((![Route.ue 13 15,Route.ee 2 15,Route.fromE 15,Route.fe 8 15,Route.ee 2 15,Route.ue 13 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty249 : boxFor q249 4 = [] := by decide +kernel
theorem roots250 : ∀ s : Fin 7, test q250 (boxFor q250) s
    ((![Route.ue 13 15,Route.ee 2 15,Route.fromE 15,Route.fe 8 15,Route.ee 2 15,Route.ue 13 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_13 (q : Key) (hq : q ∈ block125_13) : Pass q := by
  simp only [block125_13,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact split242
  · exact Or.inl empty243
  · exact Or.inr (Or.inl (fun s => ⟨_,roots244 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots245 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots246 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots247 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots248 s⟩))
  · exact Or.inl empty249
  · exact Or.inr (Or.inl (fun s => ⟨_,roots250 s⟩))

#check roots223
#check roots224
#check roots225
#check empty226
#check empty227
#check roots228
#check roots229
#check roots230
#check roots231
#check roots232
#check pass125_11
#check roots233
#check empty234
#check empty235
#check roots236
#check roots237
#check roots238
#check roots239
#check pin240_0
#check pin240_1
#check split240
#check empty241
#check pass125_12
#check pin242_0
#check pin242_1
#check split242
#check empty243
#check roots244
#check roots245
#check roots246
#check roots247
#check roots248
#check empty249
#check roots250
#check pass125_13
#print axioms roots223
#print axioms roots224
#print axioms roots225
#print axioms empty226
#print axioms empty227
#print axioms roots228
#print axioms roots229
#print axioms roots230
#print axioms roots231
#print axioms roots232
#print axioms pass125_11
#print axioms roots233
#print axioms empty234
#print axioms empty235
#print axioms roots236
#print axioms roots237
#print axioms roots238
#print axioms roots239
#print axioms pin240_0
#print axioms pin240_1
#print axioms split240
#print axioms empty241
#print axioms pass125_12
#print axioms pin242_0
#print axioms pin242_1
#print axioms split242
#print axioms empty243
#print axioms roots244
#print axioms roots245
#print axioms roots246
#print axioms roots247
#print axioms roots248
#print axioms empty249
#print axioms roots250
#print axioms pass125_13

end Binary73.F2E4
