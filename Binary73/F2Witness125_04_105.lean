import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem empty251 : boxFor q251 4 = [] := by decide +kernel
theorem roots252 : ∀ s : Fin 7, test q252 (boxFor q252) s
    ((![Route.ue 13 15,Route.fe 4 15,Route.fromE 15,Route.fe 8 15,Route.fe 8 15,Route.ue 13 15,Route.ue 13 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin253_0 : ∀ s : Fin 7, test q253 (pinned q253 [3,1,2,1,2,2,3]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin253_1 : ∀ s : Fin 7, test q253 (pinned q253 [2,1,1,1,1,2,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split253 : Pass q253 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q253).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin253_0 s⟩
  · exact fun s => ⟨_,pin253_1 s⟩
theorem roots254 : ∀ s : Fin 7, test q254 (boxFor q254) s
    ((![Route.ue 13 15,Route.fe 4 15,Route.fromE 15,Route.fe 8 15,Route.fe 8 15,Route.ue 13 15,Route.ue 13 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin255_0 : ∀ s : Fin 7, test q255 (pinned q255 [3,2,3,1,2,1,2]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin255_1 : ∀ s : Fin 7, test q255 (pinned q255 [2,2,2,1,1,1,1]) s
    ((![Route.ee 2 15,Route.ee 2 15,Route.fromE 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15,Route.ee 2 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem split255 : Pass q255 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q255).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin255_0 s⟩
  · exact fun s => ⟨_,pin255_1 s⟩
theorem pin256_0 : ∀ s : Fin 7, test q256 (pinned q256 [3,2,3,1,2,1,2]) s
    ((![Route.ue 1 14,Route.ee 3 14,Route.fromE 14,Route.ue 1 14,Route.ee 3 14,Route.uf 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin256_1 : ∀ s : Fin 7, test q256 (pinned q256 [2,2,2,1,3,1,3]) s
    ((![Route.ue 1 14,Route.ee 3 14,Route.fromE 14,Route.ue 1 14,Route.ee 3 14,Route.uf 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split256 : Pass q256 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q256).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,3,1,3])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,3,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin256_0 s⟩
  · exact fun s => ⟨_,pin256_1 s⟩
theorem empty257 : boxFor q257 4 = [] := by decide +kernel

theorem pass125_14 (q : Key) (hq : q ∈ block125_14) : Pass q := by
  simp only [block125_14,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty251
  · exact Or.inr (Or.inl (fun s => ⟨_,roots252 s⟩))
  · exact split253
  · exact Or.inr (Or.inl (fun s => ⟨_,roots254 s⟩))
  · exact split255
  · exact split256
  · exact Or.inl empty257

theorem empty258 : boxFor q258 4 = [] := by decide +kernel
theorem pin259_0 : ∀ s : Fin 7, test q259 (pinned q259 [3,2,3,1,2,1,2]) s
    ((![Route.ue 1 14,Route.ee 3 14,Route.fromE 14,Route.ue 1 14,Route.ee 3 14,Route.uf 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin259_1 : ∀ s : Fin 7, test q259 (pinned q259 [2,2,2,1,1,1,1]) s
    ((![Route.ue 1 14,Route.ee 3 14,Route.fromE 14,Route.ue 1 14,Route.ee 3 14,Route.uf 3,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split259 : Pass q259 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q259).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin259_0 s⟩
  · exact fun s => ⟨_,pin259_1 s⟩
theorem roots260 : ∀ s : Fin 7, test q260 (boxFor q260) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots261 : ∀ s : Fin 7, test q261 (boxFor q261) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.fromE 3,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots262 : ∀ s : Fin 7, test q262 (boxFor q262) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.fromE 3,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots263 : ∀ s : Fin 7, test q263 (boxFor q263) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots264 : ∀ s : Fin 7, test q264 (boxFor q264) s
    ((![Route.fe 4 14,Route.ee 3 14,Route.fromE 14,Route.ee 13 14,Route.ee 3 14,Route.fe 4 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty265 : boxFor q265 4 = [] := by decide +kernel
theorem empty266 : boxFor q266 4 = [] := by decide +kernel

theorem pass125_15 (q : Key) (hq : q ∈ block125_15) : Pass q := by
  simp only [block125_15,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty258
  · exact split259
  · exact Or.inr (Or.inl (fun s => ⟨_,roots260 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots261 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots262 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots263 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots264 s⟩))
  · exact Or.inl empty265
  · exact Or.inl empty266

theorem roots267 : ∀ s : Fin 7, test q267 (boxFor q267) s
    ((![Route.fe 4 14,Route.ee 3 14,Route.fromE 14,Route.ee 13 14,Route.ee 3 14,Route.fe 4 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots268 : ∀ s : Fin 7, test q268 (boxFor q268) s
    ((![Route.fe 4 14,Route.ee 13 14,Route.fromE 14,Route.ee 13 14,Route.ee 13 14,Route.fe 4 14,Route.fe 4 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin269_0 : ∀ s : Fin 7, test q269 (pinned q269 [3,1,2,1,2,2,3]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin269_1 : ∀ s : Fin 7, test q269 (pinned q269 [2,1,1,1,1,2,2]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split269 : Pass q269 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q269).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin269_0 s⟩
  · exact fun s => ⟨_,pin269_1 s⟩
theorem pin270_0 : ∀ s : Fin 7, test q270 (pinned q270 [3,1,2,2,3,1,2]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin270_1 : ∀ s : Fin 7, test q270 (pinned q270 [2,1,1,2,2,1,1]) s
    ((![Route.ee 3 14,Route.ee 3 14,Route.fromE 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14,Route.ee 3 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem split270 : Pass q270 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q270).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin270_0 s⟩
  · exact fun s => ⟨_,pin270_1 s⟩
theorem roots271 : ∀ s : Fin 7, test q271 (boxFor q271) s
    ((![Route.fe 4 14,Route.ee 13 14,Route.fromE 14,Route.ee 13 14,Route.ee 13 14,Route.fe 4 14,Route.fe 4 14] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots272 : ∀ s : Fin 7, test q272 (boxFor q272) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots273 : ∀ s : Fin 7, test q273 (boxFor q273) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty274 : boxFor q274 4 = [] := by decide +kernel

theorem pass125_16 (q : Key) (hq : q ∈ block125_16) : Pass q := by
  simp only [block125_16,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots267 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots268 s⟩))
  · exact split269
  · exact split270
  · exact Or.inr (Or.inl (fun s => ⟨_,roots271 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots272 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots273 s⟩))
  · exact Or.inl empty274

#check empty251
#check roots252
#check pin253_0
#check pin253_1
#check split253
#check roots254
#check pin255_0
#check pin255_1
#check split255
#check pin256_0
#check pin256_1
#check split256
#check empty257
#check pass125_14
#check empty258
#check pin259_0
#check pin259_1
#check split259
#check roots260
#check roots261
#check roots262
#check roots263
#check roots264
#check empty265
#check empty266
#check pass125_15
#check roots267
#check roots268
#check pin269_0
#check pin269_1
#check split269
#check pin270_0
#check pin270_1
#check split270
#check roots271
#check roots272
#check roots273
#check empty274
#check pass125_16
#print axioms empty251
#print axioms roots252
#print axioms pin253_0
#print axioms pin253_1
#print axioms split253
#print axioms roots254
#print axioms pin255_0
#print axioms pin255_1
#print axioms split255
#print axioms pin256_0
#print axioms pin256_1
#print axioms split256
#print axioms empty257
#print axioms pass125_14
#print axioms empty258
#print axioms pin259_0
#print axioms pin259_1
#print axioms split259
#print axioms roots260
#print axioms roots261
#print axioms roots262
#print axioms roots263
#print axioms roots264
#print axioms empty265
#print axioms empty266
#print axioms pass125_15
#print axioms roots267
#print axioms roots268
#print axioms pin269_0
#print axioms pin269_1
#print axioms split269
#print axioms pin270_0
#print axioms pin270_1
#print axioms split270
#print axioms roots271
#print axioms roots272
#print axioms roots273
#print axioms empty274
#print axioms pass125_16

end Binary73.F2E4
