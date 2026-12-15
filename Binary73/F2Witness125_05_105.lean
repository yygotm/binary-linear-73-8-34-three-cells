import Binary73.F2Roots105
import Binary73.F2Keys125_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem empty275 : boxFor q275 4 = [] := by decide +kernel
theorem roots276 : ∀ s : Fin 7, test q276 (boxFor q276) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots277 : ∀ s : Fin 7, test q277 (boxFor q277) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10,Route.ee 7 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty278 : boxFor q278 4 = [] := by decide +kernel
theorem empty279 : boxFor q279 4 = [] := by decide +kernel
theorem empty280 : boxFor q280 4 = [] := by decide +kernel
theorem empty281 : boxFor q281 4 = [] := by decide +kernel
theorem empty282 : boxFor q282 4 = [] := by decide +kernel
theorem empty283 : boxFor q283 4 = [] := by decide +kernel
theorem empty284 : boxFor q284 4 = [] := by decide +kernel

theorem pass125_17 (q : Key) (hq : q ∈ block125_17) : Pass q := by
  simp only [block125_17,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty275
  · exact Or.inr (Or.inl (fun s => ⟨_,roots276 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots277 s⟩))
  · exact Or.inl empty278
  · exact Or.inl empty279
  · exact Or.inl empty280
  · exact Or.inl empty281
  · exact Or.inl empty282
  · exact Or.inl empty283
  · exact Or.inl empty284

theorem empty285 : boxFor q285 4 = [] := by decide +kernel
theorem empty286 : boxFor q286 4 = [] := by decide +kernel
theorem empty287 : boxFor q287 4 = [] := by decide +kernel
theorem roots288 : ∀ s : Fin 7, test q288 (boxFor q288) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots289 : ∀ s : Fin 7, test q289 (boxFor q289) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots290 : ∀ s : Fin 7, test q290 (boxFor q290) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots291 : ∀ s : Fin 7, test q291 (boxFor q291) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots292 : ∀ s : Fin 7, test q292 (boxFor q292) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots293 : ∀ s : Fin 7, test q293 (boxFor q293) s
    ((![Route.fromE 11,Route.fromE 6,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots294 : ∀ s : Fin 7, test q294 (boxFor q294) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass125_18 (q : Key) (hq : q ∈ block125_18) : Pass q := by
  simp only [block125_18,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty285
  · exact Or.inl empty286
  · exact Or.inl empty287
  · exact Or.inr (Or.inl (fun s => ⟨_,roots288 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots289 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots290 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots291 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots292 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots293 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots294 s⟩))

theorem roots295 : ∀ s : Fin 7, test q295 (boxFor q295) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots296 : ∀ s : Fin 7, test q296 (boxFor q296) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots297 : ∀ s : Fin 7, test q297 (boxFor q297) s
    ((![Route.fromE 11,Route.fromE 6,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots298 : ∀ s : Fin 7, test q298 (boxFor q298) s
    ((![Route.fromE 11,Route.fromE 6,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots299 : ∀ s : Fin 7, test q299 (boxFor q299) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots300 : ∀ s : Fin 7, test q300 (boxFor q300) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots301 : ∀ s : Fin 7, test q301 (boxFor q301) s
    ((![Route.ee 6 11,Route.fromE 6,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11,Route.ee 6 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots302 : ∀ s : Fin 7, test q302 (boxFor q302) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots303 : ∀ s : Fin 7, test q303 (boxFor q303) s
    ((![Route.fromE 11,Route.fromE 6,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty304 : boxFor q304 4 = [] := by decide +kernel

theorem pass125_19 (q : Key) (hq : q ∈ block125_19) : Pass q := by
  simp only [block125_19,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots295 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots296 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots297 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots298 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots299 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots300 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots301 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots302 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots303 s⟩))
  · exact Or.inl empty304

#check empty275
#check roots276
#check roots277
#check empty278
#check empty279
#check empty280
#check empty281
#check empty282
#check empty283
#check empty284
#check pass125_17
#check empty285
#check empty286
#check empty287
#check roots288
#check roots289
#check roots290
#check roots291
#check roots292
#check roots293
#check roots294
#check pass125_18
#check roots295
#check roots296
#check roots297
#check roots298
#check roots299
#check roots300
#check roots301
#check roots302
#check roots303
#check empty304
#check pass125_19
#print axioms empty275
#print axioms roots276
#print axioms roots277
#print axioms empty278
#print axioms empty279
#print axioms empty280
#print axioms empty281
#print axioms empty282
#print axioms empty283
#print axioms empty284
#print axioms pass125_17
#print axioms empty285
#print axioms empty286
#print axioms empty287
#print axioms roots288
#print axioms roots289
#print axioms roots290
#print axioms roots291
#print axioms roots292
#print axioms roots293
#print axioms roots294
#print axioms pass125_18
#print axioms roots295
#print axioms roots296
#print axioms roots297
#print axioms roots298
#print axioms roots299
#print axioms roots300
#print axioms roots301
#print axioms roots302
#print axioms roots303
#print axioms empty304
#print axioms pass125_19

end Binary73.F2E4
