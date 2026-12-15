import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysE117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots288 : ∀ s : Fin 7, Binary73.F1E5.test q288 (Binary73.F2E2.boxFor q288) s
    ((![(0,8),(0,7),(0,7),(0,7),(0,8),(0,7),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots289 : ∀ s : Fin 7, Binary73.F1E5.test q289 (Binary73.F2E2.boxFor q289) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots290 : ∀ s : Fin 7, Binary73.F1E5.test q290 (Binary73.F2E2.boxFor q290) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots291 : ∀ s : Fin 7, Binary73.F1E5.test q291 (Binary73.F2E2.boxFor q291) s
    ((![(0,8),(0,7),(0,7),(0,7),(0,8),(0,7),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots292 : ∀ s : Fin 7, Binary73.F1E5.test q292 (Binary73.F2E2.boxFor q292) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots293 : ∀ s : Fin 7, Binary73.F1E5.test q293 (Binary73.F2E2.boxFor q293) s
    ((![(0,8),(0,7),(0,7),(0,7),(0,8),(0,7),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots294 : ∀ s : Fin 7, Binary73.F1E5.test q294 (Binary73.F2E2.boxFor q294) s
    ((![(0,8),(0,7),(0,7),(0,7),(0,8),(0,7),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots295 : ∀ s : Fin 7, Binary73.F1E5.test q295 (Binary73.F2E2.boxFor q295) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots296 : ∀ s : Fin 7, Binary73.F1E5.test q296 (Binary73.F2E2.boxFor q296) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots297 : ∀ s : Fin 7, Binary73.F1E5.test q297 (Binary73.F2E2.boxFor q297) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots298 : ∀ s : Fin 7, Binary73.F1E5.test q298 (Binary73.F2E2.boxFor q298) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots299 : ∀ s : Fin 7, Binary73.F1E5.test q299 (Binary73.F2E2.boxFor q299) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass24 (q : Binary73.F2E2.Key) (hq : q ∈ block24) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block24,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots288 s⟩
  · exact fun s => ⟨_,roots289 s⟩
  · exact fun s => ⟨_,roots290 s⟩
  · exact fun s => ⟨_,roots291 s⟩
  · exact fun s => ⟨_,roots292 s⟩
  · exact fun s => ⟨_,roots293 s⟩
  · exact fun s => ⟨_,roots294 s⟩
  · exact fun s => ⟨_,roots295 s⟩
  · exact fun s => ⟨_,roots296 s⟩
  · exact fun s => ⟨_,roots297 s⟩
  · exact fun s => ⟨_,roots298 s⟩
  · exact fun s => ⟨_,roots299 s⟩

#check Binary73.F1E6.roots288
#check Binary73.F1E6.roots289
#check Binary73.F1E6.roots290
#check Binary73.F1E6.roots291
#check Binary73.F1E6.roots292
#check Binary73.F1E6.roots293
#check Binary73.F1E6.roots294
#check Binary73.F1E6.roots295
#check Binary73.F1E6.roots296
#check Binary73.F1E6.roots297
#check Binary73.F1E6.roots298
#check Binary73.F1E6.roots299
#check Binary73.F1E6.pass24

#print axioms Binary73.F1E6.roots288
#print axioms Binary73.F1E6.roots289
#print axioms Binary73.F1E6.roots290
#print axioms Binary73.F1E6.roots291
#print axioms Binary73.F1E6.roots292
#print axioms Binary73.F1E6.roots293
#print axioms Binary73.F1E6.roots294
#print axioms Binary73.F1E6.roots295
#print axioms Binary73.F1E6.roots296
#print axioms Binary73.F1E6.roots297
#print axioms Binary73.F1E6.roots298
#print axioms Binary73.F1E6.roots299
#print axioms Binary73.F1E6.pass24

end Binary73.F1E6
