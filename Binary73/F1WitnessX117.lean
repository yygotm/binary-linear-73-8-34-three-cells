import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysE117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots276 : ∀ s : Fin 7, Binary73.F1E5.test q276 (Binary73.F2E2.boxFor q276) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots277 : ∀ s : Fin 7, Binary73.F1E5.test q277 (Binary73.F2E2.boxFor q277) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots278 : ∀ s : Fin 7, Binary73.F1E5.test q278 (Binary73.F2E2.boxFor q278) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots279 : ∀ s : Fin 7, Binary73.F1E5.test q279 (Binary73.F2E2.boxFor q279) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots280 : ∀ s : Fin 7, Binary73.F1E5.test q280 (Binary73.F2E2.boxFor q280) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots281 : ∀ s : Fin 7, Binary73.F1E5.test q281 (Binary73.F2E2.boxFor q281) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots282 : ∀ s : Fin 7, Binary73.F1E5.test q282 (Binary73.F2E2.boxFor q282) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots283 : ∀ s : Fin 7, Binary73.F1E5.test q283 (Binary73.F2E2.boxFor q283) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots284 : ∀ s : Fin 7, Binary73.F1E5.test q284 (Binary73.F2E2.boxFor q284) s
    ((![(2,10),(0,10),(0,10),(0,10),(2,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots285 : ∀ s : Fin 7, Binary73.F1E5.test q285 (Binary73.F2E2.boxFor q285) s
    ((![(2,10),(0,10),(0,10),(0,10),(2,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots286 : ∀ s : Fin 7, Binary73.F1E5.test q286 (Binary73.F2E2.boxFor q286) s
    ((![(2,6),(0,6),(0,6),(0,6),(2,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots287 : ∀ s : Fin 7, Binary73.F1E5.test q287 (Binary73.F2E2.boxFor q287) s
    ((![(2,6),(0,6),(0,6),(0,6),(2,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass23 (q : Binary73.F2E2.Key) (hq : q ∈ block23) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block23,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots276 s⟩
  · exact fun s => ⟨_,roots277 s⟩
  · exact fun s => ⟨_,roots278 s⟩
  · exact fun s => ⟨_,roots279 s⟩
  · exact fun s => ⟨_,roots280 s⟩
  · exact fun s => ⟨_,roots281 s⟩
  · exact fun s => ⟨_,roots282 s⟩
  · exact fun s => ⟨_,roots283 s⟩
  · exact fun s => ⟨_,roots284 s⟩
  · exact fun s => ⟨_,roots285 s⟩
  · exact fun s => ⟨_,roots286 s⟩
  · exact fun s => ⟨_,roots287 s⟩

#check Binary73.F1E6.roots276
#check Binary73.F1E6.roots277
#check Binary73.F1E6.roots278
#check Binary73.F1E6.roots279
#check Binary73.F1E6.roots280
#check Binary73.F1E6.roots281
#check Binary73.F1E6.roots282
#check Binary73.F1E6.roots283
#check Binary73.F1E6.roots284
#check Binary73.F1E6.roots285
#check Binary73.F1E6.roots286
#check Binary73.F1E6.roots287
#check Binary73.F1E6.pass23

#print axioms Binary73.F1E6.roots276
#print axioms Binary73.F1E6.roots277
#print axioms Binary73.F1E6.roots278
#print axioms Binary73.F1E6.roots279
#print axioms Binary73.F1E6.roots280
#print axioms Binary73.F1E6.roots281
#print axioms Binary73.F1E6.roots282
#print axioms Binary73.F1E6.roots283
#print axioms Binary73.F1E6.roots284
#print axioms Binary73.F1E6.roots285
#print axioms Binary73.F1E6.roots286
#print axioms Binary73.F1E6.roots287
#print axioms Binary73.F1E6.pass23

end Binary73.F1E6
