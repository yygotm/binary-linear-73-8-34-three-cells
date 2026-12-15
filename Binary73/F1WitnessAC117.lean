import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysF117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots336 : ∀ s : Fin 7, Binary73.F1E5.test q336 (Binary73.F2E2.boxFor q336) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots337 : ∀ s : Fin 7, Binary73.F1E5.test q337 (Binary73.F2E2.boxFor q337) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots338 : ∀ s : Fin 7, Binary73.F1E5.test q338 (Binary73.F2E2.boxFor q338) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots339 : ∀ s : Fin 7, Binary73.F1E5.test q339 (Binary73.F2E2.boxFor q339) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots340 : ∀ s : Fin 7, Binary73.F1E5.test q340 (Binary73.F2E2.boxFor q340) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots341 : ∀ s : Fin 7, Binary73.F1E5.test q341 (Binary73.F2E2.boxFor q341) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots342 : ∀ s : Fin 7, Binary73.F1E5.test q342 (Binary73.F2E2.boxFor q342) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots343 : ∀ s : Fin 7, Binary73.F1E5.test q343 (Binary73.F2E2.boxFor q343) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots344 : ∀ s : Fin 7, Binary73.F1E5.test q344 (Binary73.F2E2.boxFor q344) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots345 : ∀ s : Fin 7, Binary73.F1E5.test q345 (Binary73.F2E2.boxFor q345) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots346 : ∀ s : Fin 7, Binary73.F1E5.test q346 (Binary73.F2E2.boxFor q346) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots347 : ∀ s : Fin 7, Binary73.F1E5.test q347 (Binary73.F2E2.boxFor q347) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass28 (q : Binary73.F2E2.Key) (hq : q ∈ block28) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block28,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots336 s⟩
  · exact fun s => ⟨_,roots337 s⟩
  · exact fun s => ⟨_,roots338 s⟩
  · exact fun s => ⟨_,roots339 s⟩
  · exact fun s => ⟨_,roots340 s⟩
  · exact fun s => ⟨_,roots341 s⟩
  · exact fun s => ⟨_,roots342 s⟩
  · exact fun s => ⟨_,roots343 s⟩
  · exact fun s => ⟨_,roots344 s⟩
  · exact fun s => ⟨_,roots345 s⟩
  · exact fun s => ⟨_,roots346 s⟩
  · exact fun s => ⟨_,roots347 s⟩

#check Binary73.F1E6.roots336
#check Binary73.F1E6.roots337
#check Binary73.F1E6.roots338
#check Binary73.F1E6.roots339
#check Binary73.F1E6.roots340
#check Binary73.F1E6.roots341
#check Binary73.F1E6.roots342
#check Binary73.F1E6.roots343
#check Binary73.F1E6.roots344
#check Binary73.F1E6.roots345
#check Binary73.F1E6.roots346
#check Binary73.F1E6.roots347
#check Binary73.F1E6.pass28

#print axioms Binary73.F1E6.roots336
#print axioms Binary73.F1E6.roots337
#print axioms Binary73.F1E6.roots338
#print axioms Binary73.F1E6.roots339
#print axioms Binary73.F1E6.roots340
#print axioms Binary73.F1E6.roots341
#print axioms Binary73.F1E6.roots342
#print axioms Binary73.F1E6.roots343
#print axioms Binary73.F1E6.roots344
#print axioms Binary73.F1E6.roots345
#print axioms Binary73.F1E6.roots346
#print axioms Binary73.F1E6.roots347
#print axioms Binary73.F1E6.pass28

end Binary73.F1E6
