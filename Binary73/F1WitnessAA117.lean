import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysF117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots312 : ∀ s : Fin 7, Binary73.F1E5.test q312 (Binary73.F2E2.boxFor q312) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots313 : ∀ s : Fin 7, Binary73.F1E5.test q313 (Binary73.F2E2.boxFor q313) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots314 : ∀ s : Fin 7, Binary73.F1E5.test q314 (Binary73.F2E2.boxFor q314) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots315 : ∀ s : Fin 7, Binary73.F1E5.test q315 (Binary73.F2E2.boxFor q315) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots316 : ∀ s : Fin 7, Binary73.F1E5.test q316 (Binary73.F2E2.boxFor q316) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots317 : ∀ s : Fin 7, Binary73.F1E5.test q317 (Binary73.F2E2.boxFor q317) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots318 : ∀ s : Fin 7, Binary73.F1E5.test q318 (Binary73.F2E2.boxFor q318) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots319 : ∀ s : Fin 7, Binary73.F1E5.test q319 (Binary73.F2E2.boxFor q319) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots320 : ∀ s : Fin 7, Binary73.F1E5.test q320 (Binary73.F2E2.boxFor q320) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots321 : ∀ s : Fin 7, Binary73.F1E5.test q321 (Binary73.F2E2.boxFor q321) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots322 : ∀ s : Fin 7, Binary73.F1E5.test q322 (Binary73.F2E2.boxFor q322) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots323 : ∀ s : Fin 7, Binary73.F1E5.test q323 (Binary73.F2E2.boxFor q323) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass26 (q : Binary73.F2E2.Key) (hq : q ∈ block26) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block26,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots312 s⟩
  · exact fun s => ⟨_,roots313 s⟩
  · exact fun s => ⟨_,roots314 s⟩
  · exact fun s => ⟨_,roots315 s⟩
  · exact fun s => ⟨_,roots316 s⟩
  · exact fun s => ⟨_,roots317 s⟩
  · exact fun s => ⟨_,roots318 s⟩
  · exact fun s => ⟨_,roots319 s⟩
  · exact fun s => ⟨_,roots320 s⟩
  · exact fun s => ⟨_,roots321 s⟩
  · exact fun s => ⟨_,roots322 s⟩
  · exact fun s => ⟨_,roots323 s⟩

#check Binary73.F1E6.roots312
#check Binary73.F1E6.roots313
#check Binary73.F1E6.roots314
#check Binary73.F1E6.roots315
#check Binary73.F1E6.roots316
#check Binary73.F1E6.roots317
#check Binary73.F1E6.roots318
#check Binary73.F1E6.roots319
#check Binary73.F1E6.roots320
#check Binary73.F1E6.roots321
#check Binary73.F1E6.roots322
#check Binary73.F1E6.roots323
#check Binary73.F1E6.pass26

#print axioms Binary73.F1E6.roots312
#print axioms Binary73.F1E6.roots313
#print axioms Binary73.F1E6.roots314
#print axioms Binary73.F1E6.roots315
#print axioms Binary73.F1E6.roots316
#print axioms Binary73.F1E6.roots317
#print axioms Binary73.F1E6.roots318
#print axioms Binary73.F1E6.roots319
#print axioms Binary73.F1E6.roots320
#print axioms Binary73.F1E6.roots321
#print axioms Binary73.F1E6.roots322
#print axioms Binary73.F1E6.roots323
#print axioms Binary73.F1E6.pass26

end Binary73.F1E6
