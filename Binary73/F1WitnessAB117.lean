import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysF117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots324 : ∀ s : Fin 7, Binary73.F1E5.test q324 (Binary73.F2E2.boxFor q324) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots325 : ∀ s : Fin 7, Binary73.F1E5.test q325 (Binary73.F2E2.boxFor q325) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots326 : ∀ s : Fin 7, Binary73.F1E5.test q326 (Binary73.F2E2.boxFor q326) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots327 : ∀ s : Fin 7, Binary73.F1E5.test q327 (Binary73.F2E2.boxFor q327) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots328 : ∀ s : Fin 7, Binary73.F1E5.test q328 (Binary73.F2E2.boxFor q328) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots329 : ∀ s : Fin 7, Binary73.F1E5.test q329 (Binary73.F2E2.boxFor q329) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots330 : ∀ s : Fin 7, Binary73.F1E5.test q330 (Binary73.F2E2.boxFor q330) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots331 : ∀ s : Fin 7, Binary73.F1E5.test q331 (Binary73.F2E2.boxFor q331) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots332 : ∀ s : Fin 7, Binary73.F1E5.test q332 (Binary73.F2E2.boxFor q332) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots333 : ∀ s : Fin 7, Binary73.F1E5.test q333 (Binary73.F2E2.boxFor q333) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots334 : ∀ s : Fin 7, Binary73.F1E5.test q334 (Binary73.F2E2.boxFor q334) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots335 : ∀ s : Fin 7, Binary73.F1E5.test q335 (Binary73.F2E2.boxFor q335) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass27 (q : Binary73.F2E2.Key) (hq : q ∈ block27) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block27,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots324 s⟩
  · exact fun s => ⟨_,roots325 s⟩
  · exact fun s => ⟨_,roots326 s⟩
  · exact fun s => ⟨_,roots327 s⟩
  · exact fun s => ⟨_,roots328 s⟩
  · exact fun s => ⟨_,roots329 s⟩
  · exact fun s => ⟨_,roots330 s⟩
  · exact fun s => ⟨_,roots331 s⟩
  · exact fun s => ⟨_,roots332 s⟩
  · exact fun s => ⟨_,roots333 s⟩
  · exact fun s => ⟨_,roots334 s⟩
  · exact fun s => ⟨_,roots335 s⟩

#check Binary73.F1E6.roots324
#check Binary73.F1E6.roots325
#check Binary73.F1E6.roots326
#check Binary73.F1E6.roots327
#check Binary73.F1E6.roots328
#check Binary73.F1E6.roots329
#check Binary73.F1E6.roots330
#check Binary73.F1E6.roots331
#check Binary73.F1E6.roots332
#check Binary73.F1E6.roots333
#check Binary73.F1E6.roots334
#check Binary73.F1E6.roots335
#check Binary73.F1E6.pass27

#print axioms Binary73.F1E6.roots324
#print axioms Binary73.F1E6.roots325
#print axioms Binary73.F1E6.roots326
#print axioms Binary73.F1E6.roots327
#print axioms Binary73.F1E6.roots328
#print axioms Binary73.F1E6.roots329
#print axioms Binary73.F1E6.roots330
#print axioms Binary73.F1E6.roots331
#print axioms Binary73.F1E6.roots332
#print axioms Binary73.F1E6.roots333
#print axioms Binary73.F1E6.roots334
#print axioms Binary73.F1E6.roots335
#print axioms Binary73.F1E6.pass27

end Binary73.F1E6
