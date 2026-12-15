import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysA117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots12 : ∀ s : Fin 7, Binary73.F1E5.test q12 (Binary73.F2E2.boxFor q12) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots13 : ∀ s : Fin 7, Binary73.F1E5.test q13 (Binary73.F2E2.boxFor q13) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots14 : ∀ s : Fin 7, Binary73.F1E5.test q14 (Binary73.F2E2.boxFor q14) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots15 : ∀ s : Fin 7, Binary73.F1E5.test q15 (Binary73.F2E2.boxFor q15) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots16 : ∀ s : Fin 7, Binary73.F1E5.test q16 (Binary73.F2E2.boxFor q16) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots17 : ∀ s : Fin 7, Binary73.F1E5.test q17 (Binary73.F2E2.boxFor q17) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots18 : ∀ s : Fin 7, Binary73.F1E5.test q18 (Binary73.F2E2.boxFor q18) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots19 : ∀ s : Fin 7, Binary73.F1E5.test q19 (Binary73.F2E2.boxFor q19) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots20 : ∀ s : Fin 7, Binary73.F1E5.test q20 (Binary73.F2E2.boxFor q20) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots21 : ∀ s : Fin 7, Binary73.F1E5.test q21 (Binary73.F2E2.boxFor q21) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots22 : ∀ s : Fin 7, Binary73.F1E5.test q22 (Binary73.F2E2.boxFor q22) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots23 : ∀ s : Fin 7, Binary73.F1E5.test q23 (Binary73.F2E2.boxFor q23) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass1 (q : Binary73.F2E2.Key) (hq : q ∈ block1) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots12 s⟩
  · exact fun s => ⟨_,roots13 s⟩
  · exact fun s => ⟨_,roots14 s⟩
  · exact fun s => ⟨_,roots15 s⟩
  · exact fun s => ⟨_,roots16 s⟩
  · exact fun s => ⟨_,roots17 s⟩
  · exact fun s => ⟨_,roots18 s⟩
  · exact fun s => ⟨_,roots19 s⟩
  · exact fun s => ⟨_,roots20 s⟩
  · exact fun s => ⟨_,roots21 s⟩
  · exact fun s => ⟨_,roots22 s⟩
  · exact fun s => ⟨_,roots23 s⟩

#check Binary73.F1E6.roots12
#check Binary73.F1E6.roots13
#check Binary73.F1E6.roots14
#check Binary73.F1E6.roots15
#check Binary73.F1E6.roots16
#check Binary73.F1E6.roots17
#check Binary73.F1E6.roots18
#check Binary73.F1E6.roots19
#check Binary73.F1E6.roots20
#check Binary73.F1E6.roots21
#check Binary73.F1E6.roots22
#check Binary73.F1E6.roots23
#check Binary73.F1E6.pass1

#print axioms Binary73.F1E6.roots12
#print axioms Binary73.F1E6.roots13
#print axioms Binary73.F1E6.roots14
#print axioms Binary73.F1E6.roots15
#print axioms Binary73.F1E6.roots16
#print axioms Binary73.F1E6.roots17
#print axioms Binary73.F1E6.roots18
#print axioms Binary73.F1E6.roots19
#print axioms Binary73.F1E6.roots20
#print axioms Binary73.F1E6.roots21
#print axioms Binary73.F1E6.roots22
#print axioms Binary73.F1E6.roots23
#print axioms Binary73.F1E6.pass1

end Binary73.F1E6
