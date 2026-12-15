import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysA117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots24 : ∀ s : Fin 7, Binary73.F1E5.test q24 (Binary73.F2E2.boxFor q24) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots25 : ∀ s : Fin 7, Binary73.F1E5.test q25 (Binary73.F2E2.boxFor q25) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots26 : ∀ s : Fin 7, Binary73.F1E5.test q26 (Binary73.F2E2.boxFor q26) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots27 : ∀ s : Fin 7, Binary73.F1E5.test q27 (Binary73.F2E2.boxFor q27) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots28 : ∀ s : Fin 7, Binary73.F1E5.test q28 (Binary73.F2E2.boxFor q28) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots29 : ∀ s : Fin 7, Binary73.F1E5.test q29 (Binary73.F2E2.boxFor q29) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots30 : ∀ s : Fin 7, Binary73.F1E5.test q30 (Binary73.F2E2.boxFor q30) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots31 : ∀ s : Fin 7, Binary73.F1E5.test q31 (Binary73.F2E2.boxFor q31) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots32 : ∀ s : Fin 7, Binary73.F1E5.test q32 (Binary73.F2E2.boxFor q32) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots33 : ∀ s : Fin 7, Binary73.F1E5.test q33 (Binary73.F2E2.boxFor q33) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots34 : ∀ s : Fin 7, Binary73.F1E5.test q34 (Binary73.F2E2.boxFor q34) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots35 : ∀ s : Fin 7, Binary73.F1E5.test q35 (Binary73.F2E2.boxFor q35) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass2 (q : Binary73.F2E2.Key) (hq : q ∈ block2) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots24 s⟩
  · exact fun s => ⟨_,roots25 s⟩
  · exact fun s => ⟨_,roots26 s⟩
  · exact fun s => ⟨_,roots27 s⟩
  · exact fun s => ⟨_,roots28 s⟩
  · exact fun s => ⟨_,roots29 s⟩
  · exact fun s => ⟨_,roots30 s⟩
  · exact fun s => ⟨_,roots31 s⟩
  · exact fun s => ⟨_,roots32 s⟩
  · exact fun s => ⟨_,roots33 s⟩
  · exact fun s => ⟨_,roots34 s⟩
  · exact fun s => ⟨_,roots35 s⟩

#check Binary73.F1E6.roots24
#check Binary73.F1E6.roots25
#check Binary73.F1E6.roots26
#check Binary73.F1E6.roots27
#check Binary73.F1E6.roots28
#check Binary73.F1E6.roots29
#check Binary73.F1E6.roots30
#check Binary73.F1E6.roots31
#check Binary73.F1E6.roots32
#check Binary73.F1E6.roots33
#check Binary73.F1E6.roots34
#check Binary73.F1E6.roots35
#check Binary73.F1E6.pass2

#print axioms Binary73.F1E6.roots24
#print axioms Binary73.F1E6.roots25
#print axioms Binary73.F1E6.roots26
#print axioms Binary73.F1E6.roots27
#print axioms Binary73.F1E6.roots28
#print axioms Binary73.F1E6.roots29
#print axioms Binary73.F1E6.roots30
#print axioms Binary73.F1E6.roots31
#print axioms Binary73.F1E6.roots32
#print axioms Binary73.F1E6.roots33
#print axioms Binary73.F1E6.roots34
#print axioms Binary73.F1E6.roots35
#print axioms Binary73.F1E6.pass2

end Binary73.F1E6
