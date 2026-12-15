import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysB117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots84 : ∀ s : Fin 7, Binary73.F1E5.test q84 (Binary73.F2E2.boxFor q84) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots85 : ∀ s : Fin 7, Binary73.F1E5.test q85 (Binary73.F2E2.boxFor q85) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots86 : ∀ s : Fin 7, Binary73.F1E5.test q86 (Binary73.F2E2.boxFor q86) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots87 : ∀ s : Fin 7, Binary73.F1E5.test q87 (Binary73.F2E2.boxFor q87) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots88 : ∀ s : Fin 7, Binary73.F1E5.test q88 (Binary73.F2E2.boxFor q88) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots89 : ∀ s : Fin 7, Binary73.F1E5.test q89 (Binary73.F2E2.boxFor q89) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots90 : ∀ s : Fin 7, Binary73.F1E5.test q90 (Binary73.F2E2.boxFor q90) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots91 : ∀ s : Fin 7, Binary73.F1E5.test q91 (Binary73.F2E2.boxFor q91) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots92 : ∀ s : Fin 7, Binary73.F1E5.test q92 (Binary73.F2E2.boxFor q92) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots93 : ∀ s : Fin 7, Binary73.F1E5.test q93 (Binary73.F2E2.boxFor q93) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots94 : ∀ s : Fin 7, Binary73.F1E5.test q94 (Binary73.F2E2.boxFor q94) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots95 : ∀ s : Fin 7, Binary73.F1E5.test q95 (Binary73.F2E2.boxFor q95) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass7 (q : Binary73.F2E2.Key) (hq : q ∈ block7) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots84 s⟩
  · exact fun s => ⟨_,roots85 s⟩
  · exact fun s => ⟨_,roots86 s⟩
  · exact fun s => ⟨_,roots87 s⟩
  · exact fun s => ⟨_,roots88 s⟩
  · exact fun s => ⟨_,roots89 s⟩
  · exact fun s => ⟨_,roots90 s⟩
  · exact fun s => ⟨_,roots91 s⟩
  · exact fun s => ⟨_,roots92 s⟩
  · exact fun s => ⟨_,roots93 s⟩
  · exact fun s => ⟨_,roots94 s⟩
  · exact fun s => ⟨_,roots95 s⟩

#check Binary73.F1E6.roots84
#check Binary73.F1E6.roots85
#check Binary73.F1E6.roots86
#check Binary73.F1E6.roots87
#check Binary73.F1E6.roots88
#check Binary73.F1E6.roots89
#check Binary73.F1E6.roots90
#check Binary73.F1E6.roots91
#check Binary73.F1E6.roots92
#check Binary73.F1E6.roots93
#check Binary73.F1E6.roots94
#check Binary73.F1E6.roots95
#check Binary73.F1E6.pass7

#print axioms Binary73.F1E6.roots84
#print axioms Binary73.F1E6.roots85
#print axioms Binary73.F1E6.roots86
#print axioms Binary73.F1E6.roots87
#print axioms Binary73.F1E6.roots88
#print axioms Binary73.F1E6.roots89
#print axioms Binary73.F1E6.roots90
#print axioms Binary73.F1E6.roots91
#print axioms Binary73.F1E6.roots92
#print axioms Binary73.F1E6.roots93
#print axioms Binary73.F1E6.roots94
#print axioms Binary73.F1E6.roots95
#print axioms Binary73.F1E6.pass7

end Binary73.F1E6
