import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysC117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots120 : ∀ s : Fin 7, Binary73.F1E5.test q120 (Binary73.F2E2.boxFor q120) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots121 : ∀ s : Fin 7, Binary73.F1E5.test q121 (Binary73.F2E2.boxFor q121) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots122 : ∀ s : Fin 7, Binary73.F1E5.test q122 (Binary73.F2E2.boxFor q122) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots123 : ∀ s : Fin 7, Binary73.F1E5.test q123 (Binary73.F2E2.boxFor q123) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots124 : ∀ s : Fin 7, Binary73.F1E5.test q124 (Binary73.F2E2.boxFor q124) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots125 : ∀ s : Fin 7, Binary73.F1E5.test q125 (Binary73.F2E2.boxFor q125) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots126 : ∀ s : Fin 7, Binary73.F1E5.test q126 (Binary73.F2E2.boxFor q126) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots127 : ∀ s : Fin 7, Binary73.F1E5.test q127 (Binary73.F2E2.boxFor q127) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots128 : ∀ s : Fin 7, Binary73.F1E5.test q128 (Binary73.F2E2.boxFor q128) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots129 : ∀ s : Fin 7, Binary73.F1E5.test q129 (Binary73.F2E2.boxFor q129) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots130 : ∀ s : Fin 7, Binary73.F1E5.test q130 (Binary73.F2E2.boxFor q130) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots131 : ∀ s : Fin 7, Binary73.F1E5.test q131 (Binary73.F2E2.boxFor q131) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass10 (q : Binary73.F2E2.Key) (hq : q ∈ block10) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block10,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots120 s⟩
  · exact fun s => ⟨_,roots121 s⟩
  · exact fun s => ⟨_,roots122 s⟩
  · exact fun s => ⟨_,roots123 s⟩
  · exact fun s => ⟨_,roots124 s⟩
  · exact fun s => ⟨_,roots125 s⟩
  · exact fun s => ⟨_,roots126 s⟩
  · exact fun s => ⟨_,roots127 s⟩
  · exact fun s => ⟨_,roots128 s⟩
  · exact fun s => ⟨_,roots129 s⟩
  · exact fun s => ⟨_,roots130 s⟩
  · exact fun s => ⟨_,roots131 s⟩

#check Binary73.F1E6.roots120
#check Binary73.F1E6.roots121
#check Binary73.F1E6.roots122
#check Binary73.F1E6.roots123
#check Binary73.F1E6.roots124
#check Binary73.F1E6.roots125
#check Binary73.F1E6.roots126
#check Binary73.F1E6.roots127
#check Binary73.F1E6.roots128
#check Binary73.F1E6.roots129
#check Binary73.F1E6.roots130
#check Binary73.F1E6.roots131
#check Binary73.F1E6.pass10

#print axioms Binary73.F1E6.roots120
#print axioms Binary73.F1E6.roots121
#print axioms Binary73.F1E6.roots122
#print axioms Binary73.F1E6.roots123
#print axioms Binary73.F1E6.roots124
#print axioms Binary73.F1E6.roots125
#print axioms Binary73.F1E6.roots126
#print axioms Binary73.F1E6.roots127
#print axioms Binary73.F1E6.roots128
#print axioms Binary73.F1E6.roots129
#print axioms Binary73.F1E6.roots130
#print axioms Binary73.F1E6.roots131
#print axioms Binary73.F1E6.pass10

end Binary73.F1E6
