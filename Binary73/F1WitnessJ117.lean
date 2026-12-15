import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysB117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots108 : ∀ s : Fin 7, Binary73.F1E5.test q108 (Binary73.F2E2.boxFor q108) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots109 : ∀ s : Fin 7, Binary73.F1E5.test q109 (Binary73.F2E2.boxFor q109) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots110 : ∀ s : Fin 7, Binary73.F1E5.test q110 (Binary73.F2E2.boxFor q110) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots111 : ∀ s : Fin 7, Binary73.F1E5.test q111 (Binary73.F2E2.boxFor q111) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots112 : ∀ s : Fin 7, Binary73.F1E5.test q112 (Binary73.F2E2.boxFor q112) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots113 : ∀ s : Fin 7, Binary73.F1E5.test q113 (Binary73.F2E2.boxFor q113) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots114 : ∀ s : Fin 7, Binary73.F1E5.test q114 (Binary73.F2E2.boxFor q114) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots115 : ∀ s : Fin 7, Binary73.F1E5.test q115 (Binary73.F2E2.boxFor q115) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots116 : ∀ s : Fin 7, Binary73.F1E5.test q116 (Binary73.F2E2.boxFor q116) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots117 : ∀ s : Fin 7, Binary73.F1E5.test q117 (Binary73.F2E2.boxFor q117) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots118 : ∀ s : Fin 7, Binary73.F1E5.test q118 (Binary73.F2E2.boxFor q118) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots119 : ∀ s : Fin 7, Binary73.F1E5.test q119 (Binary73.F2E2.boxFor q119) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass9 (q : Binary73.F2E2.Key) (hq : q ∈ block9) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block9,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots108 s⟩
  · exact fun s => ⟨_,roots109 s⟩
  · exact fun s => ⟨_,roots110 s⟩
  · exact fun s => ⟨_,roots111 s⟩
  · exact fun s => ⟨_,roots112 s⟩
  · exact fun s => ⟨_,roots113 s⟩
  · exact fun s => ⟨_,roots114 s⟩
  · exact fun s => ⟨_,roots115 s⟩
  · exact fun s => ⟨_,roots116 s⟩
  · exact fun s => ⟨_,roots117 s⟩
  · exact fun s => ⟨_,roots118 s⟩
  · exact fun s => ⟨_,roots119 s⟩

#check Binary73.F1E6.roots108
#check Binary73.F1E6.roots109
#check Binary73.F1E6.roots110
#check Binary73.F1E6.roots111
#check Binary73.F1E6.roots112
#check Binary73.F1E6.roots113
#check Binary73.F1E6.roots114
#check Binary73.F1E6.roots115
#check Binary73.F1E6.roots116
#check Binary73.F1E6.roots117
#check Binary73.F1E6.roots118
#check Binary73.F1E6.roots119
#check Binary73.F1E6.pass9

#print axioms Binary73.F1E6.roots108
#print axioms Binary73.F1E6.roots109
#print axioms Binary73.F1E6.roots110
#print axioms Binary73.F1E6.roots111
#print axioms Binary73.F1E6.roots112
#print axioms Binary73.F1E6.roots113
#print axioms Binary73.F1E6.roots114
#print axioms Binary73.F1E6.roots115
#print axioms Binary73.F1E6.roots116
#print axioms Binary73.F1E6.roots117
#print axioms Binary73.F1E6.roots118
#print axioms Binary73.F1E6.roots119
#print axioms Binary73.F1E6.pass9

end Binary73.F1E6
