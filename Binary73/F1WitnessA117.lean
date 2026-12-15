import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysA117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots0 : ∀ s : Fin 7, Binary73.F1E5.test q0 (Binary73.F2E2.boxFor q0) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots1 : ∀ s : Fin 7, Binary73.F1E5.test q1 (Binary73.F2E2.boxFor q1) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots2 : ∀ s : Fin 7, Binary73.F1E5.test q2 (Binary73.F2E2.boxFor q2) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots3 : ∀ s : Fin 7, Binary73.F1E5.test q3 (Binary73.F2E2.boxFor q3) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots4 : ∀ s : Fin 7, Binary73.F1E5.test q4 (Binary73.F2E2.boxFor q4) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots5 : ∀ s : Fin 7, Binary73.F1E5.test q5 (Binary73.F2E2.boxFor q5) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots6 : ∀ s : Fin 7, Binary73.F1E5.test q6 (Binary73.F2E2.boxFor q6) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots7 : ∀ s : Fin 7, Binary73.F1E5.test q7 (Binary73.F2E2.boxFor q7) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots8 : ∀ s : Fin 7, Binary73.F1E5.test q8 (Binary73.F2E2.boxFor q8) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots9 : ∀ s : Fin 7, Binary73.F1E5.test q9 (Binary73.F2E2.boxFor q9) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots10 : ∀ s : Fin 7, Binary73.F1E5.test q10 (Binary73.F2E2.boxFor q10) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots11 : ∀ s : Fin 7, Binary73.F1E5.test q11 (Binary73.F2E2.boxFor q11) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass0 (q : Binary73.F2E2.Key) (hq : q ∈ block0) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots0 s⟩
  · exact fun s => ⟨_,roots1 s⟩
  · exact fun s => ⟨_,roots2 s⟩
  · exact fun s => ⟨_,roots3 s⟩
  · exact fun s => ⟨_,roots4 s⟩
  · exact fun s => ⟨_,roots5 s⟩
  · exact fun s => ⟨_,roots6 s⟩
  · exact fun s => ⟨_,roots7 s⟩
  · exact fun s => ⟨_,roots8 s⟩
  · exact fun s => ⟨_,roots9 s⟩
  · exact fun s => ⟨_,roots10 s⟩
  · exact fun s => ⟨_,roots11 s⟩

#check Binary73.F1E6.roots0
#check Binary73.F1E6.roots1
#check Binary73.F1E6.roots2
#check Binary73.F1E6.roots3
#check Binary73.F1E6.roots4
#check Binary73.F1E6.roots5
#check Binary73.F1E6.roots6
#check Binary73.F1E6.roots7
#check Binary73.F1E6.roots8
#check Binary73.F1E6.roots9
#check Binary73.F1E6.roots10
#check Binary73.F1E6.roots11
#check Binary73.F1E6.pass0

#print axioms Binary73.F1E6.roots0
#print axioms Binary73.F1E6.roots1
#print axioms Binary73.F1E6.roots2
#print axioms Binary73.F1E6.roots3
#print axioms Binary73.F1E6.roots4
#print axioms Binary73.F1E6.roots5
#print axioms Binary73.F1E6.roots6
#print axioms Binary73.F1E6.roots7
#print axioms Binary73.F1E6.roots8
#print axioms Binary73.F1E6.roots9
#print axioms Binary73.F1E6.roots10
#print axioms Binary73.F1E6.roots11
#print axioms Binary73.F1E6.pass0

end Binary73.F1E6
