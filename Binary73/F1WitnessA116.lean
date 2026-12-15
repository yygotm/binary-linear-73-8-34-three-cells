import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysA116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots0 : ∀ s : Fin 7, test q0 (Binary73.F2E2.boxFor q0) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots1 : ∀ s : Fin 7, test q1 (Binary73.F2E2.boxFor q1) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots2 : ∀ s : Fin 7, test q2 (Binary73.F2E2.boxFor q2) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots3 : ∀ s : Fin 7, test q3 (Binary73.F2E2.boxFor q3) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots4 : ∀ s : Fin 7, test q4 (Binary73.F2E2.boxFor q4) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots5 : ∀ s : Fin 7, test q5 (Binary73.F2E2.boxFor q5) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots6 : ∀ s : Fin 7, test q6 (Binary73.F2E2.boxFor q6) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots7 : ∀ s : Fin 7, test q7 (Binary73.F2E2.boxFor q7) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots8 : ∀ s : Fin 7, test q8 (Binary73.F2E2.boxFor q8) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots9 : ∀ s : Fin 7, test q9 (Binary73.F2E2.boxFor q9) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass0 (q : Binary73.F2E2.Key) (hq : q ∈ block0) : Pass q := by
  simp only [block0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots0 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots1 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots2 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots3 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots4 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots5 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots6 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots7 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots8 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots9 s⟩))

#check Binary73.F1E5.roots0
#check Binary73.F1E5.roots1
#check Binary73.F1E5.roots2
#check Binary73.F1E5.roots3
#check Binary73.F1E5.roots4
#check Binary73.F1E5.roots5
#check Binary73.F1E5.roots6
#check Binary73.F1E5.roots7
#check Binary73.F1E5.roots8
#check Binary73.F1E5.roots9
#check Binary73.F1E5.pass0

#print axioms Binary73.F1E5.roots0
#print axioms Binary73.F1E5.roots1
#print axioms Binary73.F1E5.roots2
#print axioms Binary73.F1E5.roots3
#print axioms Binary73.F1E5.roots4
#print axioms Binary73.F1E5.roots5
#print axioms Binary73.F1E5.roots6
#print axioms Binary73.F1E5.roots7
#print axioms Binary73.F1E5.roots8
#print axioms Binary73.F1E5.roots9
#print axioms Binary73.F1E5.pass0

end Binary73.F1E5
