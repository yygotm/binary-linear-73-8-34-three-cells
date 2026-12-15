import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysA116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots10 : ∀ s : Fin 7, test q10 (Binary73.F2E2.boxFor q10) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots11 : ∀ s : Fin 7, test q11 (Binary73.F2E2.boxFor q11) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots12 : ∀ s : Fin 7, test q12 (Binary73.F2E2.boxFor q12) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots13 : ∀ s : Fin 7, test q13 (Binary73.F2E2.boxFor q13) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots14 : ∀ s : Fin 7, test q14 (Binary73.F2E2.boxFor q14) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots15 : ∀ s : Fin 7, test q15 (Binary73.F2E2.boxFor q15) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots16 : ∀ s : Fin 7, test q16 (Binary73.F2E2.boxFor q16) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots17 : ∀ s : Fin 7, test q17 (Binary73.F2E2.boxFor q17) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots18 : ∀ s : Fin 7, test q18 (Binary73.F2E2.boxFor q18) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots19 : ∀ s : Fin 7, test q19 (Binary73.F2E2.boxFor q19) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass1 (q : Binary73.F2E2.Key) (hq : q ∈ block1) : Pass q := by
  simp only [block1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots10 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots11 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots12 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots13 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots14 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots15 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots16 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots17 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots18 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots19 s⟩))

#check Binary73.F1E5.roots10
#check Binary73.F1E5.roots11
#check Binary73.F1E5.roots12
#check Binary73.F1E5.roots13
#check Binary73.F1E5.roots14
#check Binary73.F1E5.roots15
#check Binary73.F1E5.roots16
#check Binary73.F1E5.roots17
#check Binary73.F1E5.roots18
#check Binary73.F1E5.roots19
#check Binary73.F1E5.pass1

#print axioms Binary73.F1E5.roots10
#print axioms Binary73.F1E5.roots11
#print axioms Binary73.F1E5.roots12
#print axioms Binary73.F1E5.roots13
#print axioms Binary73.F1E5.roots14
#print axioms Binary73.F1E5.roots15
#print axioms Binary73.F1E5.roots16
#print axioms Binary73.F1E5.roots17
#print axioms Binary73.F1E5.roots18
#print axioms Binary73.F1E5.roots19
#print axioms Binary73.F1E5.pass1

end Binary73.F1E5
