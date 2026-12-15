import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysA116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots20 : ∀ s : Fin 7, test q20 (Binary73.F2E2.boxFor q20) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots21 : ∀ s : Fin 7, test q21 (Binary73.F2E2.boxFor q21) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots22 : ∀ s : Fin 7, test q22 (Binary73.F2E2.boxFor q22) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots23 : ∀ s : Fin 7, test q23 (Binary73.F2E2.boxFor q23) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots24 : ∀ s : Fin 7, test q24 (Binary73.F2E2.boxFor q24) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots25 : ∀ s : Fin 7, test q25 (Binary73.F2E2.boxFor q25) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots26 : ∀ s : Fin 7, test q26 (Binary73.F2E2.boxFor q26) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots27 : ∀ s : Fin 7, test q27 (Binary73.F2E2.boxFor q27) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots28 : ∀ s : Fin 7, test q28 (Binary73.F2E2.boxFor q28) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots29 : ∀ s : Fin 7, test q29 (Binary73.F2E2.boxFor q29) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass2 (q : Binary73.F2E2.Key) (hq : q ∈ block2) : Pass q := by
  simp only [block2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots20 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots21 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots22 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots23 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots24 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots25 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots26 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots27 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots28 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots29 s⟩))

#check Binary73.F1E5.roots20
#check Binary73.F1E5.roots21
#check Binary73.F1E5.roots22
#check Binary73.F1E5.roots23
#check Binary73.F1E5.roots24
#check Binary73.F1E5.roots25
#check Binary73.F1E5.roots26
#check Binary73.F1E5.roots27
#check Binary73.F1E5.roots28
#check Binary73.F1E5.roots29
#check Binary73.F1E5.pass2

#print axioms Binary73.F1E5.roots20
#print axioms Binary73.F1E5.roots21
#print axioms Binary73.F1E5.roots22
#print axioms Binary73.F1E5.roots23
#print axioms Binary73.F1E5.roots24
#print axioms Binary73.F1E5.roots25
#print axioms Binary73.F1E5.roots26
#print axioms Binary73.F1E5.roots27
#print axioms Binary73.F1E5.roots28
#print axioms Binary73.F1E5.roots29
#print axioms Binary73.F1E5.pass2

end Binary73.F1E5
