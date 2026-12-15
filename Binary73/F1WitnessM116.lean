import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysB116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots120 : ∀ s : Fin 7, test q120 (Binary73.F2E2.boxFor q120) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots121 : ∀ s : Fin 7, test q121 (Binary73.F2E2.boxFor q121) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots122 : ∀ s : Fin 7, test q122 (Binary73.F2E2.boxFor q122) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots123 : ∀ s : Fin 7, test q123 (Binary73.F2E2.boxFor q123) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots124 : ∀ s : Fin 7, test q124 (Binary73.F2E2.boxFor q124) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots125 : ∀ s : Fin 7, test q125 (Binary73.F2E2.boxFor q125) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots126 : ∀ s : Fin 7, test q126 (Binary73.F2E2.boxFor q126) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots127 : ∀ s : Fin 7, test q127 (Binary73.F2E2.boxFor q127) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots128 : ∀ s : Fin 7, test q128 (Binary73.F2E2.boxFor q128) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots129 : ∀ s : Fin 7, test q129 (Binary73.F2E2.boxFor q129) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass12 (q : Binary73.F2E2.Key) (hq : q ∈ block12) : Pass q := by
  simp only [block12,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots120 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots121 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots122 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots123 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots124 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots125 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots126 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots127 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots128 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots129 s⟩))

#check Binary73.F1E5.roots120
#check Binary73.F1E5.roots121
#check Binary73.F1E5.roots122
#check Binary73.F1E5.roots123
#check Binary73.F1E5.roots124
#check Binary73.F1E5.roots125
#check Binary73.F1E5.roots126
#check Binary73.F1E5.roots127
#check Binary73.F1E5.roots128
#check Binary73.F1E5.roots129
#check Binary73.F1E5.pass12

#print axioms Binary73.F1E5.roots120
#print axioms Binary73.F1E5.roots121
#print axioms Binary73.F1E5.roots122
#print axioms Binary73.F1E5.roots123
#print axioms Binary73.F1E5.roots124
#print axioms Binary73.F1E5.roots125
#print axioms Binary73.F1E5.roots126
#print axioms Binary73.F1E5.roots127
#print axioms Binary73.F1E5.roots128
#print axioms Binary73.F1E5.roots129
#print axioms Binary73.F1E5.pass12

end Binary73.F1E5
