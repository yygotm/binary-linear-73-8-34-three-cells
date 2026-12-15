import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysA116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots30 : ∀ s : Fin 7, test q30 (Binary73.F2E2.boxFor q30) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots31 : ∀ s : Fin 7, test q31 (Binary73.F2E2.boxFor q31) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots32 : ∀ s : Fin 7, test q32 (Binary73.F2E2.boxFor q32) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots33 : ∀ s : Fin 7, test q33 (Binary73.F2E2.boxFor q33) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots34 : ∀ s : Fin 7, test q34 (Binary73.F2E2.boxFor q34) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots35 : ∀ s : Fin 7, test q35 (Binary73.F2E2.boxFor q35) s
    ((![(0,9),(0,9),(0,6),(0,6),(0,9),(0,9),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots36 : ∀ s : Fin 7, test q36 (Binary73.F2E2.boxFor q36) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots37 : ∀ s : Fin 7, test q37 (Binary73.F2E2.boxFor q37) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots38 : ∀ s : Fin 7, test q38 (Binary73.F2E2.boxFor q38) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots39 : ∀ s : Fin 7, test q39 (Binary73.F2E2.boxFor q39) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass3 (q : Binary73.F2E2.Key) (hq : q ∈ block3) : Pass q := by
  simp only [block3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots30 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots31 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots32 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots33 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots34 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots35 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots36 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots37 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots38 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots39 s⟩))

#check Binary73.F1E5.roots30
#check Binary73.F1E5.roots31
#check Binary73.F1E5.roots32
#check Binary73.F1E5.roots33
#check Binary73.F1E5.roots34
#check Binary73.F1E5.roots35
#check Binary73.F1E5.roots36
#check Binary73.F1E5.roots37
#check Binary73.F1E5.roots38
#check Binary73.F1E5.roots39
#check Binary73.F1E5.pass3

#print axioms Binary73.F1E5.roots30
#print axioms Binary73.F1E5.roots31
#print axioms Binary73.F1E5.roots32
#print axioms Binary73.F1E5.roots33
#print axioms Binary73.F1E5.roots34
#print axioms Binary73.F1E5.roots35
#print axioms Binary73.F1E5.roots36
#print axioms Binary73.F1E5.roots37
#print axioms Binary73.F1E5.roots38
#print axioms Binary73.F1E5.roots39
#print axioms Binary73.F1E5.pass3

end Binary73.F1E5
