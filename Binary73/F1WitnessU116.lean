import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysC116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots200 : ∀ s : Fin 7, test q200 (Binary73.F2E2.boxFor q200) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots201 : ∀ s : Fin 7, test q201 (Binary73.F2E2.boxFor q201) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots202 : ∀ s : Fin 7, test q202 (Binary73.F2E2.boxFor q202) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots203 : ∀ s : Fin 7, test q203 (Binary73.F2E2.boxFor q203) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots204 : ∀ s : Fin 7, test q204 (Binary73.F2E2.boxFor q204) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots205 : ∀ s : Fin 7, test q205 (Binary73.F2E2.boxFor q205) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots206 : ∀ s : Fin 7, test q206 (Binary73.F2E2.boxFor q206) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots207 : ∀ s : Fin 7, test q207 (Binary73.F2E2.boxFor q207) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots208 : ∀ s : Fin 7, test q208 (Binary73.F2E2.boxFor q208) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots209 : ∀ s : Fin 7, test q209 (Binary73.F2E2.boxFor q209) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass20 (q : Binary73.F2E2.Key) (hq : q ∈ block20) : Pass q := by
  simp only [block20,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots200 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots201 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots202 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots203 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots204 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots205 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots206 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots207 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots208 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots209 s⟩))

#check Binary73.F1E5.roots200
#check Binary73.F1E5.roots201
#check Binary73.F1E5.roots202
#check Binary73.F1E5.roots203
#check Binary73.F1E5.roots204
#check Binary73.F1E5.roots205
#check Binary73.F1E5.roots206
#check Binary73.F1E5.roots207
#check Binary73.F1E5.roots208
#check Binary73.F1E5.roots209
#check Binary73.F1E5.pass20

#print axioms Binary73.F1E5.roots200
#print axioms Binary73.F1E5.roots201
#print axioms Binary73.F1E5.roots202
#print axioms Binary73.F1E5.roots203
#print axioms Binary73.F1E5.roots204
#print axioms Binary73.F1E5.roots205
#print axioms Binary73.F1E5.roots206
#print axioms Binary73.F1E5.roots207
#print axioms Binary73.F1E5.roots208
#print axioms Binary73.F1E5.roots209
#print axioms Binary73.F1E5.pass20

end Binary73.F1E5
