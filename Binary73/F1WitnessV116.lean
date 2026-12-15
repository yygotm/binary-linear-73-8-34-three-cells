import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysD116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots210 : ∀ s : Fin 7, test q210 (Binary73.F2E2.boxFor q210) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots211 : ∀ s : Fin 7, test q211 (Binary73.F2E2.boxFor q211) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots212 : ∀ s : Fin 7, test q212 (Binary73.F2E2.boxFor q212) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots213 : ∀ s : Fin 7, test q213 (Binary73.F2E2.boxFor q213) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots214 : ∀ s : Fin 7, test q214 (Binary73.F2E2.boxFor q214) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots215 : ∀ s : Fin 7, test q215 (Binary73.F2E2.boxFor q215) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots216 : ∀ s : Fin 7, test q216 (Binary73.F2E2.boxFor q216) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots217 : ∀ s : Fin 7, test q217 (Binary73.F2E2.boxFor q217) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots218 : ∀ s : Fin 7, test q218 (Binary73.F2E2.boxFor q218) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots219 : ∀ s : Fin 7, test q219 (Binary73.F2E2.boxFor q219) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass21 (q : Binary73.F2E2.Key) (hq : q ∈ block21) : Pass q := by
  simp only [block21,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots210 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots211 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots212 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots213 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots214 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots215 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots216 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots217 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots218 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots219 s⟩))

#check Binary73.F1E5.roots210
#check Binary73.F1E5.roots211
#check Binary73.F1E5.roots212
#check Binary73.F1E5.roots213
#check Binary73.F1E5.roots214
#check Binary73.F1E5.roots215
#check Binary73.F1E5.roots216
#check Binary73.F1E5.roots217
#check Binary73.F1E5.roots218
#check Binary73.F1E5.roots219
#check Binary73.F1E5.pass21

#print axioms Binary73.F1E5.roots210
#print axioms Binary73.F1E5.roots211
#print axioms Binary73.F1E5.roots212
#print axioms Binary73.F1E5.roots213
#print axioms Binary73.F1E5.roots214
#print axioms Binary73.F1E5.roots215
#print axioms Binary73.F1E5.roots216
#print axioms Binary73.F1E5.roots217
#print axioms Binary73.F1E5.roots218
#print axioms Binary73.F1E5.roots219
#print axioms Binary73.F1E5.pass21

end Binary73.F1E5
