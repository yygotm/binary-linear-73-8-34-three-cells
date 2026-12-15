import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysD116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem empty240 : Binary73.F2E2.boxFor q240 4 = [] := by decide +kernel
theorem empty241 : Binary73.F2E2.boxFor q241 4 = [] := by decide +kernel
theorem empty242 : Binary73.F2E2.boxFor q242 4 = [] := by decide +kernel
theorem empty243 : Binary73.F2E2.boxFor q243 4 = [] := by decide +kernel
theorem roots244 : ∀ s : Fin 7, test q244 (Binary73.F2E2.boxFor q244) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots245 : ∀ s : Fin 7, test q245 (Binary73.F2E2.boxFor q245) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots246 : ∀ s : Fin 7, test q246 (Binary73.F2E2.boxFor q246) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots247 : ∀ s : Fin 7, test q247 (Binary73.F2E2.boxFor q247) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty248 : Binary73.F2E2.boxFor q248 4 = [] := by decide +kernel
theorem empty249 : Binary73.F2E2.boxFor q249 4 = [] := by decide +kernel

theorem pass24 (q : Binary73.F2E2.Key) (hq : q ∈ block24) : Pass q := by
  simp only [block24,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty240
  · exact Or.inl empty241
  · exact Or.inl empty242
  · exact Or.inl empty243
  · exact Or.inr (Or.inl (fun s => ⟨_,roots244 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots245 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots246 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots247 s⟩))
  · exact Or.inl empty248
  · exact Or.inl empty249

#check Binary73.F1E5.empty240
#check Binary73.F1E5.empty241
#check Binary73.F1E5.empty242
#check Binary73.F1E5.empty243
#check Binary73.F1E5.roots244
#check Binary73.F1E5.roots245
#check Binary73.F1E5.roots246
#check Binary73.F1E5.roots247
#check Binary73.F1E5.empty248
#check Binary73.F1E5.empty249
#check Binary73.F1E5.pass24

#print axioms Binary73.F1E5.empty240
#print axioms Binary73.F1E5.empty241
#print axioms Binary73.F1E5.empty242
#print axioms Binary73.F1E5.empty243
#print axioms Binary73.F1E5.roots244
#print axioms Binary73.F1E5.roots245
#print axioms Binary73.F1E5.roots246
#print axioms Binary73.F1E5.roots247
#print axioms Binary73.F1E5.empty248
#print axioms Binary73.F1E5.empty249
#print axioms Binary73.F1E5.pass24

end Binary73.F1E5
