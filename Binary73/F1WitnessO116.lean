import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysC116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots140 : ∀ s : Fin 7, test q140 (Binary73.F2E2.boxFor q140) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots141 : ∀ s : Fin 7, test q141 (Binary73.F2E2.boxFor q141) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots142 : ∀ s : Fin 7, test q142 (Binary73.F2E2.boxFor q142) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots143 : ∀ s : Fin 7, test q143 (Binary73.F2E2.boxFor q143) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots144 : ∀ s : Fin 7, test q144 (Binary73.F2E2.boxFor q144) s
    ((![(1,2),(0,1),(0,1),(0,1),(1,2),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots145 : ∀ s : Fin 7, test q145 (Binary73.F2E2.boxFor q145) s
    ((![(1,2),(0,1),(0,1),(0,1),(1,2),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots146 : ∀ s : Fin 7, test q146 (Binary73.F2E2.boxFor q146) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots147 : ∀ s : Fin 7, test q147 (Binary73.F2E2.boxFor q147) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots148 : ∀ s : Fin 7, test q148 (Binary73.F2E2.boxFor q148) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots149 : ∀ s : Fin 7, test q149 (Binary73.F2E2.boxFor q149) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass14 (q : Binary73.F2E2.Key) (hq : q ∈ block14) : Pass q := by
  simp only [block14,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots140 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots141 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots142 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots143 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots144 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots145 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots146 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots147 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots148 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots149 s⟩))

#check Binary73.F1E5.roots140
#check Binary73.F1E5.roots141
#check Binary73.F1E5.roots142
#check Binary73.F1E5.roots143
#check Binary73.F1E5.roots144
#check Binary73.F1E5.roots145
#check Binary73.F1E5.roots146
#check Binary73.F1E5.roots147
#check Binary73.F1E5.roots148
#check Binary73.F1E5.roots149
#check Binary73.F1E5.pass14

#print axioms Binary73.F1E5.roots140
#print axioms Binary73.F1E5.roots141
#print axioms Binary73.F1E5.roots142
#print axioms Binary73.F1E5.roots143
#print axioms Binary73.F1E5.roots144
#print axioms Binary73.F1E5.roots145
#print axioms Binary73.F1E5.roots146
#print axioms Binary73.F1E5.roots147
#print axioms Binary73.F1E5.roots148
#print axioms Binary73.F1E5.roots149
#print axioms Binary73.F1E5.pass14

end Binary73.F1E5
