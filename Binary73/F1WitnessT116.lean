import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysC116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices190 : Binary73.F2E6.choices q190 = [[2,2,2,1,1,1,1],[3,1,2,1,2,0,1]] := by decide +kernel
theorem roots190a : ∀ s : Fin 7, test q190 (Binary73.F2E6.pinned q190 [2,2,2,1,1,1,1]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots190b : ∀ s : Fin 7, test q190 (Binary73.F2E6.pinned q190 [3,1,2,1,2,0,1]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty191 : Binary73.F2E2.boxFor q191 4 = [] := by decide +kernel
theorem roots192 : ∀ s : Fin 7, test q192 (Binary73.F2E2.boxFor q192) s
    ((![(1,2),(0,1),(0,1),(0,1),(1,2),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots193 : ∀ s : Fin 7, test q193 (Binary73.F2E2.boxFor q193) s
    ((![(1,2),(0,1),(0,1),(0,1),(1,2),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots194 : ∀ s : Fin 7, test q194 (Binary73.F2E2.boxFor q194) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots195 : ∀ s : Fin 7, test q195 (Binary73.F2E2.boxFor q195) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots196 : ∀ s : Fin 7, test q196 (Binary73.F2E2.boxFor q196) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots197 : ∀ s : Fin 7, test q197 (Binary73.F2E2.boxFor q197) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots198 : ∀ s : Fin 7, test q198 (Binary73.F2E2.boxFor q198) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots199 : ∀ s : Fin 7, test q199 (Binary73.F2E2.boxFor q199) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass19 (q : Binary73.F2E2.Key) (hq : q ∈ block19) : Pass q := by
  simp only [block19,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices190] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots190a s⟩
    · exact fun s => ⟨_,roots190b s⟩
  · exact Or.inl empty191
  · exact Or.inr (Or.inl (fun s => ⟨_,roots192 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots193 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots194 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots195 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots196 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots197 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots198 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots199 s⟩))

#check Binary73.F1E5.choices190
#check Binary73.F1E5.roots190a
#check Binary73.F1E5.roots190b
#check Binary73.F1E5.empty191
#check Binary73.F1E5.roots192
#check Binary73.F1E5.roots193
#check Binary73.F1E5.roots194
#check Binary73.F1E5.roots195
#check Binary73.F1E5.roots196
#check Binary73.F1E5.roots197
#check Binary73.F1E5.roots198
#check Binary73.F1E5.roots199
#check Binary73.F1E5.pass19

#print axioms Binary73.F1E5.choices190
#print axioms Binary73.F1E5.roots190a
#print axioms Binary73.F1E5.roots190b
#print axioms Binary73.F1E5.empty191
#print axioms Binary73.F1E5.roots192
#print axioms Binary73.F1E5.roots193
#print axioms Binary73.F1E5.roots194
#print axioms Binary73.F1E5.roots195
#print axioms Binary73.F1E5.roots196
#print axioms Binary73.F1E5.roots197
#print axioms Binary73.F1E5.roots198
#print axioms Binary73.F1E5.roots199
#print axioms Binary73.F1E5.pass19

end Binary73.F1E5
