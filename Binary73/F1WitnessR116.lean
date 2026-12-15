import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysC116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem empty170 : Binary73.F2E2.boxFor q170 4 = [] := by decide +kernel
theorem roots171 : ∀ s : Fin 7, test q171 (Binary73.F2E2.boxFor q171) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty172 : Binary73.F2E2.boxFor q172 4 = [] := by decide +kernel
theorem roots173 : ∀ s : Fin 7, test q173 (Binary73.F2E2.boxFor q173) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty174 : Binary73.F2E2.boxFor q174 4 = [] := by decide +kernel
theorem roots175 : ∀ s : Fin 7, test q175 (Binary73.F2E2.boxFor q175) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem choices176 : Binary73.F2E6.choices q176 = [[3,1,2,2,3,1,2],[2,1,3,2,2,1,3]] := by decide +kernel
theorem roots176a : ∀ s : Fin 7, test q176 (Binary73.F2E6.pinned q176 [3,1,2,2,3,1,2]) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots176b : ∀ s : Fin 7, test q176 (Binary73.F2E6.pinned q176 [2,1,3,2,2,1,3]) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots177 : ∀ s : Fin 7, test q177 (Binary73.F2E2.boxFor q177) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty178 : Binary73.F2E2.boxFor q178 4 = [] := by decide +kernel
theorem roots179 : ∀ s : Fin 7, test q179 (Binary73.F2E2.boxFor q179) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass17 (q : Binary73.F2E2.Key) (hq : q ∈ block17) : Pass q := by
  simp only [block17,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty170
  · exact Or.inr (Or.inl (fun s => ⟨_,roots171 s⟩))
  · exact Or.inl empty172
  · exact Or.inr (Or.inl (fun s => ⟨_,roots173 s⟩))
  · exact Or.inl empty174
  · exact Or.inr (Or.inl (fun s => ⟨_,roots175 s⟩))
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices176] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots176a s⟩
    · exact fun s => ⟨_,roots176b s⟩
  · exact Or.inr (Or.inl (fun s => ⟨_,roots177 s⟩))
  · exact Or.inl empty178
  · exact Or.inr (Or.inl (fun s => ⟨_,roots179 s⟩))

#check Binary73.F1E5.empty170
#check Binary73.F1E5.roots171
#check Binary73.F1E5.empty172
#check Binary73.F1E5.roots173
#check Binary73.F1E5.empty174
#check Binary73.F1E5.roots175
#check Binary73.F1E5.choices176
#check Binary73.F1E5.roots176a
#check Binary73.F1E5.roots176b
#check Binary73.F1E5.roots177
#check Binary73.F1E5.empty178
#check Binary73.F1E5.roots179
#check Binary73.F1E5.pass17

#print axioms Binary73.F1E5.empty170
#print axioms Binary73.F1E5.roots171
#print axioms Binary73.F1E5.empty172
#print axioms Binary73.F1E5.roots173
#print axioms Binary73.F1E5.empty174
#print axioms Binary73.F1E5.roots175
#print axioms Binary73.F1E5.choices176
#print axioms Binary73.F1E5.roots176a
#print axioms Binary73.F1E5.roots176b
#print axioms Binary73.F1E5.roots177
#print axioms Binary73.F1E5.empty178
#print axioms Binary73.F1E5.roots179
#print axioms Binary73.F1E5.pass17

end Binary73.F1E5
