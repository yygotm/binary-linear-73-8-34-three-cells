import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysC116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots160 : ∀ s : Fin 7, test q160 (Binary73.F2E2.boxFor q160) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem choices161 : Binary73.F2E6.choices q161 = [[3,1,2,2,3,1,2],[2,1,3,2,2,1,3]] := by decide +kernel
theorem roots161a : ∀ s : Fin 7, test q161 (Binary73.F2E6.pinned q161 [3,1,2,2,3,1,2]) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots161b : ∀ s : Fin 7, test q161 (Binary73.F2E6.pinned q161 [2,1,3,2,2,1,3]) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots162 : ∀ s : Fin 7, test q162 (Binary73.F2E2.boxFor q162) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty163 : Binary73.F2E2.boxFor q163 4 = [] := by decide +kernel
theorem roots164 : ∀ s : Fin 7, test q164 (Binary73.F2E2.boxFor q164) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem choices165 : Binary73.F2E6.choices q165 = [[3,1,2,2,3,1,2],[2,1,1,2,2,1,1]] := by decide +kernel
theorem roots165a : ∀ s : Fin 7, test q165 (Binary73.F2E6.pinned q165 [3,1,2,2,3,1,2]) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots165b : ∀ s : Fin 7, test q165 (Binary73.F2E6.pinned q165 [2,1,1,2,2,1,1]) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots166 : ∀ s : Fin 7, test q166 (Binary73.F2E2.boxFor q166) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty167 : Binary73.F2E2.boxFor q167 4 = [] := by decide +kernel
theorem empty168 : Binary73.F2E2.boxFor q168 4 = [] := by decide +kernel
theorem roots169 : ∀ s : Fin 7, test q169 (Binary73.F2E2.boxFor q169) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass16 (q : Binary73.F2E2.Key) (hq : q ∈ block16) : Pass q := by
  simp only [block16,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots160 s⟩))
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices161] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots161a s⟩
    · exact fun s => ⟨_,roots161b s⟩
  · exact Or.inr (Or.inl (fun s => ⟨_,roots162 s⟩))
  · exact Or.inl empty163
  · exact Or.inr (Or.inl (fun s => ⟨_,roots164 s⟩))
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices165] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots165a s⟩
    · exact fun s => ⟨_,roots165b s⟩
  · exact Or.inr (Or.inl (fun s => ⟨_,roots166 s⟩))
  · exact Or.inl empty167
  · exact Or.inl empty168
  · exact Or.inr (Or.inl (fun s => ⟨_,roots169 s⟩))

#check Binary73.F1E5.roots160
#check Binary73.F1E5.choices161
#check Binary73.F1E5.roots161a
#check Binary73.F1E5.roots161b
#check Binary73.F1E5.roots162
#check Binary73.F1E5.empty163
#check Binary73.F1E5.roots164
#check Binary73.F1E5.choices165
#check Binary73.F1E5.roots165a
#check Binary73.F1E5.roots165b
#check Binary73.F1E5.roots166
#check Binary73.F1E5.empty167
#check Binary73.F1E5.empty168
#check Binary73.F1E5.roots169
#check Binary73.F1E5.pass16

#print axioms Binary73.F1E5.roots160
#print axioms Binary73.F1E5.choices161
#print axioms Binary73.F1E5.roots161a
#print axioms Binary73.F1E5.roots161b
#print axioms Binary73.F1E5.roots162
#print axioms Binary73.F1E5.empty163
#print axioms Binary73.F1E5.roots164
#print axioms Binary73.F1E5.choices165
#print axioms Binary73.F1E5.roots165a
#print axioms Binary73.F1E5.roots165b
#print axioms Binary73.F1E5.roots166
#print axioms Binary73.F1E5.empty167
#print axioms Binary73.F1E5.empty168
#print axioms Binary73.F1E5.roots169
#print axioms Binary73.F1E5.pass16

end Binary73.F1E5
