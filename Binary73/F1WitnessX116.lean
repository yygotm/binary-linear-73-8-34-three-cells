import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysD116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots230 : ∀ s : Fin 7, test q230 (Binary73.F2E2.boxFor q230) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots231 : ∀ s : Fin 7, test q231 (Binary73.F2E2.boxFor q231) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots232 : ∀ s : Fin 7, test q232 (Binary73.F2E2.boxFor q232) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots233 : ∀ s : Fin 7, test q233 (Binary73.F2E2.boxFor q233) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots234 : ∀ s : Fin 7, test q234 (Binary73.F2E2.boxFor q234) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots235 : ∀ s : Fin 7, test q235 (Binary73.F2E2.boxFor q235) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem choices236 : Binary73.F2E6.choices q236 = [[3,2,3,1,2,1,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots236a : ∀ s : Fin 7, test q236 (Binary73.F2E6.pinned q236 [3,2,3,1,2,1,2]) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots236b : ∀ s : Fin 7, test q236 (Binary73.F2E6.pinned q236 [2,2,2,1,3,1,3]) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty237 : Binary73.F2E2.boxFor q237 4 = [] := by decide +kernel
theorem empty238 : Binary73.F2E2.boxFor q238 4 = [] := by decide +kernel
theorem choices239 : Binary73.F2E6.choices q239 = [[3,2,3,1,2,1,2],[2,2,2,1,1,1,1]] := by decide +kernel
theorem roots239a : ∀ s : Fin 7, test q239 (Binary73.F2E6.pinned q239 [3,2,3,1,2,1,2]) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots239b : ∀ s : Fin 7, test q239 (Binary73.F2E6.pinned q239 [2,2,2,1,1,1,1]) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass23 (q : Binary73.F2E2.Key) (hq : q ∈ block23) : Pass q := by
  simp only [block23,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots230 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots231 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots232 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots233 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots234 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots235 s⟩))
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices236] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots236a s⟩
    · exact fun s => ⟨_,roots236b s⟩
  · exact Or.inl empty237
  · exact Or.inl empty238
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices239] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots239a s⟩
    · exact fun s => ⟨_,roots239b s⟩

#check Binary73.F1E5.roots230
#check Binary73.F1E5.roots231
#check Binary73.F1E5.roots232
#check Binary73.F1E5.roots233
#check Binary73.F1E5.roots234
#check Binary73.F1E5.roots235
#check Binary73.F1E5.choices236
#check Binary73.F1E5.roots236a
#check Binary73.F1E5.roots236b
#check Binary73.F1E5.empty237
#check Binary73.F1E5.empty238
#check Binary73.F1E5.choices239
#check Binary73.F1E5.roots239a
#check Binary73.F1E5.roots239b
#check Binary73.F1E5.pass23

#print axioms Binary73.F1E5.roots230
#print axioms Binary73.F1E5.roots231
#print axioms Binary73.F1E5.roots232
#print axioms Binary73.F1E5.roots233
#print axioms Binary73.F1E5.roots234
#print axioms Binary73.F1E5.roots235
#print axioms Binary73.F1E5.choices236
#print axioms Binary73.F1E5.roots236a
#print axioms Binary73.F1E5.roots236b
#print axioms Binary73.F1E5.empty237
#print axioms Binary73.F1E5.empty238
#print axioms Binary73.F1E5.choices239
#print axioms Binary73.F1E5.roots239a
#print axioms Binary73.F1E5.roots239b
#print axioms Binary73.F1E5.pass23

end Binary73.F1E5
