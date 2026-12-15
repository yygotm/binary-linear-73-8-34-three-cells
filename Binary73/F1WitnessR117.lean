import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysD117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots204 : ∀ s : Fin 7, Binary73.F1E5.test q204 (Binary73.F2E2.boxFor q204) s
    ((![(2,6),(0,6),(0,6),(0,6),(2,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots205 : ∀ s : Fin 7, Binary73.F1E5.test q205 (Binary73.F2E2.boxFor q205) s
    ((![(2,6),(0,6),(0,6),(0,6),(2,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots206 : ∀ s : Fin 7, Binary73.F1E5.test q206 (Binary73.F2E2.boxFor q206) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots207 : ∀ s : Fin 7, Binary73.F1E5.test q207 (Binary73.F2E2.boxFor q207) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots208 : ∀ s : Fin 7, Binary73.F1E5.test q208 (Binary73.F2E2.boxFor q208) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots209 : ∀ s : Fin 7, Binary73.F1E5.test q209 (Binary73.F2E2.boxFor q209) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots210 : ∀ s : Fin 7, Binary73.F1E5.test q210 (Binary73.F2E2.boxFor q210) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots211 : ∀ s : Fin 7, Binary73.F1E5.test q211 (Binary73.F2E2.boxFor q211) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots212 : ∀ s : Fin 7, Binary73.F1E5.test q212 (Binary73.F2E2.boxFor q212) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots213 : ∀ s : Fin 7, Binary73.F1E5.test q213 (Binary73.F2E2.boxFor q213) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots214 : ∀ s : Fin 7, Binary73.F1E5.test q214 (Binary73.F2E2.boxFor q214) s
    ((![(2,5),(0,5),(0,5),(0,5),(2,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots215 : ∀ s : Fin 7, Binary73.F1E5.test q215 (Binary73.F2E2.boxFor q215) s
    ((![(2,5),(0,5),(0,5),(0,5),(2,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass17 (q : Binary73.F2E2.Key) (hq : q ∈ block17) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block17,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots204 s⟩
  · exact fun s => ⟨_,roots205 s⟩
  · exact fun s => ⟨_,roots206 s⟩
  · exact fun s => ⟨_,roots207 s⟩
  · exact fun s => ⟨_,roots208 s⟩
  · exact fun s => ⟨_,roots209 s⟩
  · exact fun s => ⟨_,roots210 s⟩
  · exact fun s => ⟨_,roots211 s⟩
  · exact fun s => ⟨_,roots212 s⟩
  · exact fun s => ⟨_,roots213 s⟩
  · exact fun s => ⟨_,roots214 s⟩
  · exact fun s => ⟨_,roots215 s⟩

#check Binary73.F1E6.roots204
#check Binary73.F1E6.roots205
#check Binary73.F1E6.roots206
#check Binary73.F1E6.roots207
#check Binary73.F1E6.roots208
#check Binary73.F1E6.roots209
#check Binary73.F1E6.roots210
#check Binary73.F1E6.roots211
#check Binary73.F1E6.roots212
#check Binary73.F1E6.roots213
#check Binary73.F1E6.roots214
#check Binary73.F1E6.roots215
#check Binary73.F1E6.pass17

#print axioms Binary73.F1E6.roots204
#print axioms Binary73.F1E6.roots205
#print axioms Binary73.F1E6.roots206
#print axioms Binary73.F1E6.roots207
#print axioms Binary73.F1E6.roots208
#print axioms Binary73.F1E6.roots209
#print axioms Binary73.F1E6.roots210
#print axioms Binary73.F1E6.roots211
#print axioms Binary73.F1E6.roots212
#print axioms Binary73.F1E6.roots213
#print axioms Binary73.F1E6.roots214
#print axioms Binary73.F1E6.roots215
#print axioms Binary73.F1E6.pass17

end Binary73.F1E6
