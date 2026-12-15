import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysD117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots192 : ∀ s : Fin 7, Binary73.F1E5.test q192 (Binary73.F2E2.boxFor q192) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots193 : ∀ s : Fin 7, Binary73.F1E5.test q193 (Binary73.F2E2.boxFor q193) s
    ((![(0,10),(0,7),(0,7),(0,7),(0,10),(0,10),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots194 : ∀ s : Fin 7, Binary73.F1E5.test q194 (Binary73.F2E2.boxFor q194) s
    ((![(0,10),(0,7),(0,7),(0,7),(0,10),(0,10),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots195 : ∀ s : Fin 7, Binary73.F1E5.test q195 (Binary73.F2E2.boxFor q195) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots196 : ∀ s : Fin 7, Binary73.F1E5.test q196 (Binary73.F2E2.boxFor q196) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots197 : ∀ s : Fin 7, Binary73.F1E5.test q197 (Binary73.F2E2.boxFor q197) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots198 : ∀ s : Fin 7, Binary73.F1E5.test q198 (Binary73.F2E2.boxFor q198) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots199 : ∀ s : Fin 7, Binary73.F1E5.test q199 (Binary73.F2E2.boxFor q199) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots200 : ∀ s : Fin 7, Binary73.F1E5.test q200 (Binary73.F2E2.boxFor q200) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots201 : ∀ s : Fin 7, Binary73.F1E5.test q201 (Binary73.F2E2.boxFor q201) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots202 : ∀ s : Fin 7, Binary73.F1E5.test q202 (Binary73.F2E2.boxFor q202) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots203 : ∀ s : Fin 7, Binary73.F1E5.test q203 (Binary73.F2E2.boxFor q203) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass16 (q : Binary73.F2E2.Key) (hq : q ∈ block16) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block16,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots192 s⟩
  · exact fun s => ⟨_,roots193 s⟩
  · exact fun s => ⟨_,roots194 s⟩
  · exact fun s => ⟨_,roots195 s⟩
  · exact fun s => ⟨_,roots196 s⟩
  · exact fun s => ⟨_,roots197 s⟩
  · exact fun s => ⟨_,roots198 s⟩
  · exact fun s => ⟨_,roots199 s⟩
  · exact fun s => ⟨_,roots200 s⟩
  · exact fun s => ⟨_,roots201 s⟩
  · exact fun s => ⟨_,roots202 s⟩
  · exact fun s => ⟨_,roots203 s⟩

#check Binary73.F1E6.roots192
#check Binary73.F1E6.roots193
#check Binary73.F1E6.roots194
#check Binary73.F1E6.roots195
#check Binary73.F1E6.roots196
#check Binary73.F1E6.roots197
#check Binary73.F1E6.roots198
#check Binary73.F1E6.roots199
#check Binary73.F1E6.roots200
#check Binary73.F1E6.roots201
#check Binary73.F1E6.roots202
#check Binary73.F1E6.roots203
#check Binary73.F1E6.pass16

#print axioms Binary73.F1E6.roots192
#print axioms Binary73.F1E6.roots193
#print axioms Binary73.F1E6.roots194
#print axioms Binary73.F1E6.roots195
#print axioms Binary73.F1E6.roots196
#print axioms Binary73.F1E6.roots197
#print axioms Binary73.F1E6.roots198
#print axioms Binary73.F1E6.roots199
#print axioms Binary73.F1E6.roots200
#print axioms Binary73.F1E6.roots201
#print axioms Binary73.F1E6.roots202
#print axioms Binary73.F1E6.roots203
#print axioms Binary73.F1E6.pass16

end Binary73.F1E6
