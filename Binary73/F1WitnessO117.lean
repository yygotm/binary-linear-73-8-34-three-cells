import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysC117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots168 : ∀ s : Fin 7, Binary73.F1E5.test q168 (Binary73.F2E2.boxFor q168) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots169 : ∀ s : Fin 7, Binary73.F1E5.test q169 (Binary73.F2E2.boxFor q169) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots170 : ∀ s : Fin 7, Binary73.F1E5.test q170 (Binary73.F2E2.boxFor q170) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots171 : ∀ s : Fin 7, Binary73.F1E5.test q171 (Binary73.F2E2.boxFor q171) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots172 : ∀ s : Fin 7, Binary73.F1E5.test q172 (Binary73.F2E2.boxFor q172) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots173 : ∀ s : Fin 7, Binary73.F1E5.test q173 (Binary73.F2E2.boxFor q173) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots174 : ∀ s : Fin 7, Binary73.F1E5.test q174 (Binary73.F2E2.boxFor q174) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots175 : ∀ s : Fin 7, Binary73.F1E5.test q175 (Binary73.F2E2.boxFor q175) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots176 : ∀ s : Fin 7, Binary73.F1E5.test q176 (Binary73.F2E2.boxFor q176) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots177 : ∀ s : Fin 7, Binary73.F1E5.test q177 (Binary73.F2E2.boxFor q177) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots178 : ∀ s : Fin 7, Binary73.F1E5.test q178 (Binary73.F2E2.boxFor q178) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots179 : ∀ s : Fin 7, Binary73.F1E5.test q179 (Binary73.F2E2.boxFor q179) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass14 (q : Binary73.F2E2.Key) (hq : q ∈ block14) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block14,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots168 s⟩
  · exact fun s => ⟨_,roots169 s⟩
  · exact fun s => ⟨_,roots170 s⟩
  · exact fun s => ⟨_,roots171 s⟩
  · exact fun s => ⟨_,roots172 s⟩
  · exact fun s => ⟨_,roots173 s⟩
  · exact fun s => ⟨_,roots174 s⟩
  · exact fun s => ⟨_,roots175 s⟩
  · exact fun s => ⟨_,roots176 s⟩
  · exact fun s => ⟨_,roots177 s⟩
  · exact fun s => ⟨_,roots178 s⟩
  · exact fun s => ⟨_,roots179 s⟩

#check Binary73.F1E6.roots168
#check Binary73.F1E6.roots169
#check Binary73.F1E6.roots170
#check Binary73.F1E6.roots171
#check Binary73.F1E6.roots172
#check Binary73.F1E6.roots173
#check Binary73.F1E6.roots174
#check Binary73.F1E6.roots175
#check Binary73.F1E6.roots176
#check Binary73.F1E6.roots177
#check Binary73.F1E6.roots178
#check Binary73.F1E6.roots179
#check Binary73.F1E6.pass14

#print axioms Binary73.F1E6.roots168
#print axioms Binary73.F1E6.roots169
#print axioms Binary73.F1E6.roots170
#print axioms Binary73.F1E6.roots171
#print axioms Binary73.F1E6.roots172
#print axioms Binary73.F1E6.roots173
#print axioms Binary73.F1E6.roots174
#print axioms Binary73.F1E6.roots175
#print axioms Binary73.F1E6.roots176
#print axioms Binary73.F1E6.roots177
#print axioms Binary73.F1E6.roots178
#print axioms Binary73.F1E6.roots179
#print axioms Binary73.F1E6.pass14

end Binary73.F1E6
