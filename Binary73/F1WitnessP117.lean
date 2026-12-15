import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysD117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots180 : ∀ s : Fin 7, Binary73.F1E5.test q180 (Binary73.F2E2.boxFor q180) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots181 : ∀ s : Fin 7, Binary73.F1E5.test q181 (Binary73.F2E2.boxFor q181) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots182 : ∀ s : Fin 7, Binary73.F1E5.test q182 (Binary73.F2E2.boxFor q182) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots183 : ∀ s : Fin 7, Binary73.F1E5.test q183 (Binary73.F2E2.boxFor q183) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots184 : ∀ s : Fin 7, Binary73.F1E5.test q184 (Binary73.F2E2.boxFor q184) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots185 : ∀ s : Fin 7, Binary73.F1E5.test q185 (Binary73.F2E2.boxFor q185) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots186 : ∀ s : Fin 7, Binary73.F1E5.test q186 (Binary73.F2E2.boxFor q186) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots187 : ∀ s : Fin 7, Binary73.F1E5.test q187 (Binary73.F2E2.boxFor q187) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots188 : ∀ s : Fin 7, Binary73.F1E5.test q188 (Binary73.F2E2.boxFor q188) s
    ((![(0,10),(0,7),(0,7),(0,7),(0,10),(0,10),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots189 : ∀ s : Fin 7, Binary73.F1E5.test q189 (Binary73.F2E2.boxFor q189) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots190 : ∀ s : Fin 7, Binary73.F1E5.test q190 (Binary73.F2E2.boxFor q190) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots191 : ∀ s : Fin 7, Binary73.F1E5.test q191 (Binary73.F2E2.boxFor q191) s
    ((![(0,10),(0,7),(0,7),(0,7),(0,10),(0,10),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass15 (q : Binary73.F2E2.Key) (hq : q ∈ block15) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block15,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots180 s⟩
  · exact fun s => ⟨_,roots181 s⟩
  · exact fun s => ⟨_,roots182 s⟩
  · exact fun s => ⟨_,roots183 s⟩
  · exact fun s => ⟨_,roots184 s⟩
  · exact fun s => ⟨_,roots185 s⟩
  · exact fun s => ⟨_,roots186 s⟩
  · exact fun s => ⟨_,roots187 s⟩
  · exact fun s => ⟨_,roots188 s⟩
  · exact fun s => ⟨_,roots189 s⟩
  · exact fun s => ⟨_,roots190 s⟩
  · exact fun s => ⟨_,roots191 s⟩

#check Binary73.F1E6.roots180
#check Binary73.F1E6.roots181
#check Binary73.F1E6.roots182
#check Binary73.F1E6.roots183
#check Binary73.F1E6.roots184
#check Binary73.F1E6.roots185
#check Binary73.F1E6.roots186
#check Binary73.F1E6.roots187
#check Binary73.F1E6.roots188
#check Binary73.F1E6.roots189
#check Binary73.F1E6.roots190
#check Binary73.F1E6.roots191
#check Binary73.F1E6.pass15

#print axioms Binary73.F1E6.roots180
#print axioms Binary73.F1E6.roots181
#print axioms Binary73.F1E6.roots182
#print axioms Binary73.F1E6.roots183
#print axioms Binary73.F1E6.roots184
#print axioms Binary73.F1E6.roots185
#print axioms Binary73.F1E6.roots186
#print axioms Binary73.F1E6.roots187
#print axioms Binary73.F1E6.roots188
#print axioms Binary73.F1E6.roots189
#print axioms Binary73.F1E6.roots190
#print axioms Binary73.F1E6.roots191
#print axioms Binary73.F1E6.pass15

end Binary73.F1E6
