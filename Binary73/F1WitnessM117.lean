import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysC117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots144 : ∀ s : Fin 7, Binary73.F1E5.test q144 (Binary73.F2E2.boxFor q144) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots145 : ∀ s : Fin 7, Binary73.F1E5.test q145 (Binary73.F2E2.boxFor q145) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots146 : ∀ s : Fin 7, Binary73.F1E5.test q146 (Binary73.F2E2.boxFor q146) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots147 : ∀ s : Fin 7, Binary73.F1E5.test q147 (Binary73.F2E2.boxFor q147) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots148 : ∀ s : Fin 7, Binary73.F1E5.test q148 (Binary73.F2E2.boxFor q148) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots149 : ∀ s : Fin 7, Binary73.F1E5.test q149 (Binary73.F2E2.boxFor q149) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots150 : ∀ s : Fin 7, Binary73.F1E5.test q150 (Binary73.F2E2.boxFor q150) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots151 : ∀ s : Fin 7, Binary73.F1E5.test q151 (Binary73.F2E2.boxFor q151) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots152 : ∀ s : Fin 7, Binary73.F1E5.test q152 (Binary73.F2E2.boxFor q152) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots153 : ∀ s : Fin 7, Binary73.F1E5.test q153 (Binary73.F2E2.boxFor q153) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots154 : ∀ s : Fin 7, Binary73.F1E5.test q154 (Binary73.F2E2.boxFor q154) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots155 : ∀ s : Fin 7, Binary73.F1E5.test q155 (Binary73.F2E2.boxFor q155) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass12 (q : Binary73.F2E2.Key) (hq : q ∈ block12) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block12,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots144 s⟩
  · exact fun s => ⟨_,roots145 s⟩
  · exact fun s => ⟨_,roots146 s⟩
  · exact fun s => ⟨_,roots147 s⟩
  · exact fun s => ⟨_,roots148 s⟩
  · exact fun s => ⟨_,roots149 s⟩
  · exact fun s => ⟨_,roots150 s⟩
  · exact fun s => ⟨_,roots151 s⟩
  · exact fun s => ⟨_,roots152 s⟩
  · exact fun s => ⟨_,roots153 s⟩
  · exact fun s => ⟨_,roots154 s⟩
  · exact fun s => ⟨_,roots155 s⟩

#check Binary73.F1E6.roots144
#check Binary73.F1E6.roots145
#check Binary73.F1E6.roots146
#check Binary73.F1E6.roots147
#check Binary73.F1E6.roots148
#check Binary73.F1E6.roots149
#check Binary73.F1E6.roots150
#check Binary73.F1E6.roots151
#check Binary73.F1E6.roots152
#check Binary73.F1E6.roots153
#check Binary73.F1E6.roots154
#check Binary73.F1E6.roots155
#check Binary73.F1E6.pass12

#print axioms Binary73.F1E6.roots144
#print axioms Binary73.F1E6.roots145
#print axioms Binary73.F1E6.roots146
#print axioms Binary73.F1E6.roots147
#print axioms Binary73.F1E6.roots148
#print axioms Binary73.F1E6.roots149
#print axioms Binary73.F1E6.roots150
#print axioms Binary73.F1E6.roots151
#print axioms Binary73.F1E6.roots152
#print axioms Binary73.F1E6.roots153
#print axioms Binary73.F1E6.roots154
#print axioms Binary73.F1E6.roots155
#print axioms Binary73.F1E6.pass12

end Binary73.F1E6
