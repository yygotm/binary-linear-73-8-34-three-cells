import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysD117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots216 : ∀ s : Fin 7, Binary73.F1E5.test q216 (Binary73.F2E2.boxFor q216) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots217 : ∀ s : Fin 7, Binary73.F1E5.test q217 (Binary73.F2E2.boxFor q217) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots218 : ∀ s : Fin 7, Binary73.F1E5.test q218 (Binary73.F2E2.boxFor q218) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots219 : ∀ s : Fin 7, Binary73.F1E5.test q219 (Binary73.F2E2.boxFor q219) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots220 : ∀ s : Fin 7, Binary73.F1E5.test q220 (Binary73.F2E2.boxFor q220) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots221 : ∀ s : Fin 7, Binary73.F1E5.test q221 (Binary73.F2E2.boxFor q221) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots222 : ∀ s : Fin 7, Binary73.F1E5.test q222 (Binary73.F2E2.boxFor q222) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots223 : ∀ s : Fin 7, Binary73.F1E5.test q223 (Binary73.F2E2.boxFor q223) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots224 : ∀ s : Fin 7, Binary73.F1E5.test q224 (Binary73.F2E2.boxFor q224) s
    ((![(0,14),(0,11),(0,11),(0,11),(0,14),(0,14),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots225 : ∀ s : Fin 7, Binary73.F1E5.test q225 (Binary73.F2E2.boxFor q225) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots226 : ∀ s : Fin 7, Binary73.F1E5.test q226 (Binary73.F2E2.boxFor q226) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots227 : ∀ s : Fin 7, Binary73.F1E5.test q227 (Binary73.F2E2.boxFor q227) s
    ((![(0,14),(0,11),(0,11),(0,11),(0,14),(0,14),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass18 (q : Binary73.F2E2.Key) (hq : q ∈ block18) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block18,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots216 s⟩
  · exact fun s => ⟨_,roots217 s⟩
  · exact fun s => ⟨_,roots218 s⟩
  · exact fun s => ⟨_,roots219 s⟩
  · exact fun s => ⟨_,roots220 s⟩
  · exact fun s => ⟨_,roots221 s⟩
  · exact fun s => ⟨_,roots222 s⟩
  · exact fun s => ⟨_,roots223 s⟩
  · exact fun s => ⟨_,roots224 s⟩
  · exact fun s => ⟨_,roots225 s⟩
  · exact fun s => ⟨_,roots226 s⟩
  · exact fun s => ⟨_,roots227 s⟩

#check Binary73.F1E6.roots216
#check Binary73.F1E6.roots217
#check Binary73.F1E6.roots218
#check Binary73.F1E6.roots219
#check Binary73.F1E6.roots220
#check Binary73.F1E6.roots221
#check Binary73.F1E6.roots222
#check Binary73.F1E6.roots223
#check Binary73.F1E6.roots224
#check Binary73.F1E6.roots225
#check Binary73.F1E6.roots226
#check Binary73.F1E6.roots227
#check Binary73.F1E6.pass18

#print axioms Binary73.F1E6.roots216
#print axioms Binary73.F1E6.roots217
#print axioms Binary73.F1E6.roots218
#print axioms Binary73.F1E6.roots219
#print axioms Binary73.F1E6.roots220
#print axioms Binary73.F1E6.roots221
#print axioms Binary73.F1E6.roots222
#print axioms Binary73.F1E6.roots223
#print axioms Binary73.F1E6.roots224
#print axioms Binary73.F1E6.roots225
#print axioms Binary73.F1E6.roots226
#print axioms Binary73.F1E6.roots227
#print axioms Binary73.F1E6.pass18

end Binary73.F1E6
