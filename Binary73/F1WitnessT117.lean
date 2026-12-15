import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysD117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots228 : ∀ s : Fin 7, Binary73.F1E5.test q228 (Binary73.F2E2.boxFor q228) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots229 : ∀ s : Fin 7, Binary73.F1E5.test q229 (Binary73.F2E2.boxFor q229) s
    ((![(0,14),(0,11),(0,11),(0,11),(0,14),(0,14),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots230 : ∀ s : Fin 7, Binary73.F1E5.test q230 (Binary73.F2E2.boxFor q230) s
    ((![(0,14),(0,11),(0,11),(0,11),(0,14),(0,14),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots231 : ∀ s : Fin 7, Binary73.F1E5.test q231 (Binary73.F2E2.boxFor q231) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots232 : ∀ s : Fin 7, Binary73.F1E5.test q232 (Binary73.F2E2.boxFor q232) s
    ((![(2,9),(0,9),(0,9),(0,9),(2,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots233 : ∀ s : Fin 7, Binary73.F1E5.test q233 (Binary73.F2E2.boxFor q233) s
    ((![(2,9),(0,9),(0,9),(0,9),(2,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots234 : ∀ s : Fin 7, Binary73.F1E5.test q234 (Binary73.F2E2.boxFor q234) s
    ((![(2,5),(0,5),(0,5),(0,5),(2,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots235 : ∀ s : Fin 7, Binary73.F1E5.test q235 (Binary73.F2E2.boxFor q235) s
    ((![(2,5),(0,5),(0,5),(0,5),(2,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots236 : ∀ s : Fin 7, Binary73.F1E5.test q236 (Binary73.F2E2.boxFor q236) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots237 : ∀ s : Fin 7, Binary73.F1E5.test q237 (Binary73.F2E2.boxFor q237) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots238 : ∀ s : Fin 7, Binary73.F1E5.test q238 (Binary73.F2E2.boxFor q238) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots239 : ∀ s : Fin 7, Binary73.F1E5.test q239 (Binary73.F2E2.boxFor q239) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass19 (q : Binary73.F2E2.Key) (hq : q ∈ block19) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block19,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots228 s⟩
  · exact fun s => ⟨_,roots229 s⟩
  · exact fun s => ⟨_,roots230 s⟩
  · exact fun s => ⟨_,roots231 s⟩
  · exact fun s => ⟨_,roots232 s⟩
  · exact fun s => ⟨_,roots233 s⟩
  · exact fun s => ⟨_,roots234 s⟩
  · exact fun s => ⟨_,roots235 s⟩
  · exact fun s => ⟨_,roots236 s⟩
  · exact fun s => ⟨_,roots237 s⟩
  · exact fun s => ⟨_,roots238 s⟩
  · exact fun s => ⟨_,roots239 s⟩

#check Binary73.F1E6.roots228
#check Binary73.F1E6.roots229
#check Binary73.F1E6.roots230
#check Binary73.F1E6.roots231
#check Binary73.F1E6.roots232
#check Binary73.F1E6.roots233
#check Binary73.F1E6.roots234
#check Binary73.F1E6.roots235
#check Binary73.F1E6.roots236
#check Binary73.F1E6.roots237
#check Binary73.F1E6.roots238
#check Binary73.F1E6.roots239
#check Binary73.F1E6.pass19

#print axioms Binary73.F1E6.roots228
#print axioms Binary73.F1E6.roots229
#print axioms Binary73.F1E6.roots230
#print axioms Binary73.F1E6.roots231
#print axioms Binary73.F1E6.roots232
#print axioms Binary73.F1E6.roots233
#print axioms Binary73.F1E6.roots234
#print axioms Binary73.F1E6.roots235
#print axioms Binary73.F1E6.roots236
#print axioms Binary73.F1E6.roots237
#print axioms Binary73.F1E6.roots238
#print axioms Binary73.F1E6.roots239
#print axioms Binary73.F1E6.pass19

end Binary73.F1E6
