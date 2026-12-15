import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysE117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots252 : ∀ s : Fin 7, Binary73.F1E5.test q252 (Binary73.F2E2.boxFor q252) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots253 : ∀ s : Fin 7, Binary73.F1E5.test q253 (Binary73.F2E2.boxFor q253) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots254 : ∀ s : Fin 7, Binary73.F1E5.test q254 (Binary73.F2E2.boxFor q254) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots255 : ∀ s : Fin 7, Binary73.F1E5.test q255 (Binary73.F2E2.boxFor q255) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots256 : ∀ s : Fin 7, Binary73.F1E5.test q256 (Binary73.F2E2.boxFor q256) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots257 : ∀ s : Fin 7, Binary73.F1E5.test q257 (Binary73.F2E2.boxFor q257) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots258 : ∀ s : Fin 7, Binary73.F1E5.test q258 (Binary73.F2E2.boxFor q258) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots259 : ∀ s : Fin 7, Binary73.F1E5.test q259 (Binary73.F2E2.boxFor q259) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots260 : ∀ s : Fin 7, Binary73.F1E5.test q260 (Binary73.F2E2.boxFor q260) s
    ((![(0,8),(0,7),(0,7),(0,7),(0,8),(0,8),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots261 : ∀ s : Fin 7, Binary73.F1E5.test q261 (Binary73.F2E2.boxFor q261) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots262 : ∀ s : Fin 7, Binary73.F1E5.test q262 (Binary73.F2E2.boxFor q262) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots263 : ∀ s : Fin 7, Binary73.F1E5.test q263 (Binary73.F2E2.boxFor q263) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass21 (q : Binary73.F2E2.Key) (hq : q ∈ block21) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block21,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots252 s⟩
  · exact fun s => ⟨_,roots253 s⟩
  · exact fun s => ⟨_,roots254 s⟩
  · exact fun s => ⟨_,roots255 s⟩
  · exact fun s => ⟨_,roots256 s⟩
  · exact fun s => ⟨_,roots257 s⟩
  · exact fun s => ⟨_,roots258 s⟩
  · exact fun s => ⟨_,roots259 s⟩
  · exact fun s => ⟨_,roots260 s⟩
  · exact fun s => ⟨_,roots261 s⟩
  · exact fun s => ⟨_,roots262 s⟩
  · exact fun s => ⟨_,roots263 s⟩

#check Binary73.F1E6.roots252
#check Binary73.F1E6.roots253
#check Binary73.F1E6.roots254
#check Binary73.F1E6.roots255
#check Binary73.F1E6.roots256
#check Binary73.F1E6.roots257
#check Binary73.F1E6.roots258
#check Binary73.F1E6.roots259
#check Binary73.F1E6.roots260
#check Binary73.F1E6.roots261
#check Binary73.F1E6.roots262
#check Binary73.F1E6.roots263
#check Binary73.F1E6.pass21

#print axioms Binary73.F1E6.roots252
#print axioms Binary73.F1E6.roots253
#print axioms Binary73.F1E6.roots254
#print axioms Binary73.F1E6.roots255
#print axioms Binary73.F1E6.roots256
#print axioms Binary73.F1E6.roots257
#print axioms Binary73.F1E6.roots258
#print axioms Binary73.F1E6.roots259
#print axioms Binary73.F1E6.roots260
#print axioms Binary73.F1E6.roots261
#print axioms Binary73.F1E6.roots262
#print axioms Binary73.F1E6.roots263
#print axioms Binary73.F1E6.pass21

end Binary73.F1E6
