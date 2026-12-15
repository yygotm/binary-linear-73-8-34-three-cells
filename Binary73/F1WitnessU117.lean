import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysE117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots240 : ∀ s : Fin 7, Binary73.F1E5.test q240 (Binary73.F2E2.boxFor q240) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots241 : ∀ s : Fin 7, Binary73.F1E5.test q241 (Binary73.F2E2.boxFor q241) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots242 : ∀ s : Fin 7, Binary73.F1E5.test q242 (Binary73.F2E2.boxFor q242) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots243 : ∀ s : Fin 7, Binary73.F1E5.test q243 (Binary73.F2E2.boxFor q243) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots244 : ∀ s : Fin 7, Binary73.F1E5.test q244 (Binary73.F2E2.boxFor q244) s
    ((![(0,12),(0,11),(0,11),(0,11),(0,12),(0,11),(0,12)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots245 : ∀ s : Fin 7, Binary73.F1E5.test q245 (Binary73.F2E2.boxFor q245) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots246 : ∀ s : Fin 7, Binary73.F1E5.test q246 (Binary73.F2E2.boxFor q246) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots247 : ∀ s : Fin 7, Binary73.F1E5.test q247 (Binary73.F2E2.boxFor q247) s
    ((![(0,12),(0,11),(0,11),(0,11),(0,12),(0,11),(0,12)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots248 : ∀ s : Fin 7, Binary73.F1E5.test q248 (Binary73.F2E2.boxFor q248) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots249 : ∀ s : Fin 7, Binary73.F1E5.test q249 (Binary73.F2E2.boxFor q249) s
    ((![(0,12),(0,11),(0,11),(0,11),(0,12),(0,11),(0,12)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots250 : ∀ s : Fin 7, Binary73.F1E5.test q250 (Binary73.F2E2.boxFor q250) s
    ((![(0,12),(0,11),(0,11),(0,11),(0,12),(0,11),(0,12)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots251 : ∀ s : Fin 7, Binary73.F1E5.test q251 (Binary73.F2E2.boxFor q251) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass20 (q : Binary73.F2E2.Key) (hq : q ∈ block20) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block20,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots240 s⟩
  · exact fun s => ⟨_,roots241 s⟩
  · exact fun s => ⟨_,roots242 s⟩
  · exact fun s => ⟨_,roots243 s⟩
  · exact fun s => ⟨_,roots244 s⟩
  · exact fun s => ⟨_,roots245 s⟩
  · exact fun s => ⟨_,roots246 s⟩
  · exact fun s => ⟨_,roots247 s⟩
  · exact fun s => ⟨_,roots248 s⟩
  · exact fun s => ⟨_,roots249 s⟩
  · exact fun s => ⟨_,roots250 s⟩
  · exact fun s => ⟨_,roots251 s⟩

#check Binary73.F1E6.roots240
#check Binary73.F1E6.roots241
#check Binary73.F1E6.roots242
#check Binary73.F1E6.roots243
#check Binary73.F1E6.roots244
#check Binary73.F1E6.roots245
#check Binary73.F1E6.roots246
#check Binary73.F1E6.roots247
#check Binary73.F1E6.roots248
#check Binary73.F1E6.roots249
#check Binary73.F1E6.roots250
#check Binary73.F1E6.roots251
#check Binary73.F1E6.pass20

#print axioms Binary73.F1E6.roots240
#print axioms Binary73.F1E6.roots241
#print axioms Binary73.F1E6.roots242
#print axioms Binary73.F1E6.roots243
#print axioms Binary73.F1E6.roots244
#print axioms Binary73.F1E6.roots245
#print axioms Binary73.F1E6.roots246
#print axioms Binary73.F1E6.roots247
#print axioms Binary73.F1E6.roots248
#print axioms Binary73.F1E6.roots249
#print axioms Binary73.F1E6.roots250
#print axioms Binary73.F1E6.roots251
#print axioms Binary73.F1E6.pass20

end Binary73.F1E6
