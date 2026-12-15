import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysB117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots60 : ∀ s : Fin 7, Binary73.F1E5.test q60 (Binary73.F2E2.boxFor q60) s
    ((![(0,12),(0,11),(0,11),(0,11),(0,12),(0,12),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots61 : ∀ s : Fin 7, Binary73.F1E5.test q61 (Binary73.F2E2.boxFor q61) s
    ((![(0,12),(0,11),(0,11),(0,11),(0,12),(0,12),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots62 : ∀ s : Fin 7, Binary73.F1E5.test q62 (Binary73.F2E2.boxFor q62) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots63 : ∀ s : Fin 7, Binary73.F1E5.test q63 (Binary73.F2E2.boxFor q63) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots64 : ∀ s : Fin 7, Binary73.F1E5.test q64 (Binary73.F2E2.boxFor q64) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots65 : ∀ s : Fin 7, Binary73.F1E5.test q65 (Binary73.F2E2.boxFor q65) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots66 : ∀ s : Fin 7, Binary73.F1E5.test q66 (Binary73.F2E2.boxFor q66) s
    ((![(0,12),(0,11),(0,11),(0,11),(0,12),(0,12),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots67 : ∀ s : Fin 7, Binary73.F1E5.test q67 (Binary73.F2E2.boxFor q67) s
    ((![(0,12),(0,11),(0,11),(0,11),(0,12),(0,12),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots68 : ∀ s : Fin 7, Binary73.F1E5.test q68 (Binary73.F2E2.boxFor q68) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots69 : ∀ s : Fin 7, Binary73.F1E5.test q69 (Binary73.F2E2.boxFor q69) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots70 : ∀ s : Fin 7, Binary73.F1E5.test q70 (Binary73.F2E2.boxFor q70) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots71 : ∀ s : Fin 7, Binary73.F1E5.test q71 (Binary73.F2E2.boxFor q71) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass5 (q : Binary73.F2E2.Key) (hq : q ∈ block5) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots60 s⟩
  · exact fun s => ⟨_,roots61 s⟩
  · exact fun s => ⟨_,roots62 s⟩
  · exact fun s => ⟨_,roots63 s⟩
  · exact fun s => ⟨_,roots64 s⟩
  · exact fun s => ⟨_,roots65 s⟩
  · exact fun s => ⟨_,roots66 s⟩
  · exact fun s => ⟨_,roots67 s⟩
  · exact fun s => ⟨_,roots68 s⟩
  · exact fun s => ⟨_,roots69 s⟩
  · exact fun s => ⟨_,roots70 s⟩
  · exact fun s => ⟨_,roots71 s⟩

#check Binary73.F1E6.roots60
#check Binary73.F1E6.roots61
#check Binary73.F1E6.roots62
#check Binary73.F1E6.roots63
#check Binary73.F1E6.roots64
#check Binary73.F1E6.roots65
#check Binary73.F1E6.roots66
#check Binary73.F1E6.roots67
#check Binary73.F1E6.roots68
#check Binary73.F1E6.roots69
#check Binary73.F1E6.roots70
#check Binary73.F1E6.roots71
#check Binary73.F1E6.pass5

#print axioms Binary73.F1E6.roots60
#print axioms Binary73.F1E6.roots61
#print axioms Binary73.F1E6.roots62
#print axioms Binary73.F1E6.roots63
#print axioms Binary73.F1E6.roots64
#print axioms Binary73.F1E6.roots65
#print axioms Binary73.F1E6.roots66
#print axioms Binary73.F1E6.roots67
#print axioms Binary73.F1E6.roots68
#print axioms Binary73.F1E6.roots69
#print axioms Binary73.F1E6.roots70
#print axioms Binary73.F1E6.roots71
#print axioms Binary73.F1E6.pass5

end Binary73.F1E6
