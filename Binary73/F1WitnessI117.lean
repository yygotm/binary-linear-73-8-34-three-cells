import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysB117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots96 : ∀ s : Fin 7, Binary73.F1E5.test q96 (Binary73.F2E2.boxFor q96) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots97 : ∀ s : Fin 7, Binary73.F1E5.test q97 (Binary73.F2E2.boxFor q97) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots98 : ∀ s : Fin 7, Binary73.F1E5.test q98 (Binary73.F2E2.boxFor q98) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots99 : ∀ s : Fin 7, Binary73.F1E5.test q99 (Binary73.F2E2.boxFor q99) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots100 : ∀ s : Fin 7, Binary73.F1E5.test q100 (Binary73.F2E2.boxFor q100) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots101 : ∀ s : Fin 7, Binary73.F1E5.test q101 (Binary73.F2E2.boxFor q101) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots102 : ∀ s : Fin 7, Binary73.F1E5.test q102 (Binary73.F2E2.boxFor q102) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots103 : ∀ s : Fin 7, Binary73.F1E5.test q103 (Binary73.F2E2.boxFor q103) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots104 : ∀ s : Fin 7, Binary73.F1E5.test q104 (Binary73.F2E2.boxFor q104) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots105 : ∀ s : Fin 7, Binary73.F1E5.test q105 (Binary73.F2E2.boxFor q105) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots106 : ∀ s : Fin 7, Binary73.F1E5.test q106 (Binary73.F2E2.boxFor q106) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots107 : ∀ s : Fin 7, Binary73.F1E5.test q107 (Binary73.F2E2.boxFor q107) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass8 (q : Binary73.F2E2.Key) (hq : q ∈ block8) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots96 s⟩
  · exact fun s => ⟨_,roots97 s⟩
  · exact fun s => ⟨_,roots98 s⟩
  · exact fun s => ⟨_,roots99 s⟩
  · exact fun s => ⟨_,roots100 s⟩
  · exact fun s => ⟨_,roots101 s⟩
  · exact fun s => ⟨_,roots102 s⟩
  · exact fun s => ⟨_,roots103 s⟩
  · exact fun s => ⟨_,roots104 s⟩
  · exact fun s => ⟨_,roots105 s⟩
  · exact fun s => ⟨_,roots106 s⟩
  · exact fun s => ⟨_,roots107 s⟩

#check Binary73.F1E6.roots96
#check Binary73.F1E6.roots97
#check Binary73.F1E6.roots98
#check Binary73.F1E6.roots99
#check Binary73.F1E6.roots100
#check Binary73.F1E6.roots101
#check Binary73.F1E6.roots102
#check Binary73.F1E6.roots103
#check Binary73.F1E6.roots104
#check Binary73.F1E6.roots105
#check Binary73.F1E6.roots106
#check Binary73.F1E6.roots107
#check Binary73.F1E6.pass8

#print axioms Binary73.F1E6.roots96
#print axioms Binary73.F1E6.roots97
#print axioms Binary73.F1E6.roots98
#print axioms Binary73.F1E6.roots99
#print axioms Binary73.F1E6.roots100
#print axioms Binary73.F1E6.roots101
#print axioms Binary73.F1E6.roots102
#print axioms Binary73.F1E6.roots103
#print axioms Binary73.F1E6.roots104
#print axioms Binary73.F1E6.roots105
#print axioms Binary73.F1E6.roots106
#print axioms Binary73.F1E6.roots107
#print axioms Binary73.F1E6.pass8

end Binary73.F1E6
