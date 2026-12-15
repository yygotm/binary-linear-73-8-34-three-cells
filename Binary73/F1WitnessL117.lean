import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysC117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots132 : ∀ s : Fin 7, Binary73.F1E5.test q132 (Binary73.F2E2.boxFor q132) s
    ((![(0,8),(0,5),(0,5),(0,5),(0,8),(0,8),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots133 : ∀ s : Fin 7, Binary73.F1E5.test q133 (Binary73.F2E2.boxFor q133) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots134 : ∀ s : Fin 7, Binary73.F1E5.test q134 (Binary73.F2E2.boxFor q134) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots135 : ∀ s : Fin 7, Binary73.F1E5.test q135 (Binary73.F2E2.boxFor q135) s
    ((![(0,8),(0,5),(0,5),(0,5),(0,8),(0,8),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots136 : ∀ s : Fin 7, Binary73.F1E5.test q136 (Binary73.F2E2.boxFor q136) s
    ((![(0,8),(0,5),(0,5),(0,5),(0,8),(0,8),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots137 : ∀ s : Fin 7, Binary73.F1E5.test q137 (Binary73.F2E2.boxFor q137) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots138 : ∀ s : Fin 7, Binary73.F1E5.test q138 (Binary73.F2E2.boxFor q138) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots139 : ∀ s : Fin 7, Binary73.F1E5.test q139 (Binary73.F2E2.boxFor q139) s
    ((![(0,8),(0,5),(0,5),(0,5),(0,8),(0,8),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots140 : ∀ s : Fin 7, Binary73.F1E5.test q140 (Binary73.F2E2.boxFor q140) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots141 : ∀ s : Fin 7, Binary73.F1E5.test q141 (Binary73.F2E2.boxFor q141) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots142 : ∀ s : Fin 7, Binary73.F1E5.test q142 (Binary73.F2E2.boxFor q142) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots143 : ∀ s : Fin 7, Binary73.F1E5.test q143 (Binary73.F2E2.boxFor q143) s
    ((![(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass11 (q : Binary73.F2E2.Key) (hq : q ∈ block11) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block11,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots132 s⟩
  · exact fun s => ⟨_,roots133 s⟩
  · exact fun s => ⟨_,roots134 s⟩
  · exact fun s => ⟨_,roots135 s⟩
  · exact fun s => ⟨_,roots136 s⟩
  · exact fun s => ⟨_,roots137 s⟩
  · exact fun s => ⟨_,roots138 s⟩
  · exact fun s => ⟨_,roots139 s⟩
  · exact fun s => ⟨_,roots140 s⟩
  · exact fun s => ⟨_,roots141 s⟩
  · exact fun s => ⟨_,roots142 s⟩
  · exact fun s => ⟨_,roots143 s⟩

#check Binary73.F1E6.roots132
#check Binary73.F1E6.roots133
#check Binary73.F1E6.roots134
#check Binary73.F1E6.roots135
#check Binary73.F1E6.roots136
#check Binary73.F1E6.roots137
#check Binary73.F1E6.roots138
#check Binary73.F1E6.roots139
#check Binary73.F1E6.roots140
#check Binary73.F1E6.roots141
#check Binary73.F1E6.roots142
#check Binary73.F1E6.roots143
#check Binary73.F1E6.pass11

#print axioms Binary73.F1E6.roots132
#print axioms Binary73.F1E6.roots133
#print axioms Binary73.F1E6.roots134
#print axioms Binary73.F1E6.roots135
#print axioms Binary73.F1E6.roots136
#print axioms Binary73.F1E6.roots137
#print axioms Binary73.F1E6.roots138
#print axioms Binary73.F1E6.roots139
#print axioms Binary73.F1E6.roots140
#print axioms Binary73.F1E6.roots141
#print axioms Binary73.F1E6.roots142
#print axioms Binary73.F1E6.roots143
#print axioms Binary73.F1E6.pass11

end Binary73.F1E6
