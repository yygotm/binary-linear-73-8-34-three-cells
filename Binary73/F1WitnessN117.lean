import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysC117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots156 : ∀ s : Fin 7, Binary73.F1E5.test q156 (Binary73.F2E2.boxFor q156) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots157 : ∀ s : Fin 7, Binary73.F1E5.test q157 (Binary73.F2E2.boxFor q157) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots158 : ∀ s : Fin 7, Binary73.F1E5.test q158 (Binary73.F2E2.boxFor q158) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots159 : ∀ s : Fin 7, Binary73.F1E5.test q159 (Binary73.F2E2.boxFor q159) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots160 : ∀ s : Fin 7, Binary73.F1E5.test q160 (Binary73.F2E2.boxFor q160) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots161 : ∀ s : Fin 7, Binary73.F1E5.test q161 (Binary73.F2E2.boxFor q161) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots162 : ∀ s : Fin 7, Binary73.F1E5.test q162 (Binary73.F2E2.boxFor q162) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots163 : ∀ s : Fin 7, Binary73.F1E5.test q163 (Binary73.F2E2.boxFor q163) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots164 : ∀ s : Fin 7, Binary73.F1E5.test q164 (Binary73.F2E2.boxFor q164) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots165 : ∀ s : Fin 7, Binary73.F1E5.test q165 (Binary73.F2E2.boxFor q165) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots166 : ∀ s : Fin 7, Binary73.F1E5.test q166 (Binary73.F2E2.boxFor q166) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots167 : ∀ s : Fin 7, Binary73.F1E5.test q167 (Binary73.F2E2.boxFor q167) s
    ((![(0,14),(0,14),(0,14),(0,14),(0,14),(0,14),(0,14)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass13 (q : Binary73.F2E2.Key) (hq : q ∈ block13) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block13,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots156 s⟩
  · exact fun s => ⟨_,roots157 s⟩
  · exact fun s => ⟨_,roots158 s⟩
  · exact fun s => ⟨_,roots159 s⟩
  · exact fun s => ⟨_,roots160 s⟩
  · exact fun s => ⟨_,roots161 s⟩
  · exact fun s => ⟨_,roots162 s⟩
  · exact fun s => ⟨_,roots163 s⟩
  · exact fun s => ⟨_,roots164 s⟩
  · exact fun s => ⟨_,roots165 s⟩
  · exact fun s => ⟨_,roots166 s⟩
  · exact fun s => ⟨_,roots167 s⟩

#check Binary73.F1E6.roots156
#check Binary73.F1E6.roots157
#check Binary73.F1E6.roots158
#check Binary73.F1E6.roots159
#check Binary73.F1E6.roots160
#check Binary73.F1E6.roots161
#check Binary73.F1E6.roots162
#check Binary73.F1E6.roots163
#check Binary73.F1E6.roots164
#check Binary73.F1E6.roots165
#check Binary73.F1E6.roots166
#check Binary73.F1E6.roots167
#check Binary73.F1E6.pass13

#print axioms Binary73.F1E6.roots156
#print axioms Binary73.F1E6.roots157
#print axioms Binary73.F1E6.roots158
#print axioms Binary73.F1E6.roots159
#print axioms Binary73.F1E6.roots160
#print axioms Binary73.F1E6.roots161
#print axioms Binary73.F1E6.roots162
#print axioms Binary73.F1E6.roots163
#print axioms Binary73.F1E6.roots164
#print axioms Binary73.F1E6.roots165
#print axioms Binary73.F1E6.roots166
#print axioms Binary73.F1E6.roots167
#print axioms Binary73.F1E6.pass13

end Binary73.F1E6
