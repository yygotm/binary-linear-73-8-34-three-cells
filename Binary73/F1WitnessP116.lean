import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysC116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots150 : ∀ s : Fin 7, test q150 (Binary73.F2E2.boxFor q150) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots151 : ∀ s : Fin 7, test q151 (Binary73.F2E2.boxFor q151) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots152 : ∀ s : Fin 7, test q152 (Binary73.F2E2.boxFor q152) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots153 : ∀ s : Fin 7, test q153 (Binary73.F2E2.boxFor q153) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots154 : ∀ s : Fin 7, test q154 (Binary73.F2E2.boxFor q154) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots155 : ∀ s : Fin 7, test q155 (Binary73.F2E2.boxFor q155) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots156 : ∀ s : Fin 7, test q156 (Binary73.F2E2.boxFor q156) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots157 : ∀ s : Fin 7, test q157 (Binary73.F2E2.boxFor q157) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots158 : ∀ s : Fin 7, test q158 (Binary73.F2E2.boxFor q158) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots159 : ∀ s : Fin 7, test q159 (Binary73.F2E2.boxFor q159) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass15 (q : Binary73.F2E2.Key) (hq : q ∈ block15) : Pass q := by
  simp only [block15,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots150 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots151 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots152 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots153 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots154 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots155 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots156 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots157 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots158 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots159 s⟩))

#check Binary73.F1E5.roots150
#check Binary73.F1E5.roots151
#check Binary73.F1E5.roots152
#check Binary73.F1E5.roots153
#check Binary73.F1E5.roots154
#check Binary73.F1E5.roots155
#check Binary73.F1E5.roots156
#check Binary73.F1E5.roots157
#check Binary73.F1E5.roots158
#check Binary73.F1E5.roots159
#check Binary73.F1E5.pass15

#print axioms Binary73.F1E5.roots150
#print axioms Binary73.F1E5.roots151
#print axioms Binary73.F1E5.roots152
#print axioms Binary73.F1E5.roots153
#print axioms Binary73.F1E5.roots154
#print axioms Binary73.F1E5.roots155
#print axioms Binary73.F1E5.roots156
#print axioms Binary73.F1E5.roots157
#print axioms Binary73.F1E5.roots158
#print axioms Binary73.F1E5.roots159
#print axioms Binary73.F1E5.pass15

end Binary73.F1E5
