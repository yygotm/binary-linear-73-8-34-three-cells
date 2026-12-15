import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysD116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots220 : ∀ s : Fin 7, test q220 (Binary73.F2E2.boxFor q220) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots221 : ∀ s : Fin 7, test q221 (Binary73.F2E2.boxFor q221) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots222 : ∀ s : Fin 7, test q222 (Binary73.F2E2.boxFor q222) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots223 : ∀ s : Fin 7, test q223 (Binary73.F2E2.boxFor q223) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots224 : ∀ s : Fin 7, test q224 (Binary73.F2E2.boxFor q224) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots225 : ∀ s : Fin 7, test q225 (Binary73.F2E2.boxFor q225) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots226 : ∀ s : Fin 7, test q226 (Binary73.F2E2.boxFor q226) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots227 : ∀ s : Fin 7, test q227 (Binary73.F2E2.boxFor q227) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots228 : ∀ s : Fin 7, test q228 (Binary73.F2E2.boxFor q228) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots229 : ∀ s : Fin 7, test q229 (Binary73.F2E2.boxFor q229) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass22 (q : Binary73.F2E2.Key) (hq : q ∈ block22) : Pass q := by
  simp only [block22,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots220 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots221 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots222 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots223 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots224 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots225 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots226 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots227 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots228 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots229 s⟩))

#check Binary73.F1E5.roots220
#check Binary73.F1E5.roots221
#check Binary73.F1E5.roots222
#check Binary73.F1E5.roots223
#check Binary73.F1E5.roots224
#check Binary73.F1E5.roots225
#check Binary73.F1E5.roots226
#check Binary73.F1E5.roots227
#check Binary73.F1E5.roots228
#check Binary73.F1E5.roots229
#check Binary73.F1E5.pass22

#print axioms Binary73.F1E5.roots220
#print axioms Binary73.F1E5.roots221
#print axioms Binary73.F1E5.roots222
#print axioms Binary73.F1E5.roots223
#print axioms Binary73.F1E5.roots224
#print axioms Binary73.F1E5.roots225
#print axioms Binary73.F1E5.roots226
#print axioms Binary73.F1E5.roots227
#print axioms Binary73.F1E5.roots228
#print axioms Binary73.F1E5.roots229
#print axioms Binary73.F1E5.pass22

end Binary73.F1E5
