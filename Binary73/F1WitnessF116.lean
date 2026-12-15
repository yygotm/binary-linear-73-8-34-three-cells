import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysA116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots50 : ∀ s : Fin 7, test q50 (Binary73.F2E2.boxFor q50) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots51 : ∀ s : Fin 7, test q51 (Binary73.F2E2.boxFor q51) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots52 : ∀ s : Fin 7, test q52 (Binary73.F2E2.boxFor q52) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots53 : ∀ s : Fin 7, test q53 (Binary73.F2E2.boxFor q53) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots54 : ∀ s : Fin 7, test q54 (Binary73.F2E2.boxFor q54) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots55 : ∀ s : Fin 7, test q55 (Binary73.F2E2.boxFor q55) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots56 : ∀ s : Fin 7, test q56 (Binary73.F2E2.boxFor q56) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots57 : ∀ s : Fin 7, test q57 (Binary73.F2E2.boxFor q57) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots58 : ∀ s : Fin 7, test q58 (Binary73.F2E2.boxFor q58) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots59 : ∀ s : Fin 7, test q59 (Binary73.F2E2.boxFor q59) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass5 (q : Binary73.F2E2.Key) (hq : q ∈ block5) : Pass q := by
  simp only [block5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots50 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots51 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots52 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots53 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots54 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots55 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots56 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots57 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots58 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots59 s⟩))

#check Binary73.F1E5.roots50
#check Binary73.F1E5.roots51
#check Binary73.F1E5.roots52
#check Binary73.F1E5.roots53
#check Binary73.F1E5.roots54
#check Binary73.F1E5.roots55
#check Binary73.F1E5.roots56
#check Binary73.F1E5.roots57
#check Binary73.F1E5.roots58
#check Binary73.F1E5.roots59
#check Binary73.F1E5.pass5

#print axioms Binary73.F1E5.roots50
#print axioms Binary73.F1E5.roots51
#print axioms Binary73.F1E5.roots52
#print axioms Binary73.F1E5.roots53
#print axioms Binary73.F1E5.roots54
#print axioms Binary73.F1E5.roots55
#print axioms Binary73.F1E5.roots56
#print axioms Binary73.F1E5.roots57
#print axioms Binary73.F1E5.roots58
#print axioms Binary73.F1E5.roots59
#print axioms Binary73.F1E5.pass5

end Binary73.F1E5
