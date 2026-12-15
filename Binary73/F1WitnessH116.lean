import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysB116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots70 : ∀ s : Fin 7, test q70 (Binary73.F2E2.boxFor q70) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots71 : ∀ s : Fin 7, test q71 (Binary73.F2E2.boxFor q71) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots72 : ∀ s : Fin 7, test q72 (Binary73.F2E2.boxFor q72) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots73 : ∀ s : Fin 7, test q73 (Binary73.F2E2.boxFor q73) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots74 : ∀ s : Fin 7, test q74 (Binary73.F2E2.boxFor q74) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots75 : ∀ s : Fin 7, test q75 (Binary73.F2E2.boxFor q75) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots76 : ∀ s : Fin 7, test q76 (Binary73.F2E2.boxFor q76) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots77 : ∀ s : Fin 7, test q77 (Binary73.F2E2.boxFor q77) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots78 : ∀ s : Fin 7, test q78 (Binary73.F2E2.boxFor q78) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots79 : ∀ s : Fin 7, test q79 (Binary73.F2E2.boxFor q79) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass7 (q : Binary73.F2E2.Key) (hq : q ∈ block7) : Pass q := by
  simp only [block7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots70 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots71 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots72 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots73 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots74 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots75 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots76 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots77 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots78 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots79 s⟩))

#check Binary73.F1E5.roots70
#check Binary73.F1E5.roots71
#check Binary73.F1E5.roots72
#check Binary73.F1E5.roots73
#check Binary73.F1E5.roots74
#check Binary73.F1E5.roots75
#check Binary73.F1E5.roots76
#check Binary73.F1E5.roots77
#check Binary73.F1E5.roots78
#check Binary73.F1E5.roots79
#check Binary73.F1E5.pass7

#print axioms Binary73.F1E5.roots70
#print axioms Binary73.F1E5.roots71
#print axioms Binary73.F1E5.roots72
#print axioms Binary73.F1E5.roots73
#print axioms Binary73.F1E5.roots74
#print axioms Binary73.F1E5.roots75
#print axioms Binary73.F1E5.roots76
#print axioms Binary73.F1E5.roots77
#print axioms Binary73.F1E5.roots78
#print axioms Binary73.F1E5.roots79
#print axioms Binary73.F1E5.pass7

end Binary73.F1E5
