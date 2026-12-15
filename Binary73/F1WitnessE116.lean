import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysA116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots40 : ∀ s : Fin 7, test q40 (Binary73.F2E2.boxFor q40) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots41 : ∀ s : Fin 7, test q41 (Binary73.F2E2.boxFor q41) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots42 : ∀ s : Fin 7, test q42 (Binary73.F2E2.boxFor q42) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots43 : ∀ s : Fin 7, test q43 (Binary73.F2E2.boxFor q43) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots44 : ∀ s : Fin 7, test q44 (Binary73.F2E2.boxFor q44) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots45 : ∀ s : Fin 7, test q45 (Binary73.F2E2.boxFor q45) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots46 : ∀ s : Fin 7, test q46 (Binary73.F2E2.boxFor q46) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots47 : ∀ s : Fin 7, test q47 (Binary73.F2E2.boxFor q47) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots48 : ∀ s : Fin 7, test q48 (Binary73.F2E2.boxFor q48) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots49 : ∀ s : Fin 7, test q49 (Binary73.F2E2.boxFor q49) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass4 (q : Binary73.F2E2.Key) (hq : q ∈ block4) : Pass q := by
  simp only [block4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots40 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots41 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots42 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots43 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots44 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots45 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots46 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots47 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots48 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots49 s⟩))

#check Binary73.F1E5.roots40
#check Binary73.F1E5.roots41
#check Binary73.F1E5.roots42
#check Binary73.F1E5.roots43
#check Binary73.F1E5.roots44
#check Binary73.F1E5.roots45
#check Binary73.F1E5.roots46
#check Binary73.F1E5.roots47
#check Binary73.F1E5.roots48
#check Binary73.F1E5.roots49
#check Binary73.F1E5.pass4

#print axioms Binary73.F1E5.roots40
#print axioms Binary73.F1E5.roots41
#print axioms Binary73.F1E5.roots42
#print axioms Binary73.F1E5.roots43
#print axioms Binary73.F1E5.roots44
#print axioms Binary73.F1E5.roots45
#print axioms Binary73.F1E5.roots46
#print axioms Binary73.F1E5.roots47
#print axioms Binary73.F1E5.roots48
#print axioms Binary73.F1E5.roots49
#print axioms Binary73.F1E5.pass4

end Binary73.F1E5
