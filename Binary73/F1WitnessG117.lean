import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysB117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots72 : ∀ s : Fin 7, Binary73.F1E5.test q72 (Binary73.F2E2.boxFor q72) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots73 : ∀ s : Fin 7, Binary73.F1E5.test q73 (Binary73.F2E2.boxFor q73) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots74 : ∀ s : Fin 7, Binary73.F1E5.test q74 (Binary73.F2E2.boxFor q74) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots75 : ∀ s : Fin 7, Binary73.F1E5.test q75 (Binary73.F2E2.boxFor q75) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots76 : ∀ s : Fin 7, Binary73.F1E5.test q76 (Binary73.F2E2.boxFor q76) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots77 : ∀ s : Fin 7, Binary73.F1E5.test q77 (Binary73.F2E2.boxFor q77) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots78 : ∀ s : Fin 7, Binary73.F1E5.test q78 (Binary73.F2E2.boxFor q78) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots79 : ∀ s : Fin 7, Binary73.F1E5.test q79 (Binary73.F2E2.boxFor q79) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots80 : ∀ s : Fin 7, Binary73.F1E5.test q80 (Binary73.F2E2.boxFor q80) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots81 : ∀ s : Fin 7, Binary73.F1E5.test q81 (Binary73.F2E2.boxFor q81) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots82 : ∀ s : Fin 7, Binary73.F1E5.test q82 (Binary73.F2E2.boxFor q82) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots83 : ∀ s : Fin 7, Binary73.F1E5.test q83 (Binary73.F2E2.boxFor q83) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass6 (q : Binary73.F2E2.Key) (hq : q ∈ block6) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots72 s⟩
  · exact fun s => ⟨_,roots73 s⟩
  · exact fun s => ⟨_,roots74 s⟩
  · exact fun s => ⟨_,roots75 s⟩
  · exact fun s => ⟨_,roots76 s⟩
  · exact fun s => ⟨_,roots77 s⟩
  · exact fun s => ⟨_,roots78 s⟩
  · exact fun s => ⟨_,roots79 s⟩
  · exact fun s => ⟨_,roots80 s⟩
  · exact fun s => ⟨_,roots81 s⟩
  · exact fun s => ⟨_,roots82 s⟩
  · exact fun s => ⟨_,roots83 s⟩

#check Binary73.F1E6.roots72
#check Binary73.F1E6.roots73
#check Binary73.F1E6.roots74
#check Binary73.F1E6.roots75
#check Binary73.F1E6.roots76
#check Binary73.F1E6.roots77
#check Binary73.F1E6.roots78
#check Binary73.F1E6.roots79
#check Binary73.F1E6.roots80
#check Binary73.F1E6.roots81
#check Binary73.F1E6.roots82
#check Binary73.F1E6.roots83
#check Binary73.F1E6.pass6

#print axioms Binary73.F1E6.roots72
#print axioms Binary73.F1E6.roots73
#print axioms Binary73.F1E6.roots74
#print axioms Binary73.F1E6.roots75
#print axioms Binary73.F1E6.roots76
#print axioms Binary73.F1E6.roots77
#print axioms Binary73.F1E6.roots78
#print axioms Binary73.F1E6.roots79
#print axioms Binary73.F1E6.roots80
#print axioms Binary73.F1E6.roots81
#print axioms Binary73.F1E6.roots82
#print axioms Binary73.F1E6.roots83
#print axioms Binary73.F1E6.pass6

end Binary73.F1E6
