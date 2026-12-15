import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysA117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots36 : ∀ s : Fin 7, Binary73.F1E5.test q36 (Binary73.F2E2.boxFor q36) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots37 : ∀ s : Fin 7, Binary73.F1E5.test q37 (Binary73.F2E2.boxFor q37) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots38 : ∀ s : Fin 7, Binary73.F1E5.test q38 (Binary73.F2E2.boxFor q38) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots39 : ∀ s : Fin 7, Binary73.F1E5.test q39 (Binary73.F2E2.boxFor q39) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots40 : ∀ s : Fin 7, Binary73.F1E5.test q40 (Binary73.F2E2.boxFor q40) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots41 : ∀ s : Fin 7, Binary73.F1E5.test q41 (Binary73.F2E2.boxFor q41) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots42 : ∀ s : Fin 7, Binary73.F1E5.test q42 (Binary73.F2E2.boxFor q42) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots43 : ∀ s : Fin 7, Binary73.F1E5.test q43 (Binary73.F2E2.boxFor q43) s
    ((![(0,6),(0,6),(0,6),(0,6),(0,6),(0,6),(0,6)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots44 : ∀ s : Fin 7, Binary73.F1E5.test q44 (Binary73.F2E2.boxFor q44) s
    ((![(0,12),(0,9),(0,9),(0,9),(0,12),(0,12),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots45 : ∀ s : Fin 7, Binary73.F1E5.test q45 (Binary73.F2E2.boxFor q45) s
    ((![(0,12),(0,9),(0,9),(0,9),(0,12),(0,12),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots46 : ∀ s : Fin 7, Binary73.F1E5.test q46 (Binary73.F2E2.boxFor q46) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots47 : ∀ s : Fin 7, Binary73.F1E5.test q47 (Binary73.F2E2.boxFor q47) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass3 (q : Binary73.F2E2.Key) (hq : q ∈ block3) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots36 s⟩
  · exact fun s => ⟨_,roots37 s⟩
  · exact fun s => ⟨_,roots38 s⟩
  · exact fun s => ⟨_,roots39 s⟩
  · exact fun s => ⟨_,roots40 s⟩
  · exact fun s => ⟨_,roots41 s⟩
  · exact fun s => ⟨_,roots42 s⟩
  · exact fun s => ⟨_,roots43 s⟩
  · exact fun s => ⟨_,roots44 s⟩
  · exact fun s => ⟨_,roots45 s⟩
  · exact fun s => ⟨_,roots46 s⟩
  · exact fun s => ⟨_,roots47 s⟩

#check Binary73.F1E6.roots36
#check Binary73.F1E6.roots37
#check Binary73.F1E6.roots38
#check Binary73.F1E6.roots39
#check Binary73.F1E6.roots40
#check Binary73.F1E6.roots41
#check Binary73.F1E6.roots42
#check Binary73.F1E6.roots43
#check Binary73.F1E6.roots44
#check Binary73.F1E6.roots45
#check Binary73.F1E6.roots46
#check Binary73.F1E6.roots47
#check Binary73.F1E6.pass3

#print axioms Binary73.F1E6.roots36
#print axioms Binary73.F1E6.roots37
#print axioms Binary73.F1E6.roots38
#print axioms Binary73.F1E6.roots39
#print axioms Binary73.F1E6.roots40
#print axioms Binary73.F1E6.roots41
#print axioms Binary73.F1E6.roots42
#print axioms Binary73.F1E6.roots43
#print axioms Binary73.F1E6.roots44
#print axioms Binary73.F1E6.roots45
#print axioms Binary73.F1E6.roots46
#print axioms Binary73.F1E6.roots47
#print axioms Binary73.F1E6.pass3

end Binary73.F1E6
