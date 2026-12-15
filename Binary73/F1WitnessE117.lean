import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysA117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots48 : ∀ s : Fin 7, Binary73.F1E5.test q48 (Binary73.F2E2.boxFor q48) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots49 : ∀ s : Fin 7, Binary73.F1E5.test q49 (Binary73.F2E2.boxFor q49) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots50 : ∀ s : Fin 7, Binary73.F1E5.test q50 (Binary73.F2E2.boxFor q50) s
    ((![(0,12),(0,9),(0,9),(0,9),(0,12),(0,12),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots51 : ∀ s : Fin 7, Binary73.F1E5.test q51 (Binary73.F2E2.boxFor q51) s
    ((![(0,12),(0,9),(0,9),(0,9),(0,12),(0,12),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots52 : ∀ s : Fin 7, Binary73.F1E5.test q52 (Binary73.F2E2.boxFor q52) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots53 : ∀ s : Fin 7, Binary73.F1E5.test q53 (Binary73.F2E2.boxFor q53) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots54 : ∀ s : Fin 7, Binary73.F1E5.test q54 (Binary73.F2E2.boxFor q54) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots55 : ∀ s : Fin 7, Binary73.F1E5.test q55 (Binary73.F2E2.boxFor q55) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots56 : ∀ s : Fin 7, Binary73.F1E5.test q56 (Binary73.F2E2.boxFor q56) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots57 : ∀ s : Fin 7, Binary73.F1E5.test q57 (Binary73.F2E2.boxFor q57) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots58 : ∀ s : Fin 7, Binary73.F1E5.test q58 (Binary73.F2E2.boxFor q58) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots59 : ∀ s : Fin 7, Binary73.F1E5.test q59 (Binary73.F2E2.boxFor q59) s
    ((![(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass4 (q : Binary73.F2E2.Key) (hq : q ∈ block4) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots48 s⟩
  · exact fun s => ⟨_,roots49 s⟩
  · exact fun s => ⟨_,roots50 s⟩
  · exact fun s => ⟨_,roots51 s⟩
  · exact fun s => ⟨_,roots52 s⟩
  · exact fun s => ⟨_,roots53 s⟩
  · exact fun s => ⟨_,roots54 s⟩
  · exact fun s => ⟨_,roots55 s⟩
  · exact fun s => ⟨_,roots56 s⟩
  · exact fun s => ⟨_,roots57 s⟩
  · exact fun s => ⟨_,roots58 s⟩
  · exact fun s => ⟨_,roots59 s⟩

#check Binary73.F1E6.roots48
#check Binary73.F1E6.roots49
#check Binary73.F1E6.roots50
#check Binary73.F1E6.roots51
#check Binary73.F1E6.roots52
#check Binary73.F1E6.roots53
#check Binary73.F1E6.roots54
#check Binary73.F1E6.roots55
#check Binary73.F1E6.roots56
#check Binary73.F1E6.roots57
#check Binary73.F1E6.roots58
#check Binary73.F1E6.roots59
#check Binary73.F1E6.pass4

#print axioms Binary73.F1E6.roots48
#print axioms Binary73.F1E6.roots49
#print axioms Binary73.F1E6.roots50
#print axioms Binary73.F1E6.roots51
#print axioms Binary73.F1E6.roots52
#print axioms Binary73.F1E6.roots53
#print axioms Binary73.F1E6.roots54
#print axioms Binary73.F1E6.roots55
#print axioms Binary73.F1E6.roots56
#print axioms Binary73.F1E6.roots57
#print axioms Binary73.F1E6.roots58
#print axioms Binary73.F1E6.roots59
#print axioms Binary73.F1E6.pass4

end Binary73.F1E6
