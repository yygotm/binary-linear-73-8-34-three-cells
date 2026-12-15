import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysF117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots300 : ∀ s : Fin 7, Binary73.F1E5.test q300 (Binary73.F2E2.boxFor q300) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots301 : ∀ s : Fin 7, Binary73.F1E5.test q301 (Binary73.F2E2.boxFor q301) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots302 : ∀ s : Fin 7, Binary73.F1E5.test q302 (Binary73.F2E2.boxFor q302) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots303 : ∀ s : Fin 7, Binary73.F1E5.test q303 (Binary73.F2E2.boxFor q303) s
    ((![(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots304 : ∀ s : Fin 7, Binary73.F1E5.test q304 (Binary73.F2E2.boxFor q304) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots305 : ∀ s : Fin 7, Binary73.F1E5.test q305 (Binary73.F2E2.boxFor q305) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots306 : ∀ s : Fin 7, Binary73.F1E5.test q306 (Binary73.F2E2.boxFor q306) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots307 : ∀ s : Fin 7, Binary73.F1E5.test q307 (Binary73.F2E2.boxFor q307) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots308 : ∀ s : Fin 7, Binary73.F1E5.test q308 (Binary73.F2E2.boxFor q308) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots309 : ∀ s : Fin 7, Binary73.F1E5.test q309 (Binary73.F2E2.boxFor q309) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots310 : ∀ s : Fin 7, Binary73.F1E5.test q310 (Binary73.F2E2.boxFor q310) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots311 : ∀ s : Fin 7, Binary73.F1E5.test q311 (Binary73.F2E2.boxFor q311) s
    ((![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass25 (q : Binary73.F2E2.Key) (hq : q ∈ block25) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block25,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots300 s⟩
  · exact fun s => ⟨_,roots301 s⟩
  · exact fun s => ⟨_,roots302 s⟩
  · exact fun s => ⟨_,roots303 s⟩
  · exact fun s => ⟨_,roots304 s⟩
  · exact fun s => ⟨_,roots305 s⟩
  · exact fun s => ⟨_,roots306 s⟩
  · exact fun s => ⟨_,roots307 s⟩
  · exact fun s => ⟨_,roots308 s⟩
  · exact fun s => ⟨_,roots309 s⟩
  · exact fun s => ⟨_,roots310 s⟩
  · exact fun s => ⟨_,roots311 s⟩

#check Binary73.F1E6.roots300
#check Binary73.F1E6.roots301
#check Binary73.F1E6.roots302
#check Binary73.F1E6.roots303
#check Binary73.F1E6.roots304
#check Binary73.F1E6.roots305
#check Binary73.F1E6.roots306
#check Binary73.F1E6.roots307
#check Binary73.F1E6.roots308
#check Binary73.F1E6.roots309
#check Binary73.F1E6.roots310
#check Binary73.F1E6.roots311
#check Binary73.F1E6.pass25

#print axioms Binary73.F1E6.roots300
#print axioms Binary73.F1E6.roots301
#print axioms Binary73.F1E6.roots302
#print axioms Binary73.F1E6.roots303
#print axioms Binary73.F1E6.roots304
#print axioms Binary73.F1E6.roots305
#print axioms Binary73.F1E6.roots306
#print axioms Binary73.F1E6.roots307
#print axioms Binary73.F1E6.roots308
#print axioms Binary73.F1E6.roots309
#print axioms Binary73.F1E6.roots310
#print axioms Binary73.F1E6.roots311
#print axioms Binary73.F1E6.pass25

end Binary73.F1E6
