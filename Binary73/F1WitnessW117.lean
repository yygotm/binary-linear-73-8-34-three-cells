import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F1KeysE117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots264 : ∀ s : Fin 7, Binary73.F1E5.test q264 (Binary73.F2E2.boxFor q264) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots265 : ∀ s : Fin 7, Binary73.F1E5.test q265 (Binary73.F2E2.boxFor q265) s
    ((![(0,8),(0,7),(0,7),(0,7),(0,8),(0,8),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots266 : ∀ s : Fin 7, Binary73.F1E5.test q266 (Binary73.F2E2.boxFor q266) s
    ((![(0,8),(0,7),(0,7),(0,7),(0,8),(0,8),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots267 : ∀ s : Fin 7, Binary73.F1E5.test q267 (Binary73.F2E2.boxFor q267) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots268 : ∀ s : Fin 7, Binary73.F1E5.test q268 (Binary73.F2E2.boxFor q268) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots269 : ∀ s : Fin 7, Binary73.F1E5.test q269 (Binary73.F2E2.boxFor q269) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots270 : ∀ s : Fin 7, Binary73.F1E5.test q270 (Binary73.F2E2.boxFor q270) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots271 : ∀ s : Fin 7, Binary73.F1E5.test q271 (Binary73.F2E2.boxFor q271) s
    ((![(0,8),(0,7),(0,7),(0,7),(0,8),(0,8),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots272 : ∀ s : Fin 7, Binary73.F1E5.test q272 (Binary73.F2E2.boxFor q272) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots273 : ∀ s : Fin 7, Binary73.F1E5.test q273 (Binary73.F2E2.boxFor q273) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots274 : ∀ s : Fin 7, Binary73.F1E5.test q274 (Binary73.F2E2.boxFor q274) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots275 : ∀ s : Fin 7, Binary73.F1E5.test q275 (Binary73.F2E2.boxFor q275) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass22 (q : Binary73.F2E2.Key) (hq : q ∈ block22) :
    Binary73.F1E5.Certified q (Binary73.F2E2.boxFor q) := by
  simp only [block22,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun s => ⟨_,roots264 s⟩
  · exact fun s => ⟨_,roots265 s⟩
  · exact fun s => ⟨_,roots266 s⟩
  · exact fun s => ⟨_,roots267 s⟩
  · exact fun s => ⟨_,roots268 s⟩
  · exact fun s => ⟨_,roots269 s⟩
  · exact fun s => ⟨_,roots270 s⟩
  · exact fun s => ⟨_,roots271 s⟩
  · exact fun s => ⟨_,roots272 s⟩
  · exact fun s => ⟨_,roots273 s⟩
  · exact fun s => ⟨_,roots274 s⟩
  · exact fun s => ⟨_,roots275 s⟩

#check Binary73.F1E6.roots264
#check Binary73.F1E6.roots265
#check Binary73.F1E6.roots266
#check Binary73.F1E6.roots267
#check Binary73.F1E6.roots268
#check Binary73.F1E6.roots269
#check Binary73.F1E6.roots270
#check Binary73.F1E6.roots271
#check Binary73.F1E6.roots272
#check Binary73.F1E6.roots273
#check Binary73.F1E6.roots274
#check Binary73.F1E6.roots275
#check Binary73.F1E6.pass22

#print axioms Binary73.F1E6.roots264
#print axioms Binary73.F1E6.roots265
#print axioms Binary73.F1E6.roots266
#print axioms Binary73.F1E6.roots267
#print axioms Binary73.F1E6.roots268
#print axioms Binary73.F1E6.roots269
#print axioms Binary73.F1E6.roots270
#print axioms Binary73.F1E6.roots271
#print axioms Binary73.F1E6.roots272
#print axioms Binary73.F1E6.roots273
#print axioms Binary73.F1E6.roots274
#print axioms Binary73.F1E6.roots275
#print axioms Binary73.F1E6.pass22

end Binary73.F1E6
