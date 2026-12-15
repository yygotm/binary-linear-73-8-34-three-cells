import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysA119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem empty289 : Binary73.F2E2.boxFor q289 4 = [] := by decide +kernel
theorem empty298 : Binary73.F2E2.boxFor q298 4 = [] := by decide +kernel
theorem empty299 : Binary73.F2E2.boxFor q299 4 = [] := by decide +kernel
theorem empty301 : Binary73.F2E2.boxFor q301 4 = [] := by decide +kernel
theorem empty302 : Binary73.F2E2.boxFor q302 4 = [] := by decide +kernel
theorem empty303 : Binary73.F2E2.boxFor q303 4 = [] := by decide +kernel
theorem empty304 : Binary73.F2E2.boxFor q304 4 = [] := by decide +kernel
theorem empty307 : Binary73.F2E2.boxFor q307 4 = [] := by decide +kernel
theorem empty308 : Binary73.F2E2.boxFor q308 4 = [] := by decide +kernel
theorem empty319 : Binary73.F2E2.boxFor q319 4 = [] := by decide +kernel
theorem empty320 : Binary73.F2E2.boxFor q320 4 = [] := by decide +kernel
theorem empty321 : Binary73.F2E2.boxFor q321 4 = [] := by decide +kernel
theorem empty322 : Binary73.F2E2.boxFor q322 4 = [] := by decide +kernel
theorem empty327 : Binary73.F2E2.boxFor q327 4 = [] := by decide +kernel
theorem empty328 : Binary73.F2E2.boxFor q328 4 = [] := by decide +kernel
theorem empty329 : Binary73.F2E2.boxFor q329 4 = [] := by decide +kernel
theorem empty330 : Binary73.F2E2.boxFor q330 4 = [] := by decide +kernel
theorem empty335 : Binary73.F2E2.boxFor q335 4 = [] := by decide +kernel
theorem empty336 : Binary73.F2E2.boxFor q336 4 = [] := by decide +kernel
theorem empty337 : Binary73.F2E2.boxFor q337 4 = [] := by decide +kernel
theorem empty338 : Binary73.F2E2.boxFor q338 4 = [] := by decide +kernel
theorem empty339 : Binary73.F2E2.boxFor q339 4 = [] := by decide +kernel
theorem empty340 : Binary73.F2E2.boxFor q340 4 = [] := by decide +kernel
theorem empty341 : Binary73.F2E2.boxFor q341 4 = [] := by decide +kernel
theorem empty342 : Binary73.F2E2.boxFor q342 4 = [] := by decide +kernel

theorem pass3 (q : Binary73.F2E2.Key) (hq : q ∈ block3) : Pass q := by
  simp only [block3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty289
  · exact Or.inl empty298
  · exact Or.inl empty299
  · exact Or.inl empty301
  · exact Or.inl empty302
  · exact Or.inl empty303
  · exact Or.inl empty304
  · exact Or.inl empty307
  · exact Or.inl empty308
  · exact Or.inl empty319
  · exact Or.inl empty320
  · exact Or.inl empty321
  · exact Or.inl empty322
  · exact Or.inl empty327
  · exact Or.inl empty328
  · exact Or.inl empty329
  · exact Or.inl empty330
  · exact Or.inl empty335
  · exact Or.inl empty336
  · exact Or.inl empty337
  · exact Or.inl empty338
  · exact Or.inl empty339
  · exact Or.inl empty340
  · exact Or.inl empty341
  · exact Or.inl empty342

#check Binary73.E6T2.empty289
#check Binary73.E6T2.empty298
#check Binary73.E6T2.empty299
#check Binary73.E6T2.empty301
#check Binary73.E6T2.empty302
#check Binary73.E6T2.empty303
#check Binary73.E6T2.empty304
#check Binary73.E6T2.empty307
#check Binary73.E6T2.empty308
#check Binary73.E6T2.empty319
#check Binary73.E6T2.empty320
#check Binary73.E6T2.empty321
#check Binary73.E6T2.empty322
#check Binary73.E6T2.empty327
#check Binary73.E6T2.empty328
#check Binary73.E6T2.empty329
#check Binary73.E6T2.empty330
#check Binary73.E6T2.empty335
#check Binary73.E6T2.empty336
#check Binary73.E6T2.empty337
#check Binary73.E6T2.empty338
#check Binary73.E6T2.empty339
#check Binary73.E6T2.empty340
#check Binary73.E6T2.empty341
#check Binary73.E6T2.empty342
#check Binary73.E6T2.pass3

#print axioms Binary73.E6T2.empty289
#print axioms Binary73.E6T2.empty298
#print axioms Binary73.E6T2.empty299
#print axioms Binary73.E6T2.empty301
#print axioms Binary73.E6T2.empty302
#print axioms Binary73.E6T2.empty303
#print axioms Binary73.E6T2.empty304
#print axioms Binary73.E6T2.empty307
#print axioms Binary73.E6T2.empty308
#print axioms Binary73.E6T2.empty319
#print axioms Binary73.E6T2.empty320
#print axioms Binary73.E6T2.empty321
#print axioms Binary73.E6T2.empty322
#print axioms Binary73.E6T2.empty327
#print axioms Binary73.E6T2.empty328
#print axioms Binary73.E6T2.empty329
#print axioms Binary73.E6T2.empty330
#print axioms Binary73.E6T2.empty335
#print axioms Binary73.E6T2.empty336
#print axioms Binary73.E6T2.empty337
#print axioms Binary73.E6T2.empty338
#print axioms Binary73.E6T2.empty339
#print axioms Binary73.E6T2.empty340
#print axioms Binary73.E6T2.empty341
#print axioms Binary73.E6T2.empty342
#print axioms Binary73.E6T2.pass3

end Binary73.E6T2
