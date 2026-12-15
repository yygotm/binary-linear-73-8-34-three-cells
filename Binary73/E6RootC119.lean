import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysA119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem empty215 : Binary73.F2E2.boxFor q215 4 = [] := by decide +kernel
theorem empty216 : Binary73.F2E2.boxFor q216 4 = [] := by decide +kernel
theorem empty217 : Binary73.F2E2.boxFor q217 4 = [] := by decide +kernel
theorem empty218 : Binary73.F2E2.boxFor q218 4 = [] := by decide +kernel
theorem empty220 : Binary73.F2E2.boxFor q220 4 = [] := by decide +kernel
theorem empty222 : Binary73.F2E2.boxFor q222 4 = [] := by decide +kernel
theorem empty258 : Binary73.F2E2.boxFor q258 4 = [] := by decide +kernel
theorem empty259 : Binary73.F2E2.boxFor q259 4 = [] := by decide +kernel
theorem empty261 : Binary73.F2E2.boxFor q261 4 = [] := by decide +kernel
theorem empty262 : Binary73.F2E2.boxFor q262 4 = [] := by decide +kernel
theorem empty263 : Binary73.F2E2.boxFor q263 4 = [] := by decide +kernel
theorem empty264 : Binary73.F2E2.boxFor q264 4 = [] := by decide +kernel
theorem empty267 : Binary73.F2E2.boxFor q267 4 = [] := by decide +kernel
theorem empty268 : Binary73.F2E2.boxFor q268 4 = [] := by decide +kernel
theorem empty276 : Binary73.F2E2.boxFor q276 4 = [] := by decide +kernel
theorem empty277 : Binary73.F2E2.boxFor q277 4 = [] := by decide +kernel
theorem empty279 : Binary73.F2E2.boxFor q279 4 = [] := by decide +kernel
theorem empty280 : Binary73.F2E2.boxFor q280 4 = [] := by decide +kernel
theorem empty281 : Binary73.F2E2.boxFor q281 4 = [] := by decide +kernel
theorem empty282 : Binary73.F2E2.boxFor q282 4 = [] := by decide +kernel
theorem empty283 : Binary73.F2E2.boxFor q283 4 = [] := by decide +kernel
theorem empty284 : Binary73.F2E2.boxFor q284 4 = [] := by decide +kernel
theorem empty285 : Binary73.F2E2.boxFor q285 4 = [] := by decide +kernel
theorem empty286 : Binary73.F2E2.boxFor q286 4 = [] := by decide +kernel
theorem empty288 : Binary73.F2E2.boxFor q288 4 = [] := by decide +kernel

theorem pass2 (q : Binary73.F2E2.Key) (hq : q ∈ block2) : Pass q := by
  simp only [block2,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty215
  · exact Or.inl empty216
  · exact Or.inl empty217
  · exact Or.inl empty218
  · exact Or.inl empty220
  · exact Or.inl empty222
  · exact Or.inl empty258
  · exact Or.inl empty259
  · exact Or.inl empty261
  · exact Or.inl empty262
  · exact Or.inl empty263
  · exact Or.inl empty264
  · exact Or.inl empty267
  · exact Or.inl empty268
  · exact Or.inl empty276
  · exact Or.inl empty277
  · exact Or.inl empty279
  · exact Or.inl empty280
  · exact Or.inl empty281
  · exact Or.inl empty282
  · exact Or.inl empty283
  · exact Or.inl empty284
  · exact Or.inl empty285
  · exact Or.inl empty286
  · exact Or.inl empty288

#check Binary73.E6T2.empty215
#check Binary73.E6T2.empty216
#check Binary73.E6T2.empty217
#check Binary73.E6T2.empty218
#check Binary73.E6T2.empty220
#check Binary73.E6T2.empty222
#check Binary73.E6T2.empty258
#check Binary73.E6T2.empty259
#check Binary73.E6T2.empty261
#check Binary73.E6T2.empty262
#check Binary73.E6T2.empty263
#check Binary73.E6T2.empty264
#check Binary73.E6T2.empty267
#check Binary73.E6T2.empty268
#check Binary73.E6T2.empty276
#check Binary73.E6T2.empty277
#check Binary73.E6T2.empty279
#check Binary73.E6T2.empty280
#check Binary73.E6T2.empty281
#check Binary73.E6T2.empty282
#check Binary73.E6T2.empty283
#check Binary73.E6T2.empty284
#check Binary73.E6T2.empty285
#check Binary73.E6T2.empty286
#check Binary73.E6T2.empty288
#check Binary73.E6T2.pass2

#print axioms Binary73.E6T2.empty215
#print axioms Binary73.E6T2.empty216
#print axioms Binary73.E6T2.empty217
#print axioms Binary73.E6T2.empty218
#print axioms Binary73.E6T2.empty220
#print axioms Binary73.E6T2.empty222
#print axioms Binary73.E6T2.empty258
#print axioms Binary73.E6T2.empty259
#print axioms Binary73.E6T2.empty261
#print axioms Binary73.E6T2.empty262
#print axioms Binary73.E6T2.empty263
#print axioms Binary73.E6T2.empty264
#print axioms Binary73.E6T2.empty267
#print axioms Binary73.E6T2.empty268
#print axioms Binary73.E6T2.empty276
#print axioms Binary73.E6T2.empty277
#print axioms Binary73.E6T2.empty279
#print axioms Binary73.E6T2.empty280
#print axioms Binary73.E6T2.empty281
#print axioms Binary73.E6T2.empty282
#print axioms Binary73.E6T2.empty283
#print axioms Binary73.E6T2.empty284
#print axioms Binary73.E6T2.empty285
#print axioms Binary73.E6T2.empty286
#print axioms Binary73.E6T2.empty288
#print axioms Binary73.E6T2.pass2

end Binary73.E6T2
