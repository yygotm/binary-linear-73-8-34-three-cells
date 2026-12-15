import Binary73.E8KeysE121
import Binary73.E8Profile121
import Binary73.E8Test121
import Binary73.F2Roots101
import Binary73.F2Check101
import Binary73.F4Bounds89
import Binary73.F4Frame89

namespace Binary73.E8T0
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem cert1278 : Binary73.E8T0.Pass key1278 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1279 : Binary73.E8T0.Pass key1279 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1280 : Binary73.E8T0.Pass key1280 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,0,1,1,0,2,0,0,1,1,0,0],[6,0,0,0,1,1,2,2,1,1,0,0,2,2,1,1],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1280 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1280 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1281 : Binary73.E8T0.Pass key1281 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,0,1,1,0,2,0,0,1,1,0,0],[6,0,0,0,1,1,2,2,1,1,0,0,2,2,1,1],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1281 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1281 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1282 : Binary73.E8T0.Pass key1282 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1283 : Binary73.E8T0.Pass key1283 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1284 : Binary73.E8T0.Pass key1284 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1285 : Binary73.E8T0.Pass key1285 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1286 : Binary73.E8T0.Pass key1286 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,2,0,0,0,0,1,1],[6,0,0,0,2,2,1,1,1,1,0,0,1,1,2,2],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1286 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1286 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1287 : Binary73.E8T0.Pass key1287 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,2,0,0,0,0,1,1],[6,0,0,0,2,2,1,1,1,1,0,0,1,1,2,2],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1287 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1287 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1288 : Binary73.E8T0.Pass key1288 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1289 : Binary73.E8T0.Pass key1289 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1290 : Binary73.E8T0.Pass key1290 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1291 : Binary73.E8T0.Pass key1291 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1292 : Binary73.E8T0.Pass key1292 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,2,0,0,0,0,1,1],[6,0,0,0,2,2,1,1,0,0,1,1,2,2,1,1],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1292 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1292 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1293 : Binary73.E8T0.Pass key1293 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,2,0,0,0,0,1,1],[6,0,0,0,2,2,1,1,0,0,1,1,2,2,1,1],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1293 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1293 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1294 : Binary73.E8T0.Pass key1294 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1295 : Binary73.E8T0.Pass key1295 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1296 : Binary73.E8T0.Pass key1296 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1297 : Binary73.E8T0.Pass key1297 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1298 : Binary73.E8T0.Pass key1298 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,2,0,0,1,1,0,0],[6,0,0,0,1,1,2,2,0,0,1,1,1,1,2,2],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1298 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1298 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1299 : Binary73.E8T0.Pass key1299 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,2,0,0,1,1,0,0],[6,0,0,0,1,1,2,2,0,0,1,1,1,1,2,2],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1299 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1299 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1300 : Binary73.E8T0.Pass key1300 := Or.inl ⟨4,by decide +kernel⟩

theorem cert1301 : Binary73.E8T0.Pass key1301 := Or.inl ⟨4,by decide +kernel⟩

theorem pass47 (q : Binary73.F2E2.Key) (hq : q ∈ block47) : Binary73.E8T0.Pass q := by
  simp only [block47,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert1278
  · exact cert1279
  · exact cert1280
  · exact cert1281
  · exact cert1282
  · exact cert1283
  · exact cert1284
  · exact cert1285
  · exact cert1286
  · exact cert1287
  · exact cert1288
  · exact cert1289
  · exact cert1290
  · exact cert1291
  · exact cert1292
  · exact cert1293
  · exact cert1294
  · exact cert1295
  · exact cert1296
  · exact cert1297
  · exact cert1298
  · exact cert1299
  · exact cert1300
  · exact cert1301

#check Binary73.E8T0.cert1278
#check Binary73.E8T0.cert1279
#check Binary73.E8T0.cert1280
#check Binary73.E8T0.cert1281
#check Binary73.E8T0.cert1282
#check Binary73.E8T0.cert1283
#check Binary73.E8T0.cert1284
#check Binary73.E8T0.cert1285
#check Binary73.E8T0.cert1286
#check Binary73.E8T0.cert1287
#check Binary73.E8T0.cert1288
#check Binary73.E8T0.cert1289
#check Binary73.E8T0.cert1290
#check Binary73.E8T0.cert1291
#check Binary73.E8T0.cert1292
#check Binary73.E8T0.cert1293
#check Binary73.E8T0.cert1294
#check Binary73.E8T0.cert1295
#check Binary73.E8T0.cert1296
#check Binary73.E8T0.cert1297
#check Binary73.E8T0.cert1298
#check Binary73.E8T0.cert1299
#check Binary73.E8T0.cert1300
#check Binary73.E8T0.cert1301
#check Binary73.E8T0.pass47

#print axioms Binary73.E8T0.cert1278
#print axioms Binary73.E8T0.cert1279
#print axioms Binary73.E8T0.cert1280
#print axioms Binary73.E8T0.cert1281
#print axioms Binary73.E8T0.cert1282
#print axioms Binary73.E8T0.cert1283
#print axioms Binary73.E8T0.cert1284
#print axioms Binary73.E8T0.cert1285
#print axioms Binary73.E8T0.cert1286
#print axioms Binary73.E8T0.cert1287
#print axioms Binary73.E8T0.cert1288
#print axioms Binary73.E8T0.cert1289
#print axioms Binary73.E8T0.cert1290
#print axioms Binary73.E8T0.cert1291
#print axioms Binary73.E8T0.cert1292
#print axioms Binary73.E8T0.cert1293
#print axioms Binary73.E8T0.cert1294
#print axioms Binary73.E8T0.cert1295
#print axioms Binary73.E8T0.cert1296
#print axioms Binary73.E8T0.cert1297
#print axioms Binary73.E8T0.cert1298
#print axioms Binary73.E8T0.cert1299
#print axioms Binary73.E8T0.cert1300
#print axioms Binary73.E8T0.cert1301
#print axioms Binary73.E8T0.pass47

end Binary73.E8T0
