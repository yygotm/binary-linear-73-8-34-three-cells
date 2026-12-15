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

theorem cert1302 : Binary73.E8T0.Pass key1302 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,0,0,0,1,1,1],[3,0,3,3,3,0,0,0,1,4,0,0,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1302 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1302 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1303 : Binary73.E8T0.Pass key1303 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,0,0,0,1,1,1],[3,0,3,3,3,0,0,0,1,4,0,0,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1303 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1303 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1304 : Binary73.E8T0.Pass key1304 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,0,0,0,1,1,1],[3,0,3,3,3,0,0,0,1,4,0,0,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1304 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1304 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1305 : Binary73.E8T0.Pass key1305 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,0,0,0,1,1,1],[3,0,3,3,3,0,0,0,1,4,0,0,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1305 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1305 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1306 : Binary73.E8T0.Pass key1306 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,0,0,0,1,1,1],[1,4,0,0,3,0,0,0,3,0,3,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1306 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1306 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1307 : Binary73.E8T0.Pass key1307 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,0,0,0,1,1,1],[1,4,0,0,3,0,0,0,3,0,3,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1307 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1307 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1308 : Binary73.E8T0.Pass key1308 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,0,0,0,1,1,1],[1,4,0,0,3,0,0,0,3,0,3,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1308 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1308 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1309 : Binary73.E8T0.Pass key1309 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,0,0,0,1,1,1],[1,4,0,0,3,0,0,0,3,0,3,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1309 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1309 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1310 : Binary73.E8T0.Pass key1310 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,0,0,0,1,1,1,0,1,1,1],[3,0,3,3,1,4,0,0,3,0,0,0,3,0,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1310 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1310 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1311 : Binary73.E8T0.Pass key1311 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,0,0,0,1,1,1,0,1,1,1],[3,0,3,3,1,4,0,0,3,0,0,0,3,0,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1311 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1311 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1312 : Binary73.E8T0.Pass key1312 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,0,0,0,1,1,1,0,1,1,1],[3,0,3,3,1,4,0,0,3,0,0,0,3,0,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1312 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1312 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1313 : Binary73.E8T0.Pass key1313 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,0,0,0,1,1,1,0,1,1,1],[3,0,3,3,1,4,0,0,3,0,0,0,3,0,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1313 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1313 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1314 : Binary73.E8T0.Pass key1314 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,0,0,0,1,1,1,0,1,1,1],[1,4,0,0,3,0,3,3,3,0,0,0,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1314 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1314 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1315 : Binary73.E8T0.Pass key1315 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,0,0,0,1,1,1,0,1,1,1],[1,4,0,0,3,0,3,3,3,0,0,0,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1315 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1315 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1316 : Binary73.E8T0.Pass key1316 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,0,0,0,1,1,1,0,1,1,1],[1,4,0,0,3,0,3,3,3,0,0,0,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1316 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1316 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1317 : Binary73.E8T0.Pass key1317 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,0,0,0,1,1,1,0,1,1,1],[1,4,0,0,3,0,3,3,3,0,0,0,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1317 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1317 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1318 : Binary73.E8T0.Pass key1318 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0],[3,0,3,3,3,0,0,0,3,0,0,0,1,4,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1318 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1318 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1319 : Binary73.E8T0.Pass key1319 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0],[3,0,3,3,3,0,0,0,3,0,0,0,1,4,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1319 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1319 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1320 : Binary73.E8T0.Pass key1320 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0],[3,0,3,3,3,0,0,0,3,0,0,0,1,4,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1320 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1320 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1321 : Binary73.E8T0.Pass key1321 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0],[3,0,3,3,3,0,0,0,3,0,0,0,1,4,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1321 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1321 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1322 : Binary73.E8T0.Pass key1322 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0],[1,4,0,0,3,0,0,0,3,0,0,0,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1322 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1322 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1323 : Binary73.E8T0.Pass key1323 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0],[1,4,0,0,3,0,0,0,3,0,0,0,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1323 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1323 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1324 : Binary73.E8T0.Pass key1324 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0],[1,4,0,0,3,0,0,0,3,0,0,0,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1324 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1324 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1325 : Binary73.E8T0.Pass key1325 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,0,0,0,0,1,1,1,0,1,1,1,0,1,0,0],[1,4,0,0,3,0,0,0,3,0,0,0,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1325 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,1),(0,0,1),(0,0,1),(0,0,1),(1,1,1),(0,0,1),(1,1,1)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1325 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1326 : Binary73.E8T0.Pass key1326 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[2,1,1,1,0,1,0,0,0,1,0,0,0,1,0,0],[6,0,1,1,0,0,2,2,0,0,2,2,0,0,2,2],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1326 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1326 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1327 : Binary73.E8T0.Pass key1327 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[2,1,1,1,0,1,0,0,0,1,0,0,0,1,0,0],[6,0,1,1,0,0,2,2,0,0,2,2,0,0,2,2],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1327 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1327 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass48 (q : Binary73.F2E2.Key) (hq : q ∈ block48) : Binary73.E8T0.Pass q := by
  simp only [block48,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert1302
  · exact cert1303
  · exact cert1304
  · exact cert1305
  · exact cert1306
  · exact cert1307
  · exact cert1308
  · exact cert1309
  · exact cert1310
  · exact cert1311
  · exact cert1312
  · exact cert1313
  · exact cert1314
  · exact cert1315
  · exact cert1316
  · exact cert1317
  · exact cert1318
  · exact cert1319
  · exact cert1320
  · exact cert1321
  · exact cert1322
  · exact cert1323
  · exact cert1324
  · exact cert1325
  · exact cert1326
  · exact cert1327

#check Binary73.E8T0.cert1302
#check Binary73.E8T0.cert1303
#check Binary73.E8T0.cert1304
#check Binary73.E8T0.cert1305
#check Binary73.E8T0.cert1306
#check Binary73.E8T0.cert1307
#check Binary73.E8T0.cert1308
#check Binary73.E8T0.cert1309
#check Binary73.E8T0.cert1310
#check Binary73.E8T0.cert1311
#check Binary73.E8T0.cert1312
#check Binary73.E8T0.cert1313
#check Binary73.E8T0.cert1314
#check Binary73.E8T0.cert1315
#check Binary73.E8T0.cert1316
#check Binary73.E8T0.cert1317
#check Binary73.E8T0.cert1318
#check Binary73.E8T0.cert1319
#check Binary73.E8T0.cert1320
#check Binary73.E8T0.cert1321
#check Binary73.E8T0.cert1322
#check Binary73.E8T0.cert1323
#check Binary73.E8T0.cert1324
#check Binary73.E8T0.cert1325
#check Binary73.E8T0.cert1326
#check Binary73.E8T0.cert1327
#check Binary73.E8T0.pass48

#print axioms Binary73.E8T0.cert1302
#print axioms Binary73.E8T0.cert1303
#print axioms Binary73.E8T0.cert1304
#print axioms Binary73.E8T0.cert1305
#print axioms Binary73.E8T0.cert1306
#print axioms Binary73.E8T0.cert1307
#print axioms Binary73.E8T0.cert1308
#print axioms Binary73.E8T0.cert1309
#print axioms Binary73.E8T0.cert1310
#print axioms Binary73.E8T0.cert1311
#print axioms Binary73.E8T0.cert1312
#print axioms Binary73.E8T0.cert1313
#print axioms Binary73.E8T0.cert1314
#print axioms Binary73.E8T0.cert1315
#print axioms Binary73.E8T0.cert1316
#print axioms Binary73.E8T0.cert1317
#print axioms Binary73.E8T0.cert1318
#print axioms Binary73.E8T0.cert1319
#print axioms Binary73.E8T0.cert1320
#print axioms Binary73.E8T0.cert1321
#print axioms Binary73.E8T0.cert1322
#print axioms Binary73.E8T0.cert1323
#print axioms Binary73.E8T0.cert1324
#print axioms Binary73.E8T0.cert1325
#print axioms Binary73.E8T0.cert1326
#print axioms Binary73.E8T0.cert1327
#print axioms Binary73.E8T0.pass48

end Binary73.E8T0
