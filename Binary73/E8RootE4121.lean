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

theorem cert1196 : Binary73.E8T0.Pass key1196 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1196 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1196 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1197 : Binary73.E8T0.Pass key1197 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1197 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1197 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1198 : Binary73.E8T0.Pass key1198 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1198 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1198 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1199 : Binary73.E8T0.Pass key1199 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1199 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1199 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1200 : Binary73.E8T0.Pass key1200 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1200 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1200 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1201 : Binary73.E8T0.Pass key1201 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1201 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1201 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1202 : Binary73.E8T0.Pass key1202 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1202 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1202 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1203 : Binary73.E8T0.Pass key1203 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1203 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1203 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1204 : Binary73.E8T0.Pass key1204 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[1,1,0,0,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1204 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1204 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1205 : Binary73.E8T0.Pass key1205 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[1,1,0,0,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1205 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1205 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1206 : Binary73.E8T0.Pass key1206 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[1,1,0,0,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1206 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1206 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1207 : Binary73.E8T0.Pass key1207 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[1,1,0,0,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1207 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1207 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1208 : Binary73.E8T0.Pass key1208 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[1,1,0,0,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1208 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1208 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1209 : Binary73.E8T0.Pass key1209 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[1,1,0,0,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1209 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1209 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1210 : Binary73.E8T0.Pass key1210 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[1,1,0,0,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1210 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1210 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1211 : Binary73.E8T0.Pass key1211 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1],[1,1,0,0,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1211 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1211 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1212 : Binary73.E8T0.Pass key1212 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,0,1,0,1,1,0,0,0,0,0],[6,0,1,1,0,0,2,2,0,0,2,2,0,0,2,2],[0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1212 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1212 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1213 : Binary73.E8T0.Pass key1213 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,0,1,0,1,1,0,0,0,0,0],[6,0,1,1,0,0,2,2,0,0,2,2,0,0,2,2],[0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1213 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1213 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1214 : Binary73.E8T0.Pass key1214 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,0,1,0,1,1,0,0,0,0,0],[6,0,1,1,2,2,0,0,0,0,2,2,2,2,0,0],[0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1214 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1214 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1215 : Binary73.E8T0.Pass key1215 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,0,1,0,1,1,0,0,0,0,0],[6,0,1,1,2,2,0,0,0,0,2,2,2,2,0,0],[0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1215 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1215 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1216 : Binary73.E8T0.Pass key1216 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,0,1,0,1,1,0,0,0,0,0],[6,0,1,1,0,0,2,2,2,2,0,0,2,2,0,0],[0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1216 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1216 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1217 : Binary73.E8T0.Pass key1217 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,0,1,0,1,1,0,0,0,0,0],[6,0,1,1,0,0,2,2,2,2,0,0,2,2,0,0],[0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1217 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1217 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1218 : Binary73.E8T0.Pass key1218 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,0,1,0,1,1,0,0,0,0,0],[6,0,1,1,2,2,0,0,2,2,0,0,0,0,2,2],[0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1218 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1218 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1219 : Binary73.E8T0.Pass key1219 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,0,1,0,1,1,0,0,0,0,0],[6,0,1,1,2,2,0,0,2,2,0,0,0,0,2,2],[0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1219 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1219 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1220 : Binary73.E8T0.Pass key1220 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,1,1,0,0],[3,0,0,3,0,0,3,3,1,1,0,0,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1220 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1220 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1221 : Binary73.E8T0.Pass key1221 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,1,1,0,0],[3,0,0,3,0,0,3,3,1,1,0,0,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1221 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1221 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1222 : Binary73.E8T0.Pass key1222 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,1,1,0,0],[3,0,0,3,0,0,3,3,1,1,0,0,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1222 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1222 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1223 : Binary73.E8T0.Pass key1223 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,0,1,0,1,1,0,1,1,0,0],[3,0,0,3,0,0,3,3,1,1,0,0,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1223 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1223 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass44 (q : Binary73.F2E2.Key) (hq : q ∈ block44) : Binary73.E8T0.Pass q := by
  simp only [block44,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert1196
  · exact cert1197
  · exact cert1198
  · exact cert1199
  · exact cert1200
  · exact cert1201
  · exact cert1202
  · exact cert1203
  · exact cert1204
  · exact cert1205
  · exact cert1206
  · exact cert1207
  · exact cert1208
  · exact cert1209
  · exact cert1210
  · exact cert1211
  · exact cert1212
  · exact cert1213
  · exact cert1214
  · exact cert1215
  · exact cert1216
  · exact cert1217
  · exact cert1218
  · exact cert1219
  · exact cert1220
  · exact cert1221
  · exact cert1222
  · exact cert1223

#check Binary73.E8T0.cert1196
#check Binary73.E8T0.cert1197
#check Binary73.E8T0.cert1198
#check Binary73.E8T0.cert1199
#check Binary73.E8T0.cert1200
#check Binary73.E8T0.cert1201
#check Binary73.E8T0.cert1202
#check Binary73.E8T0.cert1203
#check Binary73.E8T0.cert1204
#check Binary73.E8T0.cert1205
#check Binary73.E8T0.cert1206
#check Binary73.E8T0.cert1207
#check Binary73.E8T0.cert1208
#check Binary73.E8T0.cert1209
#check Binary73.E8T0.cert1210
#check Binary73.E8T0.cert1211
#check Binary73.E8T0.cert1212
#check Binary73.E8T0.cert1213
#check Binary73.E8T0.cert1214
#check Binary73.E8T0.cert1215
#check Binary73.E8T0.cert1216
#check Binary73.E8T0.cert1217
#check Binary73.E8T0.cert1218
#check Binary73.E8T0.cert1219
#check Binary73.E8T0.cert1220
#check Binary73.E8T0.cert1221
#check Binary73.E8T0.cert1222
#check Binary73.E8T0.cert1223
#check Binary73.E8T0.pass44

#print axioms Binary73.E8T0.cert1196
#print axioms Binary73.E8T0.cert1197
#print axioms Binary73.E8T0.cert1198
#print axioms Binary73.E8T0.cert1199
#print axioms Binary73.E8T0.cert1200
#print axioms Binary73.E8T0.cert1201
#print axioms Binary73.E8T0.cert1202
#print axioms Binary73.E8T0.cert1203
#print axioms Binary73.E8T0.cert1204
#print axioms Binary73.E8T0.cert1205
#print axioms Binary73.E8T0.cert1206
#print axioms Binary73.E8T0.cert1207
#print axioms Binary73.E8T0.cert1208
#print axioms Binary73.E8T0.cert1209
#print axioms Binary73.E8T0.cert1210
#print axioms Binary73.E8T0.cert1211
#print axioms Binary73.E8T0.cert1212
#print axioms Binary73.E8T0.cert1213
#print axioms Binary73.E8T0.cert1214
#print axioms Binary73.E8T0.cert1215
#print axioms Binary73.E8T0.cert1216
#print axioms Binary73.E8T0.cert1217
#print axioms Binary73.E8T0.cert1218
#print axioms Binary73.E8T0.cert1219
#print axioms Binary73.E8T0.cert1220
#print axioms Binary73.E8T0.cert1221
#print axioms Binary73.E8T0.cert1222
#print axioms Binary73.E8T0.cert1223
#print axioms Binary73.E8T0.pass44

end Binary73.E8T0
