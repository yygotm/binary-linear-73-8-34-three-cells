import Binary73.E8KeysB121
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

theorem cert428 : Binary73.E8T0.Pass key428 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,0,0,1,1,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key428 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key428 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert429 : Binary73.E8T0.Pass key429 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,0,0,1,1,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key429 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key429 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert430 : Binary73.E8T0.Pass key430 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,0,0,1,1,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key430 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key430 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert431 : Binary73.E8T0.Pass key431 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,0,0,1,1,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key431 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key431 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert432 : Binary73.E8T0.Pass key432 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,0,0,1,1,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key432 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key432 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert433 : Binary73.E8T0.Pass key433 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,0,0,1,1,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key433 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key433 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert434 : Binary73.E8T0.Pass key434 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,0,0,1,1,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key434 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key434 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert435 : Binary73.E8T0.Pass key435 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,0,0,1,1,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key435 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key435 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert436 : Binary73.E8T0.Pass key436 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,0,0,1,1,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key436 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key436 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert437 : Binary73.E8T0.Pass key437 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,0,0,1,1,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key437 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key437 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert438 : Binary73.E8T0.Pass key438 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,0,0,1,1,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key438 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key438 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert439 : Binary73.E8T0.Pass key439 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,0,0,1,1,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key439 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key439 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert440 : Binary73.E8T0.Pass key440 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,3,3,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key440 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,8),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key440 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert441 : Binary73.E8T0.Pass key441 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,3,3,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key441 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,8),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key441 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert442 : Binary73.E8T0.Pass key442 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,3,3,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key442 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,8),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key442 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert443 : Binary73.E8T0.Pass key443 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,3,3,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key443 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,8),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key443 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert444 : Binary73.E8T0.Pass key444 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,3,3,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key444 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,8),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key444 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert445 : Binary73.E8T0.Pass key445 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,3,3,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key445 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,8),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key445 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert446 : Binary73.E8T0.Pass key446 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,3,3,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key446 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,8),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key446 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert447 : Binary73.E8T0.Pass key447 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,3,3,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key447 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,8),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key447 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert448 : Binary73.E8T0.Pass key448 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[1,1,0,0,3,3,0,0,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key448 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key448 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert449 : Binary73.E8T0.Pass key449 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[1,1,0,0,3,3,0,0,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key449 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key449 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert450 : Binary73.E8T0.Pass key450 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[1,1,0,0,3,3,0,0,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key450 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key450 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert451 : Binary73.E8T0.Pass key451 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[1,1,0,0,3,3,0,0,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key451 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key451 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert452 : Binary73.E8T0.Pass key452 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[1,1,0,0,3,3,0,0,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key452 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key452 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert453 : Binary73.E8T0.Pass key453 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[1,1,0,0,3,3,0,0,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key453 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key453 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert454 : Binary73.E8T0.Pass key454 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[1,1,0,0,3,3,0,0,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key454 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key454 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert455 : Binary73.E8T0.Pass key455 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0],[1,1,0,0,3,3,0,0,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key455 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key455 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass16 (q : Binary73.F2E2.Key) (hq : q ∈ block16) : Binary73.E8T0.Pass q := by
  simp only [block16,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert428
  · exact cert429
  · exact cert430
  · exact cert431
  · exact cert432
  · exact cert433
  · exact cert434
  · exact cert435
  · exact cert436
  · exact cert437
  · exact cert438
  · exact cert439
  · exact cert440
  · exact cert441
  · exact cert442
  · exact cert443
  · exact cert444
  · exact cert445
  · exact cert446
  · exact cert447
  · exact cert448
  · exact cert449
  · exact cert450
  · exact cert451
  · exact cert452
  · exact cert453
  · exact cert454
  · exact cert455

#check Binary73.E8T0.cert428
#check Binary73.E8T0.cert429
#check Binary73.E8T0.cert430
#check Binary73.E8T0.cert431
#check Binary73.E8T0.cert432
#check Binary73.E8T0.cert433
#check Binary73.E8T0.cert434
#check Binary73.E8T0.cert435
#check Binary73.E8T0.cert436
#check Binary73.E8T0.cert437
#check Binary73.E8T0.cert438
#check Binary73.E8T0.cert439
#check Binary73.E8T0.cert440
#check Binary73.E8T0.cert441
#check Binary73.E8T0.cert442
#check Binary73.E8T0.cert443
#check Binary73.E8T0.cert444
#check Binary73.E8T0.cert445
#check Binary73.E8T0.cert446
#check Binary73.E8T0.cert447
#check Binary73.E8T0.cert448
#check Binary73.E8T0.cert449
#check Binary73.E8T0.cert450
#check Binary73.E8T0.cert451
#check Binary73.E8T0.cert452
#check Binary73.E8T0.cert453
#check Binary73.E8T0.cert454
#check Binary73.E8T0.cert455
#check Binary73.E8T0.pass16

#print axioms Binary73.E8T0.cert428
#print axioms Binary73.E8T0.cert429
#print axioms Binary73.E8T0.cert430
#print axioms Binary73.E8T0.cert431
#print axioms Binary73.E8T0.cert432
#print axioms Binary73.E8T0.cert433
#print axioms Binary73.E8T0.cert434
#print axioms Binary73.E8T0.cert435
#print axioms Binary73.E8T0.cert436
#print axioms Binary73.E8T0.cert437
#print axioms Binary73.E8T0.cert438
#print axioms Binary73.E8T0.cert439
#print axioms Binary73.E8T0.cert440
#print axioms Binary73.E8T0.cert441
#print axioms Binary73.E8T0.cert442
#print axioms Binary73.E8T0.cert443
#print axioms Binary73.E8T0.cert444
#print axioms Binary73.E8T0.cert445
#print axioms Binary73.E8T0.cert446
#print axioms Binary73.E8T0.cert447
#print axioms Binary73.E8T0.cert448
#print axioms Binary73.E8T0.cert449
#print axioms Binary73.E8T0.cert450
#print axioms Binary73.E8T0.cert451
#print axioms Binary73.E8T0.cert452
#print axioms Binary73.E8T0.cert453
#print axioms Binary73.E8T0.cert454
#print axioms Binary73.E8T0.cert455
#print axioms Binary73.E8T0.pass16

end Binary73.E8T0
