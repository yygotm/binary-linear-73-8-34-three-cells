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

theorem cert512 : Binary73.E8T0.Pass key512 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,0,0,1,0,1,1,0,1],[3,3,0,3,0,0,3,0,4,1,0,0,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key512 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key512 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert513 : Binary73.E8T0.Pass key513 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,0,0,1,0,1,1,0,1],[3,3,0,3,0,0,3,0,4,1,0,0,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key513 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key513 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert514 : Binary73.E8T0.Pass key514 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,0,0,1,0,1,1,0,1],[3,3,0,3,0,0,3,0,4,1,0,0,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key514 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key514 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert515 : Binary73.E8T0.Pass key515 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,0,0,1,0,1,1,0,1],[3,3,0,3,0,0,3,0,4,1,0,0,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key515 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key515 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert516 : Binary73.E8T0.Pass key516 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,0,0,1,0,1,1,0,1],[4,1,0,0,3,0,0,0,3,3,0,3,0,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key516 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key516 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert517 : Binary73.E8T0.Pass key517 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,0,0,1,0,1,1,0,1],[4,1,0,0,3,0,0,0,3,3,0,3,0,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key517 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key517 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert518 : Binary73.E8T0.Pass key518 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,0,0,1,0,1,1,0,1],[4,1,0,0,3,0,0,0,3,3,0,3,0,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key518 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key518 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert519 : Binary73.E8T0.Pass key519 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,0,0,1,0,1,1,0,1],[4,1,0,0,3,0,0,0,3,3,0,3,0,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key519 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key519 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert520 : Binary73.E8T0.Pass key520 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,1,1,1,0,0,0,0,1],[4,1,0,0,3,0,0,0,0,0,0,3,3,3,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key520 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key520 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert521 : Binary73.E8T0.Pass key521 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,1,1,1,0,0,0,0,1],[4,1,0,0,3,0,0,0,0,0,0,3,3,3,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key521 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key521 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert522 : Binary73.E8T0.Pass key522 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,1,1,1,0,0,0,0,1],[4,1,0,0,3,0,0,0,0,0,0,3,3,3,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key522 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key522 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert523 : Binary73.E8T0.Pass key523 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,1,1,1,0,0,0,0,1],[4,1,0,0,3,0,0,0,0,0,0,3,3,3,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key523 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key523 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert524 : Binary73.E8T0.Pass key524 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,1,1,1,0,0,0,0,1],[3,3,3,0,0,0,0,3,3,0,0,0,4,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key524 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key524 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert525 : Binary73.E8T0.Pass key525 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,1,1,1,0,0,0,0,1],[3,3,3,0,0,0,0,3,3,0,0,0,4,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key525 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key525 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert526 : Binary73.E8T0.Pass key526 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,1,1,1,0,0,0,0,1],[3,3,3,0,0,0,0,3,3,0,0,0,4,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key526 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key526 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert527 : Binary73.E8T0.Pass key527 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,1,1,1,1,1,0,0,0,0,1],[3,3,3,0,0,0,0,3,3,0,0,0,4,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key527 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key527 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert528 : Binary73.E8T0.Pass key528 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,2,1,1,0,1,0,0,0,0,1,0,0,0,0,1],[6,0,1,1,0,0,2,2,2,2,0,0,2,2,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key528 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key528 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert529 : Binary73.E8T0.Pass key529 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,2,1,1,0,1,0,0,0,0,1,0,0,0,0,1],[6,0,1,1,0,0,2,2,2,2,0,0,2,2,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key529 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key529 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert530 : Binary73.E8T0.Pass key530 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,0,0,1,1,1,0,1,1,0,1],[3,0,3,3,4,1,0,0,0,0,3,0,0,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key530 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key530 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert531 : Binary73.E8T0.Pass key531 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,0,0,1,1,1,0,1,1,0,1],[3,0,3,3,4,1,0,0,0,0,3,0,0,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key531 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key531 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert532 : Binary73.E8T0.Pass key532 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,0,0,1,1,1,0,1,1,0,1],[3,0,3,3,4,1,0,0,0,0,3,0,0,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key532 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key532 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert533 : Binary73.E8T0.Pass key533 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,0,0,1,1,1,0,1,1,0,1],[3,0,3,3,4,1,0,0,0,0,3,0,0,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key533 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key533 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert534 : Binary73.E8T0.Pass key534 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,0,0,1,1,1,0,1,1,0,1],[4,1,0,0,3,0,3,3,0,0,0,3,0,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key534 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key534 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert535 : Binary73.E8T0.Pass key535 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,0,0,1,1,1,0,1,1,0,1],[4,1,0,0,3,0,3,3,0,0,0,3,0,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key535 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key535 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert536 : Binary73.E8T0.Pass key536 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,0,0,1,1,1,0,1,1,0,1],[4,1,0,0,3,0,3,3,0,0,0,3,0,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key536 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key536 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert537 : Binary73.E8T0.Pass key537 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,0,1,0,0,1,1,1,0,1,1,0,1],[4,1,0,0,3,0,3,3,0,0,0,3,0,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key537 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key537 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass19 (q : Binary73.F2E2.Key) (hq : q ∈ block19) : Binary73.E8T0.Pass q := by
  simp only [block19,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert512
  · exact cert513
  · exact cert514
  · exact cert515
  · exact cert516
  · exact cert517
  · exact cert518
  · exact cert519
  · exact cert520
  · exact cert521
  · exact cert522
  · exact cert523
  · exact cert524
  · exact cert525
  · exact cert526
  · exact cert527
  · exact cert528
  · exact cert529
  · exact cert530
  · exact cert531
  · exact cert532
  · exact cert533
  · exact cert534
  · exact cert535
  · exact cert536
  · exact cert537

#check Binary73.E8T0.cert512
#check Binary73.E8T0.cert513
#check Binary73.E8T0.cert514
#check Binary73.E8T0.cert515
#check Binary73.E8T0.cert516
#check Binary73.E8T0.cert517
#check Binary73.E8T0.cert518
#check Binary73.E8T0.cert519
#check Binary73.E8T0.cert520
#check Binary73.E8T0.cert521
#check Binary73.E8T0.cert522
#check Binary73.E8T0.cert523
#check Binary73.E8T0.cert524
#check Binary73.E8T0.cert525
#check Binary73.E8T0.cert526
#check Binary73.E8T0.cert527
#check Binary73.E8T0.cert528
#check Binary73.E8T0.cert529
#check Binary73.E8T0.cert530
#check Binary73.E8T0.cert531
#check Binary73.E8T0.cert532
#check Binary73.E8T0.cert533
#check Binary73.E8T0.cert534
#check Binary73.E8T0.cert535
#check Binary73.E8T0.cert536
#check Binary73.E8T0.cert537
#check Binary73.E8T0.pass19

#print axioms Binary73.E8T0.cert512
#print axioms Binary73.E8T0.cert513
#print axioms Binary73.E8T0.cert514
#print axioms Binary73.E8T0.cert515
#print axioms Binary73.E8T0.cert516
#print axioms Binary73.E8T0.cert517
#print axioms Binary73.E8T0.cert518
#print axioms Binary73.E8T0.cert519
#print axioms Binary73.E8T0.cert520
#print axioms Binary73.E8T0.cert521
#print axioms Binary73.E8T0.cert522
#print axioms Binary73.E8T0.cert523
#print axioms Binary73.E8T0.cert524
#print axioms Binary73.E8T0.cert525
#print axioms Binary73.E8T0.cert526
#print axioms Binary73.E8T0.cert527
#print axioms Binary73.E8T0.cert528
#print axioms Binary73.E8T0.cert529
#print axioms Binary73.E8T0.cert530
#print axioms Binary73.E8T0.cert531
#print axioms Binary73.E8T0.cert532
#print axioms Binary73.E8T0.cert533
#print axioms Binary73.E8T0.cert534
#print axioms Binary73.E8T0.cert535
#print axioms Binary73.E8T0.cert536
#print axioms Binary73.E8T0.cert537
#print axioms Binary73.E8T0.pass19

end Binary73.E8T0
