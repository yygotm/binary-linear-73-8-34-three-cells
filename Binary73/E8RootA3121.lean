import Binary73.E8KeysA121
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

theorem cert78 : Binary73.E8T0.Pass key78 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,0,0,0,1,1,1],[4,1,0,0,0,3,0,0,3,0,3,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key78 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key78 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert79 : Binary73.E8T0.Pass key79 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,0,0,0,1,1,1],[4,1,0,0,0,3,0,0,3,0,3,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key79 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key79 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert80 : Binary73.E8T0.Pass key80 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,0,0,0,1,1,1],[4,1,0,0,0,3,0,0,3,0,3,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key80 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key80 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert81 : Binary73.E8T0.Pass key81 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,0,0,0,1,1,1],[4,1,0,0,0,3,0,0,3,0,3,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key81 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key81 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert82 : Binary73.E8T0.Pass key82 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,0,0,0,1,1,1],[3,0,3,3,3,0,0,0,4,1,0,0,0,3,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key82 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key82 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert83 : Binary73.E8T0.Pass key83 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,0,0,0,1,1,1],[3,0,3,3,3,0,0,0,4,1,0,0,0,3,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key83 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key83 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert84 : Binary73.E8T0.Pass key84 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,0,0,0,1,1,1],[3,0,3,3,3,0,0,0,4,1,0,0,0,3,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key84 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key84 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert85 : Binary73.E8T0.Pass key85 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,0,0,0,1,1,1],[3,0,3,3,3,0,0,0,4,1,0,0,0,3,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key85 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8),(0,0,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key85 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert86 : Binary73.E8T0.Pass key86 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,0,0,0,1,1,1,0,1,1,1],[4,1,0,0,0,3,3,3,3,0,0,0,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key86 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key86 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert87 : Binary73.E8T0.Pass key87 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,0,0,0,1,1,1,0,1,1,1],[4,1,0,0,0,3,3,3,3,0,0,0,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key87 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key87 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert88 : Binary73.E8T0.Pass key88 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,0,0,0,1,1,1,0,1,1,1],[4,1,0,0,0,3,3,3,3,0,0,0,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key88 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key88 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert89 : Binary73.E8T0.Pass key89 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,0,0,0,1,1,1,0,1,1,1],[4,1,0,0,0,3,3,3,3,0,0,0,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key89 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key89 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert90 : Binary73.E8T0.Pass key90 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,0,0,0,1,1,1,0,1,1,1],[0,3,3,3,4,1,0,0,3,0,0,0,3,0,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key90 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key90 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert91 : Binary73.E8T0.Pass key91 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,0,0,0,1,1,1,0,1,1,1],[0,3,3,3,4,1,0,0,3,0,0,0,3,0,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key91 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key91 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert92 : Binary73.E8T0.Pass key92 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,0,0,0,1,1,1,0,1,1,1],[0,3,3,3,4,1,0,0,3,0,0,0,3,0,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key92 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key92 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert93 : Binary73.E8T0.Pass key93 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,0,0,0,1,1,1,0,1,1,1],[0,3,3,3,4,1,0,0,3,0,0,0,3,0,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key93 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4),(0,0,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key93 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert94 : Binary73.E8T0.Pass key94 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,1,1,0,1,0,0],[3,0,3,3,3,0,0,0,0,3,0,0,4,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key94 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key94 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert95 : Binary73.E8T0.Pass key95 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,1,1,0,1,0,0],[3,0,3,3,3,0,0,0,0,3,0,0,4,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key95 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key95 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert96 : Binary73.E8T0.Pass key96 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,1,1,0,1,0,0],[3,0,3,3,3,0,0,0,0,3,0,0,4,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key96 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key96 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert97 : Binary73.E8T0.Pass key97 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,1,1,0,1,0,0],[3,0,3,3,3,0,0,0,0,3,0,0,4,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key97 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12),(0,0,12)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key97 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert98 : Binary73.E8T0.Pass key98 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,1,1,0,1,0,0],[4,1,0,0,0,3,0,0,3,0,0,0,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key98 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key98 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert99 : Binary73.E8T0.Pass key99 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,1,1,0,1,0,0],[4,1,0,0,0,3,0,0,3,0,0,0,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key99 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key99 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert100 : Binary73.E8T0.Pass key100 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,1,1,0,1,0,0],[4,1,0,0,0,3,0,0,3,0,0,0,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key100 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key100 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert101 : Binary73.E8T0.Pass key101 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,1,0,0,1,0,1,1,0,1,1,1,0,1,0,0],[4,1,0,0,0,3,0,0,3,0,0,0,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key101 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(1,1,0),(0,0,0),(1,1,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key101 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert102 : Binary73.E8T0.Pass key102 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,2,1,1,1,0,0,0,0,1,0,0,0,1,0,0],[6,0,1,1,0,0,2,2,0,0,2,2,0,0,2,2],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key102 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key102 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert103 : Binary73.E8T0.Pass key103 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,2,1,1,1,0,0,0,0,1,0,0,0,1,0,0],[6,0,1,1,0,0,2,2,0,0,2,2,0,0,2,2],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key103 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key103 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass3 (q : Binary73.F2E2.Key) (hq : q ∈ block3) : Binary73.E8T0.Pass q := by
  simp only [block3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert78
  · exact cert79
  · exact cert80
  · exact cert81
  · exact cert82
  · exact cert83
  · exact cert84
  · exact cert85
  · exact cert86
  · exact cert87
  · exact cert88
  · exact cert89
  · exact cert90
  · exact cert91
  · exact cert92
  · exact cert93
  · exact cert94
  · exact cert95
  · exact cert96
  · exact cert97
  · exact cert98
  · exact cert99
  · exact cert100
  · exact cert101
  · exact cert102
  · exact cert103

#check Binary73.E8T0.cert78
#check Binary73.E8T0.cert79
#check Binary73.E8T0.cert80
#check Binary73.E8T0.cert81
#check Binary73.E8T0.cert82
#check Binary73.E8T0.cert83
#check Binary73.E8T0.cert84
#check Binary73.E8T0.cert85
#check Binary73.E8T0.cert86
#check Binary73.E8T0.cert87
#check Binary73.E8T0.cert88
#check Binary73.E8T0.cert89
#check Binary73.E8T0.cert90
#check Binary73.E8T0.cert91
#check Binary73.E8T0.cert92
#check Binary73.E8T0.cert93
#check Binary73.E8T0.cert94
#check Binary73.E8T0.cert95
#check Binary73.E8T0.cert96
#check Binary73.E8T0.cert97
#check Binary73.E8T0.cert98
#check Binary73.E8T0.cert99
#check Binary73.E8T0.cert100
#check Binary73.E8T0.cert101
#check Binary73.E8T0.cert102
#check Binary73.E8T0.cert103
#check Binary73.E8T0.pass3

#print axioms Binary73.E8T0.cert78
#print axioms Binary73.E8T0.cert79
#print axioms Binary73.E8T0.cert80
#print axioms Binary73.E8T0.cert81
#print axioms Binary73.E8T0.cert82
#print axioms Binary73.E8T0.cert83
#print axioms Binary73.E8T0.cert84
#print axioms Binary73.E8T0.cert85
#print axioms Binary73.E8T0.cert86
#print axioms Binary73.E8T0.cert87
#print axioms Binary73.E8T0.cert88
#print axioms Binary73.E8T0.cert89
#print axioms Binary73.E8T0.cert90
#print axioms Binary73.E8T0.cert91
#print axioms Binary73.E8T0.cert92
#print axioms Binary73.E8T0.cert93
#print axioms Binary73.E8T0.cert94
#print axioms Binary73.E8T0.cert95
#print axioms Binary73.E8T0.cert96
#print axioms Binary73.E8T0.cert97
#print axioms Binary73.E8T0.cert98
#print axioms Binary73.E8T0.cert99
#print axioms Binary73.E8T0.cert100
#print axioms Binary73.E8T0.cert101
#print axioms Binary73.E8T0.cert102
#print axioms Binary73.E8T0.cert103
#print axioms Binary73.E8T0.pass3

end Binary73.E8T0
