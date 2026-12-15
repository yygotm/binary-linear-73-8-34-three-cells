import Binary73.E8KeysC121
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

theorem cert676 : Binary73.E8T0.Pass key676 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,0,0,3,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key676 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,14),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key676 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert677 : Binary73.E8T0.Pass key677 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,0,0,3,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key677 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,14),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key677 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert678 : Binary73.E8T0.Pass key678 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,0,0,3,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key678 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,14),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key678 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert679 : Binary73.E8T0.Pass key679 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,0,0,3,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key679 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,14),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key679 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert680 : Binary73.E8T0.Pass key680 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,3,3,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key680 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,2),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key680 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert681 : Binary73.E8T0.Pass key681 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,3,3,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key681 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,2),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key681 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert682 : Binary73.E8T0.Pass key682 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,3,3,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key682 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,2),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key682 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert683 : Binary73.E8T0.Pass key683 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,3,3,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key683 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,2),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key683 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert684 : Binary73.E8T0.Pass key684 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,3,3,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key684 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,2),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key684 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert685 : Binary73.E8T0.Pass key685 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,3,3,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key685 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,2),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key685 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert686 : Binary73.E8T0.Pass key686 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,3,3,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key686 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,2),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key686 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert687 : Binary73.E8T0.Pass key687 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,3,3,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key687 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,2),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key687 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert688 : Binary73.E8T0.Pass key688 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[1,1,0,0,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key688 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key688 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert689 : Binary73.E8T0.Pass key689 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[1,1,0,0,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key689 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key689 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert690 : Binary73.E8T0.Pass key690 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[1,1,0,0,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key690 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key690 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert691 : Binary73.E8T0.Pass key691 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[1,1,0,0,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key691 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key691 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert692 : Binary73.E8T0.Pass key692 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[1,1,0,0,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key692 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key692 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert693 : Binary73.E8T0.Pass key693 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[1,1,0,0,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key693 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key693 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert694 : Binary73.E8T0.Pass key694 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[1,1,0,0,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key694 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key694 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert695 : Binary73.E8T0.Pass key695 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[1,1,0,0,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key695 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key695 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert696 : Binary73.E8T0.Pass key696 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key696 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key696 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert697 : Binary73.E8T0.Pass key697 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key697 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key697 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert698 : Binary73.E8T0.Pass key698 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key698 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key698 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert699 : Binary73.E8T0.Pass key699 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key699 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key699 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert700 : Binary73.E8T0.Pass key700 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key700 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key700 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert701 : Binary73.E8T0.Pass key701 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key701 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key701 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert702 : Binary73.E8T0.Pass key702 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key702 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key702 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert703 : Binary73.E8T0.Pass key703 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key703 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key703 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass25 (q : Binary73.F2E2.Key) (hq : q ∈ block25) : Binary73.E8T0.Pass q := by
  simp only [block25,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert676
  · exact cert677
  · exact cert678
  · exact cert679
  · exact cert680
  · exact cert681
  · exact cert682
  · exact cert683
  · exact cert684
  · exact cert685
  · exact cert686
  · exact cert687
  · exact cert688
  · exact cert689
  · exact cert690
  · exact cert691
  · exact cert692
  · exact cert693
  · exact cert694
  · exact cert695
  · exact cert696
  · exact cert697
  · exact cert698
  · exact cert699
  · exact cert700
  · exact cert701
  · exact cert702
  · exact cert703

#check Binary73.E8T0.cert676
#check Binary73.E8T0.cert677
#check Binary73.E8T0.cert678
#check Binary73.E8T0.cert679
#check Binary73.E8T0.cert680
#check Binary73.E8T0.cert681
#check Binary73.E8T0.cert682
#check Binary73.E8T0.cert683
#check Binary73.E8T0.cert684
#check Binary73.E8T0.cert685
#check Binary73.E8T0.cert686
#check Binary73.E8T0.cert687
#check Binary73.E8T0.cert688
#check Binary73.E8T0.cert689
#check Binary73.E8T0.cert690
#check Binary73.E8T0.cert691
#check Binary73.E8T0.cert692
#check Binary73.E8T0.cert693
#check Binary73.E8T0.cert694
#check Binary73.E8T0.cert695
#check Binary73.E8T0.cert696
#check Binary73.E8T0.cert697
#check Binary73.E8T0.cert698
#check Binary73.E8T0.cert699
#check Binary73.E8T0.cert700
#check Binary73.E8T0.cert701
#check Binary73.E8T0.cert702
#check Binary73.E8T0.cert703
#check Binary73.E8T0.pass25

#print axioms Binary73.E8T0.cert676
#print axioms Binary73.E8T0.cert677
#print axioms Binary73.E8T0.cert678
#print axioms Binary73.E8T0.cert679
#print axioms Binary73.E8T0.cert680
#print axioms Binary73.E8T0.cert681
#print axioms Binary73.E8T0.cert682
#print axioms Binary73.E8T0.cert683
#print axioms Binary73.E8T0.cert684
#print axioms Binary73.E8T0.cert685
#print axioms Binary73.E8T0.cert686
#print axioms Binary73.E8T0.cert687
#print axioms Binary73.E8T0.cert688
#print axioms Binary73.E8T0.cert689
#print axioms Binary73.E8T0.cert690
#print axioms Binary73.E8T0.cert691
#print axioms Binary73.E8T0.cert692
#print axioms Binary73.E8T0.cert693
#print axioms Binary73.E8T0.cert694
#print axioms Binary73.E8T0.cert695
#print axioms Binary73.E8T0.cert696
#print axioms Binary73.E8T0.cert697
#print axioms Binary73.E8T0.cert698
#print axioms Binary73.E8T0.cert699
#print axioms Binary73.E8T0.cert700
#print axioms Binary73.E8T0.cert701
#print axioms Binary73.E8T0.cert702
#print axioms Binary73.E8T0.cert703
#print axioms Binary73.E8T0.pass25

end Binary73.E8T0
