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

theorem cert484 : Binary73.E8T0.Pass key484 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,0,0,3,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key484 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key484 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert485 : Binary73.E8T0.Pass key485 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,0,0,3,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key485 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key485 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert486 : Binary73.E8T0.Pass key486 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,0,0,3,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key486 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key486 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert487 : Binary73.E8T0.Pass key487 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,0,3,3,0,3,0,0,0,3,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key487 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,10),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key487 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert488 : Binary73.E8T0.Pass key488 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[1,1,0,0,0,0,3,3,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key488 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key488 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert489 : Binary73.E8T0.Pass key489 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[1,1,0,0,0,0,3,3,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key489 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key489 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert490 : Binary73.E8T0.Pass key490 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[1,1,0,0,0,0,3,3,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key490 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key490 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert491 : Binary73.E8T0.Pass key491 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[1,1,0,0,0,0,3,3,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key491 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key491 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert492 : Binary73.E8T0.Pass key492 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[1,1,0,0,0,0,3,3,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key492 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key492 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert493 : Binary73.E8T0.Pass key493 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[1,1,0,0,0,0,3,3,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key493 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key493 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert494 : Binary73.E8T0.Pass key494 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[1,1,0,0,0,0,3,3,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key494 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key494 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert495 : Binary73.E8T0.Pass key495 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[1,1,0,0,0,0,3,3,3,0,3,0,3,0,0,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key495 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key495 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert496 : Binary73.E8T0.Pass key496 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,1,1,0,0,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key496 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key496 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert497 : Binary73.E8T0.Pass key497 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,1,1,0,0,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key497 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key497 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert498 : Binary73.E8T0.Pass key498 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,1,1,0,0,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key498 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key498 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert499 : Binary73.E8T0.Pass key499 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,1,1,0,0,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key499 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key499 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert500 : Binary73.E8T0.Pass key500 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,1,1,0,0,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key500 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key500 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert501 : Binary73.E8T0.Pass key501 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,1,1,0,0,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key501 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key501 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert502 : Binary73.E8T0.Pass key502 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,1,1,0,0,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key502 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key502 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert503 : Binary73.E8T0.Pass key503 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[3,0,3,0,3,0,0,3,1,1,0,0,0,0,3,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key503 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key503 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert504 : Binary73.E8T0.Pass key504 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,1,1,0,0,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key504 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,2),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key504 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert505 : Binary73.E8T0.Pass key505 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,1,1,0,0,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key505 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,2),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key505 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert506 : Binary73.E8T0.Pass key506 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,1,1,0,0,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key506 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,2),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key506 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert507 : Binary73.E8T0.Pass key507 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,1,1,0,0,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key507 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,2),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key507 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert508 : Binary73.E8T0.Pass key508 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,1,1,0,0,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key508 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,2),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key508 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert509 : Binary73.E8T0.Pass key509 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,1,1,0,0,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key509 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,2),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key509 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert510 : Binary73.E8T0.Pass key510 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,1,1,0,0,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key510 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,2),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key510 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert511 : Binary73.E8T0.Pass key511 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,0,1,0,1,0,1,1,0],[0,0,3,3,1,1,0,0,3,0,0,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key511 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,2),(2,11,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key511 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass18 (q : Binary73.F2E2.Key) (hq : q ∈ block18) : Binary73.E8T0.Pass q := by
  simp only [block18,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert484
  · exact cert485
  · exact cert486
  · exact cert487
  · exact cert488
  · exact cert489
  · exact cert490
  · exact cert491
  · exact cert492
  · exact cert493
  · exact cert494
  · exact cert495
  · exact cert496
  · exact cert497
  · exact cert498
  · exact cert499
  · exact cert500
  · exact cert501
  · exact cert502
  · exact cert503
  · exact cert504
  · exact cert505
  · exact cert506
  · exact cert507
  · exact cert508
  · exact cert509
  · exact cert510
  · exact cert511

#check Binary73.E8T0.cert484
#check Binary73.E8T0.cert485
#check Binary73.E8T0.cert486
#check Binary73.E8T0.cert487
#check Binary73.E8T0.cert488
#check Binary73.E8T0.cert489
#check Binary73.E8T0.cert490
#check Binary73.E8T0.cert491
#check Binary73.E8T0.cert492
#check Binary73.E8T0.cert493
#check Binary73.E8T0.cert494
#check Binary73.E8T0.cert495
#check Binary73.E8T0.cert496
#check Binary73.E8T0.cert497
#check Binary73.E8T0.cert498
#check Binary73.E8T0.cert499
#check Binary73.E8T0.cert500
#check Binary73.E8T0.cert501
#check Binary73.E8T0.cert502
#check Binary73.E8T0.cert503
#check Binary73.E8T0.cert504
#check Binary73.E8T0.cert505
#check Binary73.E8T0.cert506
#check Binary73.E8T0.cert507
#check Binary73.E8T0.cert508
#check Binary73.E8T0.cert509
#check Binary73.E8T0.cert510
#check Binary73.E8T0.cert511
#check Binary73.E8T0.pass18

#print axioms Binary73.E8T0.cert484
#print axioms Binary73.E8T0.cert485
#print axioms Binary73.E8T0.cert486
#print axioms Binary73.E8T0.cert487
#print axioms Binary73.E8T0.cert488
#print axioms Binary73.E8T0.cert489
#print axioms Binary73.E8T0.cert490
#print axioms Binary73.E8T0.cert491
#print axioms Binary73.E8T0.cert492
#print axioms Binary73.E8T0.cert493
#print axioms Binary73.E8T0.cert494
#print axioms Binary73.E8T0.cert495
#print axioms Binary73.E8T0.cert496
#print axioms Binary73.E8T0.cert497
#print axioms Binary73.E8T0.cert498
#print axioms Binary73.E8T0.cert499
#print axioms Binary73.E8T0.cert500
#print axioms Binary73.E8T0.cert501
#print axioms Binary73.E8T0.cert502
#print axioms Binary73.E8T0.cert503
#print axioms Binary73.E8T0.cert504
#print axioms Binary73.E8T0.cert505
#print axioms Binary73.E8T0.cert506
#print axioms Binary73.E8T0.cert507
#print axioms Binary73.E8T0.cert508
#print axioms Binary73.E8T0.cert509
#print axioms Binary73.E8T0.cert510
#print axioms Binary73.E8T0.cert511
#print axioms Binary73.E8T0.pass18

end Binary73.E8T0
