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

theorem cert620 : Binary73.E8T0.Pass key620 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,1,1,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key620 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key620 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert621 : Binary73.E8T0.Pass key621 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,1,1,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key621 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key621 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert622 : Binary73.E8T0.Pass key622 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,1,1,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key622 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key622 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert623 : Binary73.E8T0.Pass key623 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[0,0,1,1,3,0,0,3,0,0,3,3,3,0,3,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key623 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,10),(1,1,4),(1,1,4),(1,1,4),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key623 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert624 : Binary73.E8T0.Pass key624 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key624 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key624 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert625 : Binary73.E8T0.Pass key625 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key625 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key625 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert626 : Binary73.E8T0.Pass key626 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key626 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key626 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert627 : Binary73.E8T0.Pass key627 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key627 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key627 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert628 : Binary73.E8T0.Pass key628 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key628 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key628 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert629 : Binary73.E8T0.Pass key629 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key629 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key629 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert630 : Binary73.E8T0.Pass key630 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key630 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key630 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert631 : Binary73.E8T0.Pass key631 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,1,1,0,0,0,1,0,1],[3,0,3,0,0,0,3,3,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key631 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,6),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key631 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert632 : Binary73.E8T0.Pass key632 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,3,3,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key632 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,12),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key632 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert633 : Binary73.E8T0.Pass key633 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,3,3,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key633 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,12),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key633 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert634 : Binary73.E8T0.Pass key634 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,3,3,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key634 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,12),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key634 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert635 : Binary73.E8T0.Pass key635 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,3,3,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key635 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,12),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key635 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert636 : Binary73.E8T0.Pass key636 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,3,3,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key636 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,12),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key636 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert637 : Binary73.E8T0.Pass key637 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,3,3,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key637 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,12),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key637 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert638 : Binary73.E8T0.Pass key638 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,3,3,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key638 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,12),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key638 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert639 : Binary73.E8T0.Pass key639 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,0,0,3,1,1,0,0,3,0,3,0,3,3,0,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key639 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,12),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key639 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert640 : Binary73.E8T0.Pass key640 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,3,0,0,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key640 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key640 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert641 : Binary73.E8T0.Pass key641 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,3,0,0,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key641 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key641 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert642 : Binary73.E8T0.Pass key642 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,3,0,0,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key642 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key642 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert643 : Binary73.E8T0.Pass key643 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,3,0,0,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key643 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key643 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert644 : Binary73.E8T0.Pass key644 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,3,0,0,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key644 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key644 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert645 : Binary73.E8T0.Pass key645 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,3,0,0,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key645 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key645 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert646 : Binary73.E8T0.Pass key646 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,3,0,0,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key646 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key646 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert647 : Binary73.E8T0.Pass key647 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,0,1,1,0,1,0,1],[3,3,0,0,3,0,3,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key647 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key647 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass23 (q : Binary73.F2E2.Key) (hq : q ∈ block23) : Binary73.E8T0.Pass q := by
  simp only [block23,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert620
  · exact cert621
  · exact cert622
  · exact cert623
  · exact cert624
  · exact cert625
  · exact cert626
  · exact cert627
  · exact cert628
  · exact cert629
  · exact cert630
  · exact cert631
  · exact cert632
  · exact cert633
  · exact cert634
  · exact cert635
  · exact cert636
  · exact cert637
  · exact cert638
  · exact cert639
  · exact cert640
  · exact cert641
  · exact cert642
  · exact cert643
  · exact cert644
  · exact cert645
  · exact cert646
  · exact cert647

#check Binary73.E8T0.cert620
#check Binary73.E8T0.cert621
#check Binary73.E8T0.cert622
#check Binary73.E8T0.cert623
#check Binary73.E8T0.cert624
#check Binary73.E8T0.cert625
#check Binary73.E8T0.cert626
#check Binary73.E8T0.cert627
#check Binary73.E8T0.cert628
#check Binary73.E8T0.cert629
#check Binary73.E8T0.cert630
#check Binary73.E8T0.cert631
#check Binary73.E8T0.cert632
#check Binary73.E8T0.cert633
#check Binary73.E8T0.cert634
#check Binary73.E8T0.cert635
#check Binary73.E8T0.cert636
#check Binary73.E8T0.cert637
#check Binary73.E8T0.cert638
#check Binary73.E8T0.cert639
#check Binary73.E8T0.cert640
#check Binary73.E8T0.cert641
#check Binary73.E8T0.cert642
#check Binary73.E8T0.cert643
#check Binary73.E8T0.cert644
#check Binary73.E8T0.cert645
#check Binary73.E8T0.cert646
#check Binary73.E8T0.cert647
#check Binary73.E8T0.pass23

#print axioms Binary73.E8T0.cert620
#print axioms Binary73.E8T0.cert621
#print axioms Binary73.E8T0.cert622
#print axioms Binary73.E8T0.cert623
#print axioms Binary73.E8T0.cert624
#print axioms Binary73.E8T0.cert625
#print axioms Binary73.E8T0.cert626
#print axioms Binary73.E8T0.cert627
#print axioms Binary73.E8T0.cert628
#print axioms Binary73.E8T0.cert629
#print axioms Binary73.E8T0.cert630
#print axioms Binary73.E8T0.cert631
#print axioms Binary73.E8T0.cert632
#print axioms Binary73.E8T0.cert633
#print axioms Binary73.E8T0.cert634
#print axioms Binary73.E8T0.cert635
#print axioms Binary73.E8T0.cert636
#print axioms Binary73.E8T0.cert637
#print axioms Binary73.E8T0.cert638
#print axioms Binary73.E8T0.cert639
#print axioms Binary73.E8T0.cert640
#print axioms Binary73.E8T0.cert641
#print axioms Binary73.E8T0.cert642
#print axioms Binary73.E8T0.cert643
#print axioms Binary73.E8T0.cert644
#print axioms Binary73.E8T0.cert645
#print axioms Binary73.E8T0.cert646
#print axioms Binary73.E8T0.cert647
#print axioms Binary73.E8T0.pass23

end Binary73.E8T0
