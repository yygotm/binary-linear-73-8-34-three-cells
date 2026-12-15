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

theorem cert704 : Binary73.E8T0.Pass key704 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,0,0,1,0,0,1,1,1],[3,3,0,3,3,0,0,0,0,0,4,1,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key704 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key704 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert705 : Binary73.E8T0.Pass key705 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,0,0,1,0,0,1,1,1],[3,3,0,3,3,0,0,0,0,0,4,1,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key705 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key705 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert706 : Binary73.E8T0.Pass key706 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,0,0,1,0,0,1,1,1],[3,3,0,3,3,0,0,0,0,0,4,1,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key706 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key706 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert707 : Binary73.E8T0.Pass key707 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,0,0,1,0,0,1,1,1],[3,3,0,3,3,0,0,0,0,0,4,1,3,0,0,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key707 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10),(0,0,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key707 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert708 : Binary73.E8T0.Pass key708 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,0,0,1,0,0,1,1,1],[0,0,4,1,3,0,0,0,3,3,0,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key708 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key708 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert709 : Binary73.E8T0.Pass key709 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,0,0,1,0,0,1,1,1],[0,0,4,1,3,0,0,0,3,3,0,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key709 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key709 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert710 : Binary73.E8T0.Pass key710 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,0,0,1,0,0,1,1,1],[0,0,4,1,3,0,0,0,3,3,0,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key710 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key710 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert711 : Binary73.E8T0.Pass key711 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,0,0,1,0,0,1,1,1],[0,0,4,1,3,0,0,0,3,3,0,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key711 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key711 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert712 : Binary73.E8T0.Pass key712 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,0,0,1,1,1,0,0,1,1,1],[3,0,3,3,0,0,4,1,3,0,0,0,0,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key712 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key712 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert713 : Binary73.E8T0.Pass key713 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,0,0,1,1,1,0,0,1,1,1],[3,0,3,3,0,0,4,1,3,0,0,0,0,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key713 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key713 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert714 : Binary73.E8T0.Pass key714 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,0,0,1,1,1,0,0,1,1,1],[3,0,3,3,0,0,4,1,3,0,0,0,0,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key714 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key714 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert715 : Binary73.E8T0.Pass key715 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,0,0,1,1,1,0,0,1,1,1],[3,0,3,3,0,0,4,1,3,0,0,0,0,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key715 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6),(0,0,6)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key715 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert716 : Binary73.E8T0.Pass key716 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,0,0,1,1,1,0,0,1,1,1],[0,0,4,1,3,0,3,3,0,0,0,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key716 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key716 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert717 : Binary73.E8T0.Pass key717 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,0,0,1,1,1,0,0,1,1,1],[0,0,4,1,3,0,3,3,0,0,0,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key717 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key717 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert718 : Binary73.E8T0.Pass key718 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,0,0,1,1,1,0,0,1,1,1],[0,0,4,1,3,0,3,3,0,0,0,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key718 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key718 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert719 : Binary73.E8T0.Pass key719 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,0,0,1,1,1,0,0,1,1,1],[0,0,4,1,3,0,3,3,0,0,0,3,3,0,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key719 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key719 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert720 : Binary73.E8T0.Pass key720 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,1,1,1,0,0,1,0,0],[3,0,3,3,0,0,0,3,3,0,0,0,0,0,4,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key720 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key720 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert721 : Binary73.E8T0.Pass key721 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,1,1,1,0,0,1,0,0],[3,0,3,3,0,0,0,3,3,0,0,0,0,0,4,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key721 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key721 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert722 : Binary73.E8T0.Pass key722 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,1,1,1,0,0,1,0,0],[3,0,3,3,0,0,0,3,3,0,0,0,0,0,4,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key722 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key722 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert723 : Binary73.E8T0.Pass key723 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,1,1,1,0,0,1,0,0],[3,0,3,3,0,0,0,3,3,0,0,0,0,0,4,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key723 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14),(0,0,14)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key723 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert724 : Binary73.E8T0.Pass key724 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,1,1,1,0,0,1,0,0],[0,0,4,1,3,0,0,0,0,0,0,3,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key724 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key724 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert725 : Binary73.E8T0.Pass key725 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,1,1,1,0,0,1,0,0],[0,0,4,1,3,0,0,0,0,0,0,3,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key725 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key725 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert726 : Binary73.E8T0.Pass key726 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,1,1,1,0,0,1,0,0],[0,0,4,1,3,0,0,0,0,0,0,3,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key726 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key726 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert727 : Binary73.E8T0.Pass key727 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,0,1,0,1,1,1,1,1,1,0,0,1,0,0],[0,0,4,1,3,0,0,0,0,0,0,3,3,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key727 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,2),(0,0,2),(0,0,2),(1,1,2),(0,0,2),(0,0,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key727 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert728 : Binary73.E8T0.Pass key728 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,2,0,1,0,0,0,0,1,0,0,1,0,0],[6,0,1,1,2,2,0,0,0,0,2,2,2,2,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key728 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key728 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert729 : Binary73.E8T0.Pass key729 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,2,0,1,0,0,0,0,1,0,0,1,0,0],[6,0,1,1,2,2,0,0,0,0,2,2,2,2,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key729 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key729 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass26 (q : Binary73.F2E2.Key) (hq : q ∈ block26) : Binary73.E8T0.Pass q := by
  simp only [block26,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert704
  · exact cert705
  · exact cert706
  · exact cert707
  · exact cert708
  · exact cert709
  · exact cert710
  · exact cert711
  · exact cert712
  · exact cert713
  · exact cert714
  · exact cert715
  · exact cert716
  · exact cert717
  · exact cert718
  · exact cert719
  · exact cert720
  · exact cert721
  · exact cert722
  · exact cert723
  · exact cert724
  · exact cert725
  · exact cert726
  · exact cert727
  · exact cert728
  · exact cert729

#check Binary73.E8T0.cert704
#check Binary73.E8T0.cert705
#check Binary73.E8T0.cert706
#check Binary73.E8T0.cert707
#check Binary73.E8T0.cert708
#check Binary73.E8T0.cert709
#check Binary73.E8T0.cert710
#check Binary73.E8T0.cert711
#check Binary73.E8T0.cert712
#check Binary73.E8T0.cert713
#check Binary73.E8T0.cert714
#check Binary73.E8T0.cert715
#check Binary73.E8T0.cert716
#check Binary73.E8T0.cert717
#check Binary73.E8T0.cert718
#check Binary73.E8T0.cert719
#check Binary73.E8T0.cert720
#check Binary73.E8T0.cert721
#check Binary73.E8T0.cert722
#check Binary73.E8T0.cert723
#check Binary73.E8T0.cert724
#check Binary73.E8T0.cert725
#check Binary73.E8T0.cert726
#check Binary73.E8T0.cert727
#check Binary73.E8T0.cert728
#check Binary73.E8T0.cert729
#check Binary73.E8T0.pass26

#print axioms Binary73.E8T0.cert704
#print axioms Binary73.E8T0.cert705
#print axioms Binary73.E8T0.cert706
#print axioms Binary73.E8T0.cert707
#print axioms Binary73.E8T0.cert708
#print axioms Binary73.E8T0.cert709
#print axioms Binary73.E8T0.cert710
#print axioms Binary73.E8T0.cert711
#print axioms Binary73.E8T0.cert712
#print axioms Binary73.E8T0.cert713
#print axioms Binary73.E8T0.cert714
#print axioms Binary73.E8T0.cert715
#print axioms Binary73.E8T0.cert716
#print axioms Binary73.E8T0.cert717
#print axioms Binary73.E8T0.cert718
#print axioms Binary73.E8T0.cert719
#print axioms Binary73.E8T0.cert720
#print axioms Binary73.E8T0.cert721
#print axioms Binary73.E8T0.cert722
#print axioms Binary73.E8T0.cert723
#print axioms Binary73.E8T0.cert724
#print axioms Binary73.E8T0.cert725
#print axioms Binary73.E8T0.cert726
#print axioms Binary73.E8T0.cert727
#print axioms Binary73.E8T0.cert728
#print axioms Binary73.E8T0.cert729
#print axioms Binary73.E8T0.pass26

end Binary73.E8T0
