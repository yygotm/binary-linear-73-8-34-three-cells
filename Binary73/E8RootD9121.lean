import Binary73.E8KeysD121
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

theorem cert1056 : Binary73.E8T0.Pass key1056 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[1,1,0,0,3,0,0,3,3,0,3,0,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1056 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1056 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1057 : Binary73.E8T0.Pass key1057 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[1,1,0,0,3,0,0,3,3,0,3,0,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1057 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1057 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1058 : Binary73.E8T0.Pass key1058 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[1,1,0,0,3,0,0,3,3,0,3,0,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1058 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1058 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1059 : Binary73.E8T0.Pass key1059 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[1,1,0,0,3,0,0,3,3,0,3,0,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1059 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1059 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1060 : Binary73.E8T0.Pass key1060 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[1,1,0,0,3,0,0,3,3,0,3,0,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1060 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1060 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1061 : Binary73.E8T0.Pass key1061 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[1,1,0,0,3,0,0,3,3,0,3,0,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1061 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1061 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1062 : Binary73.E8T0.Pass key1062 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[1,1,0,0,3,0,0,3,3,0,3,0,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1062 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1062 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1063 : Binary73.E8T0.Pass key1063 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[1,1,0,0,3,0,0,3,3,0,3,0,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1063 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,12),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1063 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1064 : Binary73.E8T0.Pass key1064 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,3,0,0,3,0,3,0,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1064 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1064 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1065 : Binary73.E8T0.Pass key1065 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,3,0,0,3,0,3,0,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1065 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1065 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1066 : Binary73.E8T0.Pass key1066 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,3,0,0,3,0,3,0,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1066 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1066 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1067 : Binary73.E8T0.Pass key1067 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,3,0,0,3,0,3,0,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1067 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1067 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1068 : Binary73.E8T0.Pass key1068 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,3,0,0,3,0,3,0,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1068 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1068 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1069 : Binary73.E8T0.Pass key1069 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,3,0,0,3,0,3,0,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1069 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1069 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1070 : Binary73.E8T0.Pass key1070 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,3,0,0,3,0,3,0,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1070 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1070 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1071 : Binary73.E8T0.Pass key1071 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,3,0,0,3,0,3,0,3,0,0,3,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1071 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,0),(2,6,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1071 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1072 : Binary73.E8T0.Pass key1072 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,1,0,0,1,0,1,0,0,0,0],[6,0,1,1,0,0,2,2,0,0,2,2,0,0,2,2],[0,0,0,0,0,1,1,0,0,1,0,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1072 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1072 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1073 : Binary73.E8T0.Pass key1073 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,1,0,0,1,0,1,0,0,0,0],[6,0,1,1,0,0,2,2,0,0,2,2,0,0,2,2],[0,0,0,0,0,1,1,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1073 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1073 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1074 : Binary73.E8T0.Pass key1074 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,1,0,0,1,0,1,0,0,0,0],[6,0,1,1,2,2,0,0,0,0,2,2,2,2,0,0],[0,0,0,0,0,1,1,0,0,1,0,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1074 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1074 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1075 : Binary73.E8T0.Pass key1075 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,1,0,0,1,0,1,0,0,0,0],[6,0,1,1,2,2,0,0,0,0,2,2,2,2,0,0],[0,0,0,0,0,1,1,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1075 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1075 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1076 : Binary73.E8T0.Pass key1076 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,1,0,0,1,0,1,0,0,0,0],[6,0,1,1,0,0,2,2,2,2,0,0,2,2,0,0],[0,0,0,0,0,1,1,0,0,1,0,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1076 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1076 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1077 : Binary73.E8T0.Pass key1077 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,1,0,0,1,0,1,0,0,0,0],[6,0,1,1,0,0,2,2,2,2,0,0,2,2,0,0],[0,0,0,0,0,1,1,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1077 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1077 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1078 : Binary73.E8T0.Pass key1078 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,1,0,0,1,0,1,0,0,0,0],[6,0,1,1,2,2,0,0,2,2,0,0,0,0,2,2],[0,0,0,0,0,1,1,0,0,1,0,1,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1078 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1078 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1079 : Binary73.E8T0.Pass key1079 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,1,1,0,1,1,0,0,1,0,1,0,0,0,0],[6,0,1,1,2,2,0,0,2,2,0,0,0,0,2,2],[0,0,0,0,0,1,1,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1079 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1079 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1080 : Binary73.E8T0.Pass key1080 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,1,1,0,0],[3,0,0,3,1,1,0,0,0,0,3,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1080 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,10),(1,1,10),(1,1,10),(1,1,0),(1,1,0),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1080 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1081 : Binary73.E8T0.Pass key1081 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,1,1,0,0],[3,0,0,3,1,1,0,0,0,0,3,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1081 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,10),(1,1,10),(1,1,10),(1,1,0),(1,1,0),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1081 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1082 : Binary73.E8T0.Pass key1082 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,1,1,0,0],[3,0,0,3,1,1,0,0,0,0,3,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1082 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,10),(1,1,10),(1,1,10),(1,1,0),(1,1,0),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1082 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1083 : Binary73.E8T0.Pass key1083 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,1,1,0,0],[3,0,0,3,1,1,0,0,0,0,3,3,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1083 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,10),(1,1,10),(1,1,10),(1,1,0),(1,1,0),(1,1,10),(1,1,10)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1083 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass39 (q : Binary73.F2E2.Key) (hq : q ∈ block39) : Binary73.E8T0.Pass q := by
  simp only [block39,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert1056
  · exact cert1057
  · exact cert1058
  · exact cert1059
  · exact cert1060
  · exact cert1061
  · exact cert1062
  · exact cert1063
  · exact cert1064
  · exact cert1065
  · exact cert1066
  · exact cert1067
  · exact cert1068
  · exact cert1069
  · exact cert1070
  · exact cert1071
  · exact cert1072
  · exact cert1073
  · exact cert1074
  · exact cert1075
  · exact cert1076
  · exact cert1077
  · exact cert1078
  · exact cert1079
  · exact cert1080
  · exact cert1081
  · exact cert1082
  · exact cert1083

#check Binary73.E8T0.cert1056
#check Binary73.E8T0.cert1057
#check Binary73.E8T0.cert1058
#check Binary73.E8T0.cert1059
#check Binary73.E8T0.cert1060
#check Binary73.E8T0.cert1061
#check Binary73.E8T0.cert1062
#check Binary73.E8T0.cert1063
#check Binary73.E8T0.cert1064
#check Binary73.E8T0.cert1065
#check Binary73.E8T0.cert1066
#check Binary73.E8T0.cert1067
#check Binary73.E8T0.cert1068
#check Binary73.E8T0.cert1069
#check Binary73.E8T0.cert1070
#check Binary73.E8T0.cert1071
#check Binary73.E8T0.cert1072
#check Binary73.E8T0.cert1073
#check Binary73.E8T0.cert1074
#check Binary73.E8T0.cert1075
#check Binary73.E8T0.cert1076
#check Binary73.E8T0.cert1077
#check Binary73.E8T0.cert1078
#check Binary73.E8T0.cert1079
#check Binary73.E8T0.cert1080
#check Binary73.E8T0.cert1081
#check Binary73.E8T0.cert1082
#check Binary73.E8T0.cert1083
#check Binary73.E8T0.pass39

#print axioms Binary73.E8T0.cert1056
#print axioms Binary73.E8T0.cert1057
#print axioms Binary73.E8T0.cert1058
#print axioms Binary73.E8T0.cert1059
#print axioms Binary73.E8T0.cert1060
#print axioms Binary73.E8T0.cert1061
#print axioms Binary73.E8T0.cert1062
#print axioms Binary73.E8T0.cert1063
#print axioms Binary73.E8T0.cert1064
#print axioms Binary73.E8T0.cert1065
#print axioms Binary73.E8T0.cert1066
#print axioms Binary73.E8T0.cert1067
#print axioms Binary73.E8T0.cert1068
#print axioms Binary73.E8T0.cert1069
#print axioms Binary73.E8T0.cert1070
#print axioms Binary73.E8T0.cert1071
#print axioms Binary73.E8T0.cert1072
#print axioms Binary73.E8T0.cert1073
#print axioms Binary73.E8T0.cert1074
#print axioms Binary73.E8T0.cert1075
#print axioms Binary73.E8T0.cert1076
#print axioms Binary73.E8T0.cert1077
#print axioms Binary73.E8T0.cert1078
#print axioms Binary73.E8T0.cert1079
#print axioms Binary73.E8T0.cert1080
#print axioms Binary73.E8T0.cert1081
#print axioms Binary73.E8T0.cert1082
#print axioms Binary73.E8T0.cert1083
#print axioms Binary73.E8T0.pass39

end Binary73.E8T0
