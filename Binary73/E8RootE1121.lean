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

theorem cert1112 : Binary73.E8T0.Pass key1112 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,0,3,3,3,0,0,0,0,1,1,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1112 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1112 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1113 : Binary73.E8T0.Pass key1113 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,0,3,3,3,0,0,0,0,1,1,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1113 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1113 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1114 : Binary73.E8T0.Pass key1114 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,0,3,3,3,0,0,0,0,1,1,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1114 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1114 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1115 : Binary73.E8T0.Pass key1115 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,0,3,3,3,0,0,0,0,1,1,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1115 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1115 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1116 : Binary73.E8T0.Pass key1116 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,0,3,3,3,0,0,0,0,1,1,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1116 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1116 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1117 : Binary73.E8T0.Pass key1117 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,0,3,3,3,0,0,0,0,1,1,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1117 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1117 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1118 : Binary73.E8T0.Pass key1118 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,0,3,3,3,0,0,0,0,1,1,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1118 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1118 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1119 : Binary73.E8T0.Pass key1119 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,0,3,3,3,0,0,0,0,1,1,3,0,3,0],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1119 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1119 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1120 : Binary73.E8T0.Pass key1120 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,3,0,0,0,1,1,3,3,0,0,3,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1120 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1120 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1121 : Binary73.E8T0.Pass key1121 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,3,0,0,0,1,1,3,3,0,0,3,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1121 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1121 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1122 : Binary73.E8T0.Pass key1122 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,3,0,0,0,1,1,3,3,0,0,3,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1122 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1122 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1123 : Binary73.E8T0.Pass key1123 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,3,0,0,0,1,1,3,3,0,0,3,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1123 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1123 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1124 : Binary73.E8T0.Pass key1124 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,3,0,0,0,1,1,3,3,0,0,3,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1124 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1124 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1125 : Binary73.E8T0.Pass key1125 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,3,0,0,0,1,1,3,3,0,0,3,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1125 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1125 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1126 : Binary73.E8T0.Pass key1126 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,3,0,0,0,1,1,3,3,0,0,3,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1126 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1126 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1127 : Binary73.E8T0.Pass key1127 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,0,3,0,0,0,1,1,3,3,0,0,3,0,0,3],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1127 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1127 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1128 : Binary73.E8T0.Pass key1128 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1128 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1128 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1129 : Binary73.E8T0.Pass key1129 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1129 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1129 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1130 : Binary73.E8T0.Pass key1130 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1130 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1130 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1131 : Binary73.E8T0.Pass key1131 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1131 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1131 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1132 : Binary73.E8T0.Pass key1132 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1132 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1132 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1133 : Binary73.E8T0.Pass key1133 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1133 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1133 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1134 : Binary73.E8T0.Pass key1134 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1134 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1134 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1135 : Binary73.E8T0.Pass key1135 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[3,3,0,0,3,0,0,3,3,0,3,0,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1135 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,7,4),(1,1,0),(1,1,0),(1,1,0),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1135 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1136 : Binary73.E8T0.Pass key1136 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[0,0,1,1,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0],[0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1136 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,12),(1,1,4),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1136 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1137 : Binary73.E8T0.Pass key1137 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[0,0,1,1,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1137 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,12),(1,1,4),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1137 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1138 : Binary73.E8T0.Pass key1138 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[0,0,1,1,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1138 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,12),(1,1,4),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1138 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1139 : Binary73.E8T0.Pass key1139 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1],[0,0,1,1,3,0,3,0,3,0,0,3,3,3,0,0],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1],[0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1139 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,12),(1,1,4),(1,1,8),(1,1,8),(1,1,4),(1,1,4)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1139 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass41 (q : Binary73.F2E2.Key) (hq : q ∈ block41) : Binary73.E8T0.Pass q := by
  simp only [block41,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert1112
  · exact cert1113
  · exact cert1114
  · exact cert1115
  · exact cert1116
  · exact cert1117
  · exact cert1118
  · exact cert1119
  · exact cert1120
  · exact cert1121
  · exact cert1122
  · exact cert1123
  · exact cert1124
  · exact cert1125
  · exact cert1126
  · exact cert1127
  · exact cert1128
  · exact cert1129
  · exact cert1130
  · exact cert1131
  · exact cert1132
  · exact cert1133
  · exact cert1134
  · exact cert1135
  · exact cert1136
  · exact cert1137
  · exact cert1138
  · exact cert1139

#check Binary73.E8T0.cert1112
#check Binary73.E8T0.cert1113
#check Binary73.E8T0.cert1114
#check Binary73.E8T0.cert1115
#check Binary73.E8T0.cert1116
#check Binary73.E8T0.cert1117
#check Binary73.E8T0.cert1118
#check Binary73.E8T0.cert1119
#check Binary73.E8T0.cert1120
#check Binary73.E8T0.cert1121
#check Binary73.E8T0.cert1122
#check Binary73.E8T0.cert1123
#check Binary73.E8T0.cert1124
#check Binary73.E8T0.cert1125
#check Binary73.E8T0.cert1126
#check Binary73.E8T0.cert1127
#check Binary73.E8T0.cert1128
#check Binary73.E8T0.cert1129
#check Binary73.E8T0.cert1130
#check Binary73.E8T0.cert1131
#check Binary73.E8T0.cert1132
#check Binary73.E8T0.cert1133
#check Binary73.E8T0.cert1134
#check Binary73.E8T0.cert1135
#check Binary73.E8T0.cert1136
#check Binary73.E8T0.cert1137
#check Binary73.E8T0.cert1138
#check Binary73.E8T0.cert1139
#check Binary73.E8T0.pass41

#print axioms Binary73.E8T0.cert1112
#print axioms Binary73.E8T0.cert1113
#print axioms Binary73.E8T0.cert1114
#print axioms Binary73.E8T0.cert1115
#print axioms Binary73.E8T0.cert1116
#print axioms Binary73.E8T0.cert1117
#print axioms Binary73.E8T0.cert1118
#print axioms Binary73.E8T0.cert1119
#print axioms Binary73.E8T0.cert1120
#print axioms Binary73.E8T0.cert1121
#print axioms Binary73.E8T0.cert1122
#print axioms Binary73.E8T0.cert1123
#print axioms Binary73.E8T0.cert1124
#print axioms Binary73.E8T0.cert1125
#print axioms Binary73.E8T0.cert1126
#print axioms Binary73.E8T0.cert1127
#print axioms Binary73.E8T0.cert1128
#print axioms Binary73.E8T0.cert1129
#print axioms Binary73.E8T0.cert1130
#print axioms Binary73.E8T0.cert1131
#print axioms Binary73.E8T0.cert1132
#print axioms Binary73.E8T0.cert1133
#print axioms Binary73.E8T0.cert1134
#print axioms Binary73.E8T0.cert1135
#print axioms Binary73.E8T0.cert1136
#print axioms Binary73.E8T0.cert1137
#print axioms Binary73.E8T0.cert1138
#print axioms Binary73.E8T0.cert1139
#print axioms Binary73.E8T0.pass41

end Binary73.E8T0
