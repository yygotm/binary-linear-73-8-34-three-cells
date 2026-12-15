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

theorem cert1028 : Binary73.E8T0.Pass key1028 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,1,1,3,0,0,3,3,0,3,0,0,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1028 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1028 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1029 : Binary73.E8T0.Pass key1029 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,1,1,3,0,0,3,3,0,3,0,0,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1029 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1029 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1030 : Binary73.E8T0.Pass key1030 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,1,1,3,0,0,3,3,0,3,0,0,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1030 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1030 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1031 : Binary73.E8T0.Pass key1031 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,1,1,3,0,0,3,3,0,3,0,0,0,3,3],[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1031 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,14),(1,1,4),(1,1,4),(1,1,4),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1031 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1032 : Binary73.E8T0.Pass key1032 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,3,3,3,0,3,0,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1032 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1032 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1033 : Binary73.E8T0.Pass key1033 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,3,3,3,0,3,0,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1033 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1033 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1034 : Binary73.E8T0.Pass key1034 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,3,3,3,0,3,0,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1034 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1034 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1035 : Binary73.E8T0.Pass key1035 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,3,3,3,0,3,0,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1035 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1035 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1036 : Binary73.E8T0.Pass key1036 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,3,3,3,0,3,0,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1036 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1036 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1037 : Binary73.E8T0.Pass key1037 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,3,3,3,0,3,0,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1037 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1037 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1038 : Binary73.E8T0.Pass key1038 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,3,3,3,0,3,0,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1038 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1038 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1039 : Binary73.E8T0.Pass key1039 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,0],[0,0,3,3,3,0,3,0,3,0,0,3,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1039 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(2,6,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1039 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1040 : Binary73.E8T0.Pass key1040 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,0,3,1,1,0,0,3,3,0,0,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1040 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1040 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1041 : Binary73.E8T0.Pass key1041 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,0,3,1,1,0,0,3,3,0,0,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1041 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1041 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1042 : Binary73.E8T0.Pass key1042 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,0,3,1,1,0,0,3,3,0,0,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1042 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1042 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1043 : Binary73.E8T0.Pass key1043 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,0,3,1,1,0,0,3,3,0,0,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1043 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1043 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1044 : Binary73.E8T0.Pass key1044 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,0,3,1,1,0,0,3,3,0,0,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1044 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1044 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1045 : Binary73.E8T0.Pass key1045 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,0,3,1,1,0,0,3,3,0,0,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1045 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1045 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1046 : Binary73.E8T0.Pass key1046 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,0,3,1,1,0,0,3,3,0,0,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1046 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1046 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1047 : Binary73.E8T0.Pass key1047 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,0,3,1,1,0,0,3,3,0,0,3,0,3,0],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1047 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,8),(1,1,8),(1,1,8),(1,1,0),(1,1,0),(1,1,8),(1,1,8)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1047 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1048 : Binary73.E8T0.Pass key1048 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,3,0,3,3,0,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1048 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1048 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1049 : Binary73.E8T0.Pass key1049 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,3,0,3,3,0,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1049 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1049 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1050 : Binary73.E8T0.Pass key1050 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,3,0,3,3,0,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1050 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1050 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1051 : Binary73.E8T0.Pass key1051 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,3,0,3,3,0,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1051 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1051 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1052 : Binary73.E8T0.Pass key1052 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,3,0,3,3,0,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1052 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1052 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1053 : Binary73.E8T0.Pass key1053 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,3,0,3,3,0,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1053 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1053 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1054 : Binary73.E8T0.Pass key1054 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,3,0,3,3,0,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0],[0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1],[0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1054 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1054 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert1055 : Binary73.E8T0.Pass key1055 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,1,1,0,0,1,0,1,0,0,1,1],[3,0,3,0,3,3,0,0,1,1,0,0,3,0,0,3],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,0,0],[0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key1055 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,4),(1,1,0),(1,1,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key1055 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem pass38 (q : Binary73.F2E2.Key) (hq : q ∈ block38) : Binary73.E8T0.Pass q := by
  simp only [block38,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert1028
  · exact cert1029
  · exact cert1030
  · exact cert1031
  · exact cert1032
  · exact cert1033
  · exact cert1034
  · exact cert1035
  · exact cert1036
  · exact cert1037
  · exact cert1038
  · exact cert1039
  · exact cert1040
  · exact cert1041
  · exact cert1042
  · exact cert1043
  · exact cert1044
  · exact cert1045
  · exact cert1046
  · exact cert1047
  · exact cert1048
  · exact cert1049
  · exact cert1050
  · exact cert1051
  · exact cert1052
  · exact cert1053
  · exact cert1054
  · exact cert1055

#check Binary73.E8T0.cert1028
#check Binary73.E8T0.cert1029
#check Binary73.E8T0.cert1030
#check Binary73.E8T0.cert1031
#check Binary73.E8T0.cert1032
#check Binary73.E8T0.cert1033
#check Binary73.E8T0.cert1034
#check Binary73.E8T0.cert1035
#check Binary73.E8T0.cert1036
#check Binary73.E8T0.cert1037
#check Binary73.E8T0.cert1038
#check Binary73.E8T0.cert1039
#check Binary73.E8T0.cert1040
#check Binary73.E8T0.cert1041
#check Binary73.E8T0.cert1042
#check Binary73.E8T0.cert1043
#check Binary73.E8T0.cert1044
#check Binary73.E8T0.cert1045
#check Binary73.E8T0.cert1046
#check Binary73.E8T0.cert1047
#check Binary73.E8T0.cert1048
#check Binary73.E8T0.cert1049
#check Binary73.E8T0.cert1050
#check Binary73.E8T0.cert1051
#check Binary73.E8T0.cert1052
#check Binary73.E8T0.cert1053
#check Binary73.E8T0.cert1054
#check Binary73.E8T0.cert1055
#check Binary73.E8T0.pass38

#print axioms Binary73.E8T0.cert1028
#print axioms Binary73.E8T0.cert1029
#print axioms Binary73.E8T0.cert1030
#print axioms Binary73.E8T0.cert1031
#print axioms Binary73.E8T0.cert1032
#print axioms Binary73.E8T0.cert1033
#print axioms Binary73.E8T0.cert1034
#print axioms Binary73.E8T0.cert1035
#print axioms Binary73.E8T0.cert1036
#print axioms Binary73.E8T0.cert1037
#print axioms Binary73.E8T0.cert1038
#print axioms Binary73.E8T0.cert1039
#print axioms Binary73.E8T0.cert1040
#print axioms Binary73.E8T0.cert1041
#print axioms Binary73.E8T0.cert1042
#print axioms Binary73.E8T0.cert1043
#print axioms Binary73.E8T0.cert1044
#print axioms Binary73.E8T0.cert1045
#print axioms Binary73.E8T0.cert1046
#print axioms Binary73.E8T0.cert1047
#print axioms Binary73.E8T0.cert1048
#print axioms Binary73.E8T0.cert1049
#print axioms Binary73.E8T0.cert1050
#print axioms Binary73.E8T0.cert1051
#print axioms Binary73.E8T0.cert1052
#print axioms Binary73.E8T0.cert1053
#print axioms Binary73.E8T0.cert1054
#print axioms Binary73.E8T0.cert1055
#print axioms Binary73.E8T0.pass38

end Binary73.E8T0
