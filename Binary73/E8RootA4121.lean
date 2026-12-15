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

theorem cert104 : Binary73.E8T0.Pass key104 := Or.inl ⟨4,by decide +kernel⟩

theorem cert105 : Binary73.E8T0.Pass key105 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,0,1,1,0,2,0,0],[6,0,0,0,2,2,1,1,1,1,2,2,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key105 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key105 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert106 : Binary73.E8T0.Pass key106 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,1,1,0,0,0,0,1,1,0,2,0,0],[6,0,0,0,2,2,1,1,1,1,2,2,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key106 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key106 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert107 : Binary73.E8T0.Pass key107 := Or.inl ⟨4,by decide +kernel⟩

theorem cert108 : Binary73.E8T0.Pass key108 := Or.inl ⟨4,by decide +kernel⟩

theorem cert109 : Binary73.E8T0.Pass key109 := Or.inl ⟨4,by decide +kernel⟩

theorem cert110 : Binary73.E8T0.Pass key110 := Or.inl ⟨4,by decide +kernel⟩

theorem cert111 : Binary73.E8T0.Pass key111 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,0,1,1,1,1,0,0,0,2,0,0],[6,0,0,0,1,1,2,2,2,2,1,1,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key111 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key111 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert112 : Binary73.E8T0.Pass key112 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,0,1,1,1,1,0,0,0,2,0,0],[6,0,0,0,1,1,2,2,2,2,1,1,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key112 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key112 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert113 : Binary73.E8T0.Pass key113 := Or.inl ⟨4,by decide +kernel⟩

theorem cert114 : Binary73.E8T0.Pass key114 := Or.inl ⟨4,by decide +kernel⟩

theorem cert115 : Binary73.E8T0.Pass key115 := Or.inl ⟨4,by decide +kernel⟩

theorem cert116 : Binary73.E8T0.Pass key116 := Or.inl ⟨4,by decide +kernel⟩

theorem cert117 : Binary73.E8T0.Pass key117 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,0,1,1,0,2,0,0],[6,0,0,0,2,2,1,1,2,2,1,1,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key117 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key117 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert118 : Binary73.E8T0.Pass key118 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,0,1,1,0,0,1,1,0,2,0,0],[6,0,0,0,2,2,1,1,2,2,1,1,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key118 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key118 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert119 : Binary73.E8T0.Pass key119 := Or.inl ⟨4,by decide +kernel⟩

theorem cert120 : Binary73.E8T0.Pass key120 := Or.inl ⟨4,by decide +kernel⟩

theorem cert121 : Binary73.E8T0.Pass key121 := Or.inl ⟨4,by decide +kernel⟩

theorem cert122 : Binary73.E8T0.Pass key122 := Or.inl ⟨4,by decide +kernel⟩

theorem cert123 : Binary73.E8T0.Pass key123 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,1,1,0,0,0,2,0,0],[6,0,0,0,1,1,2,2,1,1,2,2,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key123 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key123 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert124 : Binary73.E8T0.Pass key124 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,1,1,0,0,1,1,0,0,0,2,0,0],[6,0,0,0,1,1,2,2,1,1,2,2,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,1]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key124 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key124 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert125 : Binary73.E8T0.Pass key125 := Or.inl ⟨4,by decide +kernel⟩

theorem cert126 : Binary73.E8T0.Pass key126 := Or.inl ⟨4,by decide +kernel⟩

theorem cert127 : Binary73.E8T0.Pass key127 := Or.inl ⟨4,by decide +kernel⟩

theorem pass4 (q : Binary73.F2E2.Key) (hq : q ∈ block4) : Binary73.E8T0.Pass q := by
  simp only [block4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert104
  · exact cert105
  · exact cert106
  · exact cert107
  · exact cert108
  · exact cert109
  · exact cert110
  · exact cert111
  · exact cert112
  · exact cert113
  · exact cert114
  · exact cert115
  · exact cert116
  · exact cert117
  · exact cert118
  · exact cert119
  · exact cert120
  · exact cert121
  · exact cert122
  · exact cert123
  · exact cert124
  · exact cert125
  · exact cert126
  · exact cert127

#check Binary73.E8T0.cert104
#check Binary73.E8T0.cert105
#check Binary73.E8T0.cert106
#check Binary73.E8T0.cert107
#check Binary73.E8T0.cert108
#check Binary73.E8T0.cert109
#check Binary73.E8T0.cert110
#check Binary73.E8T0.cert111
#check Binary73.E8T0.cert112
#check Binary73.E8T0.cert113
#check Binary73.E8T0.cert114
#check Binary73.E8T0.cert115
#check Binary73.E8T0.cert116
#check Binary73.E8T0.cert117
#check Binary73.E8T0.cert118
#check Binary73.E8T0.cert119
#check Binary73.E8T0.cert120
#check Binary73.E8T0.cert121
#check Binary73.E8T0.cert122
#check Binary73.E8T0.cert123
#check Binary73.E8T0.cert124
#check Binary73.E8T0.cert125
#check Binary73.E8T0.cert126
#check Binary73.E8T0.cert127
#check Binary73.E8T0.pass4

#print axioms Binary73.E8T0.cert104
#print axioms Binary73.E8T0.cert105
#print axioms Binary73.E8T0.cert106
#print axioms Binary73.E8T0.cert107
#print axioms Binary73.E8T0.cert108
#print axioms Binary73.E8T0.cert109
#print axioms Binary73.E8T0.cert110
#print axioms Binary73.E8T0.cert111
#print axioms Binary73.E8T0.cert112
#print axioms Binary73.E8T0.cert113
#print axioms Binary73.E8T0.cert114
#print axioms Binary73.E8T0.cert115
#print axioms Binary73.E8T0.cert116
#print axioms Binary73.E8T0.cert117
#print axioms Binary73.E8T0.cert118
#print axioms Binary73.E8T0.cert119
#print axioms Binary73.E8T0.cert120
#print axioms Binary73.E8T0.cert121
#print axioms Binary73.E8T0.cert122
#print axioms Binary73.E8T0.cert123
#print axioms Binary73.E8T0.cert124
#print axioms Binary73.E8T0.cert125
#print axioms Binary73.E8T0.cert126
#print axioms Binary73.E8T0.cert127
#print axioms Binary73.E8T0.pass4

end Binary73.E8T0
