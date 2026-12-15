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

theorem cert922 : Binary73.E8T0.Pass key922 := Or.inl ⟨4,by decide +kernel⟩

theorem cert923 : Binary73.E8T0.Pass key923 := Or.inl ⟨4,by decide +kernel⟩

theorem cert924 : Binary73.E8T0.Pass key924 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,2,0,0,0,0,1,1,1,1,0,0],[6,0,0,0,1,1,0,0,1,1,2,2,2,2,1,1],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key924 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key924 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert925 : Binary73.E8T0.Pass key925 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,2,0,0,0,0,1,1,1,1,0,0],[6,0,0,0,1,1,0,0,1,1,2,2,2,2,1,1],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key925 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key925 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert926 : Binary73.E8T0.Pass key926 := Or.inl ⟨4,by decide +kernel⟩

theorem cert927 : Binary73.E8T0.Pass key927 := Or.inl ⟨4,by decide +kernel⟩

theorem cert928 : Binary73.E8T0.Pass key928 := Or.inl ⟨4,by decide +kernel⟩

theorem cert929 : Binary73.E8T0.Pass key929 := Or.inl ⟨4,by decide +kernel⟩

theorem cert930 : Binary73.E8T0.Pass key930 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,2,0,0,1,1,0,0,0,0,1,1],[6,0,0,0,1,1,0,0,2,2,1,1,1,1,2,2],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key930 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key930 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert931 : Binary73.E8T0.Pass key931 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[0,0,1,1,0,2,0,0,1,1,0,0,0,0,1,1],[6,0,0,0,1,1,0,0,2,2,1,1,1,1,2,2],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key931 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key931 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert932 : Binary73.E8T0.Pass key932 := Or.inl ⟨4,by decide +kernel⟩

theorem cert933 : Binary73.E8T0.Pass key933 := Or.inl ⟨4,by decide +kernel⟩

theorem cert934 : Binary73.E8T0.Pass key934 := Or.inl ⟨4,by decide +kernel⟩

theorem cert935 : Binary73.E8T0.Pass key935 := Or.inl ⟨4,by decide +kernel⟩

theorem cert936 : Binary73.E8T0.Pass key936 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,2,0,0,0,0,1,1,0,0,1,1],[6,0,0,0,0,0,1,1,2,2,1,1,2,2,1,1],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key936 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key936 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert937 : Binary73.E8T0.Pass key937 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,2,0,0,0,0,1,1,0,0,1,1],[6,0,0,0,0,0,1,1,2,2,1,1,2,2,1,1],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key937 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key937 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert938 : Binary73.E8T0.Pass key938 := Or.inl ⟨4,by decide +kernel⟩

theorem cert939 : Binary73.E8T0.Pass key939 := Or.inl ⟨4,by decide +kernel⟩

theorem cert940 : Binary73.E8T0.Pass key940 := Or.inl ⟨4,by decide +kernel⟩

theorem cert941 : Binary73.E8T0.Pass key941 := Or.inl ⟨4,by decide +kernel⟩

theorem cert942 : Binary73.E8T0.Pass key942 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,2,0,0,1,1,0,0,1,1,0,0],[6,0,0,0,0,0,1,1,1,1,2,2,1,1,2,2],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key942 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key942 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert943 : Binary73.E8T0.Pass key943 := by
  apply Or.inr
  let lines : Binary73.E8T0.Lines := ![Binary73.F4T1.uLine,[1,1,0,0,0,2,0,0,1,1,0,0,1,1,0,0],[6,0,0,0,0,0,1,1,1,1,2,2,1,1,2,2],[0,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0]]
  let box : Binary73.F4T1.Box := fun u => [lines u]
  have rows : ∀ u : Fin 8, Binary73.F2E2.boxFor key943 u = box u := by
    dsimp only [box,lines]
    decide +kernel
  refine ⟨⟨lines,rows,?_⟩,?_⟩
  · dsimp only [lines]
    decide +kernel
  rw [funext rows]
  let route : Fin 7 → Binary73.E8T0.Route := ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  have positive : ∀ s : Fin 7, Binary73.E8T0.test key943 box s (route s) = true := by
    dsimp only [box,lines,route]
    decide +kernel
  exact fun s => ⟨route s,positive s⟩

theorem cert944 : Binary73.E8T0.Pass key944 := Or.inl ⟨4,by decide +kernel⟩

theorem cert945 : Binary73.E8T0.Pass key945 := Or.inl ⟨4,by decide +kernel⟩

theorem pass34 (q : Binary73.F2E2.Key) (hq : q ∈ block34) : Binary73.E8T0.Pass q := by
  simp only [block34,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert922
  · exact cert923
  · exact cert924
  · exact cert925
  · exact cert926
  · exact cert927
  · exact cert928
  · exact cert929
  · exact cert930
  · exact cert931
  · exact cert932
  · exact cert933
  · exact cert934
  · exact cert935
  · exact cert936
  · exact cert937
  · exact cert938
  · exact cert939
  · exact cert940
  · exact cert941
  · exact cert942
  · exact cert943
  · exact cert944
  · exact cert945

#check Binary73.E8T0.cert922
#check Binary73.E8T0.cert923
#check Binary73.E8T0.cert924
#check Binary73.E8T0.cert925
#check Binary73.E8T0.cert926
#check Binary73.E8T0.cert927
#check Binary73.E8T0.cert928
#check Binary73.E8T0.cert929
#check Binary73.E8T0.cert930
#check Binary73.E8T0.cert931
#check Binary73.E8T0.cert932
#check Binary73.E8T0.cert933
#check Binary73.E8T0.cert934
#check Binary73.E8T0.cert935
#check Binary73.E8T0.cert936
#check Binary73.E8T0.cert937
#check Binary73.E8T0.cert938
#check Binary73.E8T0.cert939
#check Binary73.E8T0.cert940
#check Binary73.E8T0.cert941
#check Binary73.E8T0.cert942
#check Binary73.E8T0.cert943
#check Binary73.E8T0.cert944
#check Binary73.E8T0.cert945
#check Binary73.E8T0.pass34

#print axioms Binary73.E8T0.cert922
#print axioms Binary73.E8T0.cert923
#print axioms Binary73.E8T0.cert924
#print axioms Binary73.E8T0.cert925
#print axioms Binary73.E8T0.cert926
#print axioms Binary73.E8T0.cert927
#print axioms Binary73.E8T0.cert928
#print axioms Binary73.E8T0.cert929
#print axioms Binary73.E8T0.cert930
#print axioms Binary73.E8T0.cert931
#print axioms Binary73.E8T0.cert932
#print axioms Binary73.E8T0.cert933
#print axioms Binary73.E8T0.cert934
#print axioms Binary73.E8T0.cert935
#print axioms Binary73.E8T0.cert936
#print axioms Binary73.E8T0.cert937
#print axioms Binary73.E8T0.cert938
#print axioms Binary73.E8T0.cert939
#print axioms Binary73.E8T0.cert940
#print axioms Binary73.E8T0.cert941
#print axioms Binary73.E8T0.cert942
#print axioms Binary73.E8T0.cert943
#print axioms Binary73.E8T0.cert944
#print axioms Binary73.E8T0.cert945
#print axioms Binary73.E8T0.pass34

end Binary73.E8T0
