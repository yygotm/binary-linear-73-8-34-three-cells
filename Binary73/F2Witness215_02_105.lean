import Binary73.F2Roots105
import Binary73.F2Keys215_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem pin843_0 : ∀ s : Fin 7, test q843 (pinned q843 [3,2,3,1,2,1,2]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin843_1 : ∀ s : Fin 7, test q843 (pinned q843 [2,2,2,1,1,1,1]) s
    ((![Route.ue 3 5,Route.ee 5 6,Route.fromE 5,Route.ee 5 6,Route.ee 5 6,Route.ue 3 5,Route.ue 3 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem split843 : Pass q843 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q843).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin843_0 s⟩
  · exact fun s => ⟨_,pin843_1 s⟩
theorem pin844_0 : ∀ s : Fin 7, test q844 (pinned q844 [3,2,3,2,3,2,3]) s
    ((![Route.ue 3 9,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin844_1 : ∀ s : Fin 7, test q844 (pinned q844 [2,2,2,2,2,2,2]) s
    ((![Route.ue 3 9,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split844 : Pass q844 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q844).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin844_0 s⟩
  · exact fun s => ⟨_,pin844_1 s⟩
theorem pin845_0 : ∀ s : Fin 7, test q845 (pinned q845 [3,1,2,1,2,2,3]) s
    ((![Route.ue 3 9,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin845_1 : ∀ s : Fin 7, test q845 (pinned q845 [2,1,1,1,1,2,2]) s
    ((![Route.ue 3 9,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split845 : Pass q845 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q845).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin845_0 s⟩
  · exact fun s => ⟨_,pin845_1 s⟩
theorem pin846_0 : ∀ s : Fin 7, test q846 (pinned q846 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 9,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin846_1 : ∀ s : Fin 7, test q846 (pinned q846 [2,1,1,2,2,1,1]) s
    ((![Route.ue 3 9,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split846 : Pass q846 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q846).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin846_0 s⟩
  · exact fun s => ⟨_,pin846_1 s⟩
theorem pin847_0 : ∀ s : Fin 7, test q847 (pinned q847 [3,2,3,1,2,1,2]) s
    ((![Route.ue 3 9,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin847_1 : ∀ s : Fin 7, test q847 (pinned q847 [2,2,2,1,1,1,1]) s
    ((![Route.ue 3 9,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 3 9,Route.ue 3 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split847 : Pass q847 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q847).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin847_0 s⟩
  · exact fun s => ⟨_,pin847_1 s⟩

theorem pass215_6 (q : Key) (hq : q ∈ block215_6) : Pass q := by
  simp only [block215_6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split843
  · exact split844
  · exact split845
  · exact split846
  · exact split847

theorem pin848_0 : ∀ s : Fin 7, test q848 (pinned q848 [3,2,3,2,3,2,3]) s
    ((![Route.ue 3 9,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 1 9,Route.ue 1 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin848_1 : ∀ s : Fin 7, test q848 (pinned q848 [2,2,2,2,2,2,2]) s
    ((![Route.ee 1 10,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split848 : Pass q848 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q848).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin848_0 s⟩
  · exact fun s => ⟨_,pin848_1 s⟩
theorem pin849_0 : ∀ s : Fin 7, test q849 (pinned q849 [3,1,2,1,2,2,3]) s
    ((![Route.ee 1 10,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ee 1 10,Route.ee 1 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin849_1 : ∀ s : Fin 7, test q849 (pinned q849 [2,1,1,1,1,2,2]) s
    ((![Route.ue 3 9,Route.ee 9 10,Route.fromE 9,Route.ee 9 10,Route.ee 9 10,Route.ue 1 9,Route.ue 1 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split849 : Pass q849 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q849).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin849_0 s⟩
  · exact fun s => ⟨_,pin849_1 s⟩
theorem pin850_0 : ∀ s : Fin 7, test q850 (pinned q850 [3,1,2,2,3,1,2]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin850_1 : ∀ s : Fin 7, test q850 (pinned q850 [2,1,1,2,2,1,1]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 9,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem split850 : Pass q850 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q850).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin850_0 s⟩
  · exact fun s => ⟨_,pin850_1 s⟩
theorem pin851_0 : ∀ s : Fin 7, test q851 (pinned q851 [3,2,3,1,2,1,2]) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 9,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin851_1 : ∀ s : Fin 7, test q851 (pinned q851 [2,2,2,1,1,1,1]) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem split851 : Pass q851 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q851).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin851_0 s⟩
  · exact fun s => ⟨_,pin851_1 s⟩
theorem pin852_0 : ∀ s : Fin 7, test q852 (pinned q852 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.fromE 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin852_1 : ∀ s : Fin 7, test q852 (pinned q852 [2,1,3,2,2,1,3]) s
    ((![Route.ue 3 2,Route.ue 3 2,Route.fromE 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split852 : Pass q852 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q852).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,3,2,2,1,3])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,3,2,2,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin852_0 s⟩
  · exact fun s => ⟨_,pin852_1 s⟩

theorem pass215_7 (q : Key) (hq : q ∈ block215_7) : Pass q := by
  simp only [block215_7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split848
  · exact split849
  · exact split850
  · exact split851
  · exact split852

theorem pin853_0 : ∀ s : Fin 7, test q853 (pinned q853 [3,0,1,1,2,1,2]) s
    ((![Route.ue 3 2,Route.ue 3 2,Route.fromE 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin853_1 : ∀ s : Fin 7, test q853 (pinned q853 [2,0,2,1,1,1,3]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.fromE 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split853 : Pass q853 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q853).all fun t =>
      decide (t = [3,0,1,1,2,1,2] ∨ t = [2,0,2,1,1,1,3])) = true := by decide +kernel
  have casesH : ns = [3,0,1,1,2,1,2] ∨ ns = [2,0,2,1,1,1,3] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin853_0 s⟩
  · exact fun s => ⟨_,pin853_1 s⟩
theorem pin854_0 : ∀ s : Fin 7, test q854 (pinned q854 [3,1,2,2,3,1,2]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.fromE 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin854_1 : ∀ s : Fin 7, test q854 (pinned q854 [2,1,1,2,2,1,1]) s
    ((![Route.ue 3 2,Route.ue 3 2,Route.fromE 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split854 : Pass q854 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q854).all fun t =>
      decide (t = [3,1,2,2,3,1,2] ∨ t = [2,1,1,2,2,1,1])) = true := by decide +kernel
  have casesH : ns = [3,1,2,2,3,1,2] ∨ ns = [2,1,1,2,2,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin854_0 s⟩
  · exact fun s => ⟨_,pin854_1 s⟩
theorem pin855_0 : ∀ s : Fin 7, test q855 (pinned q855 [3,2,3,1,2,1,2]) s
    ((![Route.ue 3 2,Route.ue 3 2,Route.fromE 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2,Route.ue 3 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin855_1 : ∀ s : Fin 7, test q855 (pinned q855 [2,2,2,1,1,1,1]) s
    ((![Route.ue 3 1,Route.ue 3 1,Route.fromE 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1,Route.ue 3 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem split855 : Pass q855 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q855).all fun t =>
      decide (t = [3,2,3,1,2,1,2] ∨ t = [2,2,2,1,1,1,1])) = true := by decide +kernel
  have casesH : ns = [3,2,3,1,2,1,2] ∨ ns = [2,2,2,1,1,1,1] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin855_0 s⟩
  · exact fun s => ⟨_,pin855_1 s⟩
theorem pin856_0 : ∀ s : Fin 7, test q856 (pinned q856 [3,2,3,2,3,2,3]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin856_1 : ∀ s : Fin 7, test q856 (pinned q856 [2,2,2,2,2,2,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split856 : Pass q856 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q856).all fun t =>
      decide (t = [3,2,3,2,3,2,3] ∨ t = [2,2,2,2,2,2,2])) = true := by decide +kernel
  have casesH : ns = [3,2,3,2,3,2,3] ∨ ns = [2,2,2,2,2,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin856_0 s⟩
  · exact fun s => ⟨_,pin856_1 s⟩
theorem pin857_0 : ∀ s : Fin 7, test q857 (pinned q857 [3,1,2,1,2,2,3]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem pin857_1 : ∀ s : Fin 7, test q857 (pinned q857 [2,1,1,1,1,2,2]) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem split857 : Pass q857 := by
  refine Or.inr (Or.inr ?_)
  intro ns h
  have checkedH : ((choices q857).all fun t =>
      decide (t = [3,1,2,1,2,2,3] ∨ t = [2,1,1,1,1,2,2])) = true := by decide +kernel
  have casesH : ns = [3,1,2,1,2,2,3] ∨ ns = [2,1,1,1,1,2,2] :=
    of_decide_eq_true (List.all_eq_true.mp checkedH ns h)
  rcases casesH with rfl|rfl
  · exact fun s => ⟨_,pin857_0 s⟩
  · exact fun s => ⟨_,pin857_1 s⟩

theorem pass215_8 (q : Key) (hq : q ∈ block215_8) : Pass q := by
  simp only [block215_8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact split853
  · exact split854
  · exact split855
  · exact split856
  · exact split857

#check pin843_0
#check pin843_1
#check split843
#check pin844_0
#check pin844_1
#check split844
#check pin845_0
#check pin845_1
#check split845
#check pin846_0
#check pin846_1
#check split846
#check pin847_0
#check pin847_1
#check split847
#check pass215_6
#check pin848_0
#check pin848_1
#check split848
#check pin849_0
#check pin849_1
#check split849
#check pin850_0
#check pin850_1
#check split850
#check pin851_0
#check pin851_1
#check split851
#check pin852_0
#check pin852_1
#check split852
#check pass215_7
#check pin853_0
#check pin853_1
#check split853
#check pin854_0
#check pin854_1
#check split854
#check pin855_0
#check pin855_1
#check split855
#check pin856_0
#check pin856_1
#check split856
#check pin857_0
#check pin857_1
#check split857
#check pass215_8
#print axioms pin843_0
#print axioms pin843_1
#print axioms split843
#print axioms pin844_0
#print axioms pin844_1
#print axioms split844
#print axioms pin845_0
#print axioms pin845_1
#print axioms split845
#print axioms pin846_0
#print axioms pin846_1
#print axioms split846
#print axioms pin847_0
#print axioms pin847_1
#print axioms split847
#print axioms pass215_6
#print axioms pin848_0
#print axioms pin848_1
#print axioms split848
#print axioms pin849_0
#print axioms pin849_1
#print axioms split849
#print axioms pin850_0
#print axioms pin850_1
#print axioms split850
#print axioms pin851_0
#print axioms pin851_1
#print axioms split851
#print axioms pin852_0
#print axioms pin852_1
#print axioms split852
#print axioms pass215_7
#print axioms pin853_0
#print axioms pin853_1
#print axioms split853
#print axioms pin854_0
#print axioms pin854_1
#print axioms split854
#print axioms pin855_0
#print axioms pin855_1
#print axioms split855
#print axioms pin856_0
#print axioms pin856_1
#print axioms split856
#print axioms pin857_0
#print axioms pin857_1
#print axioms split857
#print axioms pass215_8

end Binary73.F2E4
