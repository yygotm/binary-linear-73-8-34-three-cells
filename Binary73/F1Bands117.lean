import Binary73.FParam49
import Binary73.F3Diff93
import Binary73.F3Columns93
import Binary73.F2Rows101
import Binary73.F2Rows102
import Binary73.F1Rows116
import Binary73.F1Tables113
import Binary73.F3Outer93

namespace Binary73.F1E6
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- Grow only nondecreasing unit lists. Repeated units are allowed. -/
def asc : ℕ → Fin 8 → List (List (Fin 8))
  | 0, _ => [[]]
  | n+1, lo => ((List.finRange 8).filter fun u => decide (lo ≤ u)).flatMap fun u =>
      (asc n u).map (u :: ·)

theorem asc_mem {n : ℕ} {xs : List (Fin 8)} (hx : xs ∈ Binary73.FZero.strings n)
    (sorted : xs.Pairwise (· ≤ ·)) (lo : Fin 8) (hl : ∀ v ∈ xs, lo ≤ v) :
    xs ∈ asc n lo := by
  induction n generalizing xs lo with
  | zero =>
    simp only [Binary73.FZero.strings,List.mem_singleton] at hx
    subst xs
    simp [asc]
  | succ n ih =>
    rw [Binary73.FZero.strings] at hx
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hm
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have tail : ys ∈ asc n u := by
      apply ih
      · exact hy
      · exact rest
      · exact first
    rw [asc]
    exact List.mem_flatMap.mpr ⟨u,List.mem_filter.mpr ⟨hu,decide_eq_true (hl u (by simp))⟩,
      List.mem_map.mpr ⟨ys,tail,rfl⟩⟩

theorem unit_mem {n : ℕ} {xs : List (Fin 8)} (hx : xs ∈ Binary73.F3Diff93.unitLists n) :
    xs ∈ asc n 0 := by
  unfold Binary73.F3Diff93.unitLists at hx
  obtain ⟨hm,hs⟩ := List.mem_filter.mp hx
  exact asc_mem hm (of_decide_eq_true hs) 0 (by intro v _; omega)

abbrev Job := Fin 256 × (Fin 16 → ℕ)

def jobsAt (b : Fin 256) (sig : Fin 8 → ℤ) : List Job :=
  match Binary73.F3Diff93.invertDiff sig with
  | none => []
  | some d => (asc ((20 - Binary73.F3Diff93.l1 d) / 2) 0).map fun xs =>
      (b,Binary73.F3Diff93.assemble d xs)

def readJob (j : Job) : Option Binary73.F2E2.Line :=
  (Binary73.F3Columns93.smallCounts j.2 (-1)).map fun ns => (j.1,ns,List.ofFn j.2)

def run (js : List Job) : List Binary73.F2E2.Line :=
  (js.filterMap readJob).filter Binary73.F2E3.passes

def jobs (s : Fin 8) (bs : List (Fin 256)) : List Job :=
  bs.flatMap fun b => jobsAt b (Binary73.F1E5.signsE s s b)

theorem job_mem {e : Binary73.F2E2.Line} {b : Fin 256} {sig : Fin 8 → ℤ}
    (h : e ∈ Binary73.F2E2.rowsAt 20 (-1) b sig) :
    ∃ j ∈ jobsAt b sig, readJob j = some e := by
  unfold Binary73.F2E2.rowsAt at h
  unfold jobsAt
  cases hd : Binary73.F3Diff93.invertDiff sig with
  | none => simp [hd] at h
  | some d =>
    simp only [hd] at h
    split at h
    · obtain ⟨xs,hx,eq⟩ := List.mem_filterMap.mp h
      exact ⟨(b,Binary73.F3Diff93.assemble d xs),
        List.mem_map.mpr ⟨xs,unit_mem hx,rfl⟩,eq⟩
    · simp at h

theorem in_bands {s : Fin 8} {e : Binary73.F2E2.Line}
    (he : e ∈ Binary73.F1E5.eList s s) :
    ∃ bs ∈ Binary73.F1E7.bands, e ∈ run (jobs s bs) := by
  unfold Binary73.F1E5.eList Binary73.F2E2.signatures at he
  obtain ⟨hm,cap⟩ := List.mem_filter.mp he
  obtain ⟨b,hb,inside⟩ := List.mem_flatMap.mp hm
  rw [Binary73.F1E7.b_exact] at hb
  obtain ⟨bs,mem,hit⟩ := List.mem_flatten.mp hb
  obtain ⟨j,hj,eq⟩ := job_mem inside
  refine ⟨bs,mem,?_⟩
  unfold run jobs
  exact List.mem_filter.mpr ⟨List.mem_filterMap.mpr
    ⟨j,List.mem_flatMap.mpr ⟨b,hit,hj⟩,eq⟩,cap⟩

theorem run_parts (js : List Job) :
    run js = run (js.take 400) ++
      (run ((js.drop 400).take 400) ++ run ((js.drop 400).drop 400)) := by
  have join (a b : List Job) : run a ++ run b = run (a ++ b) := by
    simp only [run,List.filterMap_append,List.filter_append]
  rw [join ((js.drop 400).take 400) _, List.take_append_drop, join, List.take_append_drop]

#check Binary73.F1E6.asc
#check Binary73.F1E6.asc_mem
#check Binary73.F1E6.unit_mem
#check Binary73.F1E6.Job
#check Binary73.F1E6.jobsAt
#check Binary73.F1E6.readJob
#check Binary73.F1E6.run
#check Binary73.F1E6.jobs
#check Binary73.F1E6.job_mem
#check Binary73.F1E6.in_bands
#check Binary73.F1E6.run_parts

#print axioms Binary73.F1E6.asc
#print axioms Binary73.F1E6.asc_mem
#print axioms Binary73.F1E6.unit_mem
#print axioms Binary73.F1E6.Job
#print axioms Binary73.F1E6.jobsAt
#print axioms Binary73.F1E6.readJob
#print axioms Binary73.F1E6.run
#print axioms Binary73.F1E6.jobs
#print axioms Binary73.F1E6.job_mem
#print axioms Binary73.F1E6.in_bands
#print axioms Binary73.F1E6.run_parts

end Binary73.F1E6
