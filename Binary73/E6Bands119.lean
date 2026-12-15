import Binary73.F1Bands117
import Binary73.F3Diff93
import Binary73.F2Rows101
import Binary73.F2Rows102
import Binary73.E5Rows118
import Binary73.F1Tables113
import Binary73.F3Outer93

namespace Binary73.E6T2
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def jobs (s : Fin 8) (bs : List (Fin 256)) : List Binary73.F1E6.Job :=
  bs.flatMap fun b => Binary73.F1E6.jobsAt b (Binary73.E5T3.signsE 0 s s b)

theorem in_bands {s : Fin 8} {e : Binary73.F2E2.Line}
    (he : e ∈ Binary73.E5T3.eList 0 s s) :
    ∃ bs ∈ Binary73.F1E7.bands, e ∈ Binary73.F1E6.run (jobs s bs) := by
  unfold Binary73.E5T3.eList Binary73.F2E2.signatures at he
  obtain ⟨hm,cap⟩ := List.mem_filter.mp he
  obtain ⟨b,hb,inside⟩ := List.mem_flatMap.mp hm
  rw [Binary73.F1E7.b_exact] at hb
  obtain ⟨bs,mem,hit⟩ := List.mem_flatten.mp hb
  obtain ⟨j,hj,eq⟩ := Binary73.F1E6.job_mem inside
  refine ⟨bs,mem,?_⟩
  unfold Binary73.F1E6.run jobs
  exact List.mem_filter.mpr ⟨List.mem_filterMap.mpr
    ⟨j,List.mem_flatMap.mpr ⟨b,hit,hj⟩,eq⟩,cap⟩

#check Binary73.E6T2.jobs
#check Binary73.E6T2.in_bands

#print axioms Binary73.E6T2.jobs
#print axioms Binary73.E6T2.in_bands

end Binary73.E6T2
