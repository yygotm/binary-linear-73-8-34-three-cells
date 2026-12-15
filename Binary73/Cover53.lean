import Binary73.CoverBand053
import Binary73.CoverBand153
import Binary73.CoverBand253
import Binary73.CoverBand353
import Binary73.CoverBand453
import Binary73.CoverBand553
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
theorem all_covered (q : BaseId) (s : Label) : covered q s := by
  fin_cases q
  · exact coverBase0 s
  · exact coverBase1 s
  · exact coverBase2 s
  · exact coverBase3 s
  · exact coverBase4 s
  · exact coverBase5 s
  · exact coverBase6 s
  · exact coverBase7 s
  · exact coverBase8 s
  · exact coverBase9 s
  · exact coverBase10 s
  · exact coverBase11 s
  · exact coverBase12 s
  · exact coverBase13 s
  · exact coverBase14 s
  · exact coverBase15 s
  · exact coverBase16 s
  · exact coverBase17 s
  · exact coverBase18 s
  · exact coverBase19 s
  · exact coverBase20 s
  · exact coverBase21 s
  · exact coverBase22 s
  · exact coverBase23 s
  · exact coverBase24 s
  · exact coverBase25 s
  · exact coverBase26 s
  · exact coverBase27 s
  · exact coverBase28 s
  · exact coverBase29 s
  · exact coverBase30 s
  · exact coverBase31 s
  · exact coverBase32 s
  · exact coverBase33 s
  · exact coverBase34 s
  · exact coverBase35 s
  · exact coverBase36 s
  · exact coverBase37 s
  · exact coverBase38 s
  · exact coverBase39 s
  · exact coverBase40 s
  · exact coverBase41 s
  · exact coverBase42 s
  · exact coverBase43 s
  · exact coverBase44 s
  · exact coverBase45 s
  · exact coverBase46 s
  · exact coverBase47 s
  · exact coverBase48 s
  · exact coverBase49 s
  · exact coverBase50 s
  · exact coverBase51 s
  · exact coverBase52 s
  · exact coverBase53 s
  · exact coverBase54 s
  · exact coverBase55 s
  · exact coverBase56 s
  · exact coverBase57 s
  · exact coverBase58 s
  · exact coverBase59 s
theorem physical_record {A B G : Mask} {k tau} (pr : LocalProfile A B G k tau)
    (vld : validMask A ∧ validMask B ∧ validMask G) :
    ∃ (n : Fin 7 → Fin 8 → Nat) (q : BaseId) (s : Label) (r : Nat),
      Counts k n ∧ baseA q=A ∧ (∀ l,n l 1%4=baseN q l) ∧ r∈records q s ∧ k 1=ke q s (tag r) := by
  obtain ⟨n,cs⟩ := local_counts pr
  obtain ⟨q,qa,co⟩ := physical_base pr vld cs
  obtain ⟨s,can,ns⟩ := n_coverage co (fun l => cs.leSize l 1)
  obtain ⟨v,eq,ok⟩ := exceptional_model pr cs q s qa ns
  have bit := physical_bit ok
  rw [all_covered q s can] at bit
  obtain ⟨r,mem,rfl⟩ := record_of_bit bit
  exact ⟨n,q,s,r,cs,qa,co,mem,eq⟩
#print axioms physical_record
end Binary73.Coincident52