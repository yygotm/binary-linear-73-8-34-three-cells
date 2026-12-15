import Binary73.Cover53
import Binary73.RejectBand053
import Binary73.RejectBand153
import Binary73.RejectBand253
import Binary73.RejectBand353
import Binary73.RejectBand453
import Binary73.RejectBand553
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
set_option maxRecDepth 32768

theorem all_conflicts (q : BaseId) : conflictsChecked q=true := by
  fin_cases q
  · exact rejectBase0
  · exact rejectBase1
  · exact rejectBase2
  · exact rejectBase3
  · exact rejectBase4
  · exact rejectBase5
  · exact rejectBase6
  · exact rejectBase7
  · exact rejectBase8
  · exact rejectBase9
  · exact rejectBase10
  · exact rejectBase11
  · exact rejectBase12
  · exact rejectBase13
  · exact rejectBase14
  · exact rejectBase15
  · exact rejectBase16
  · exact rejectBase17
  · exact rejectBase18
  · exact rejectBase19
  · exact rejectBase20
  · exact rejectBase21
  · exact rejectBase22
  · exact rejectBase23
  · exact rejectBase24
  · exact rejectBase25
  · exact rejectBase26
  · exact rejectBase27
  · exact rejectBase28
  · exact rejectBase29
  · exact rejectBase30
  · exact rejectBase31
  · exact rejectBase32
  · exact rejectBase33
  · exact rejectBase34
  · exact rejectBase35
  · exact rejectBase36
  · exact rejectBase37
  · exact rejectBase38
  · exact rejectBase39
  · exact rejectBase40
  · exact rejectBase41
  · exact rejectBase42
  · exact rejectBase43
  · exact rejectBase44
  · exact rejectBase45
  · exact rejectBase46
  · exact rejectBase47
  · exact rejectBase48
  · exact rejectBase49
  · exact rejectBase50
  · exact rejectBase51
  · exact rejectBase52
  · exact rejectBase53
  · exact rejectBase54
  · exact rejectBase55
  · exact rejectBase56
  · exact rejectBase57
  · exact rejectBase58
  · exact rejectBase59

theorem no_fitting_profile {A B G : Mask} {k : Fin 8 → Label → Nat} {tau : Fin 8 → ℤ}
    (va : validMask A) (vb : validMask B) (vg : validMask G) (pr : LocalProfile A B G k tau)
    (k0 : Label) (kn : k0≠0) (kl : k0.val<4) (side : Bool) : ¬ Fits k k0 side := by
  intro fits
  have vld := And.intro va (And.intro vb vg)
  obtain ⟨n,q,s,r,cs,qa,co,mem,row⟩ := physical_record pr vld
  have ck := List.all_eq_true.mp (List.all_eq_true.mp (all_conflicts q) s (List.mem_finRange _)) r mem
  have checkedRow : RecOK q s r := of_decide_eq_true ck
  have eqRow := row.trans (funext checkedRow.1)
  let j : Fin 3 := ⟨k0.val-1,by omega⟩
  have pos : k0.val≠0 := fun eq => kn (Fin.ext eq)
  have jEq : kernelLabel j=k0 := Fin.ext (by change k0.val-1+1=k0.val; omega)
  let w := certByte r j side
  let x := sliceAddr (xSide w) (xLow w)
  let y := sliceAddr (ySide w) (yLow w)
  obtain ⟨fl,xn,yn,add,bad⟩ := checkedRow.2 j side
  change flips (kernelLabel j) side (flipZ w) (flipU w)=true at fl
  rw [jEq] at fl
  change plusAddr x (lowAddr (flipZ w) (flipU w))=y at add
  have xd : plusAddr x (lowAddr (flipZ w) (flipU w))≠origin := add ▸ yn
  have h := fits (flipZ w) (flipU w) fl x xn xd
  rw [add] at h
  have xup := physical_upper pr vld cs q qa co (xSide w) (xLow w)
  have yup := physical_upper pr vld cs q qa co (ySide w) (yLow w)
  rw [eqRow] at xup yup
  change room k x≤upperRoom q (entryRow r) (xSide w) (xLow w) at xup
  change room k y≤upperRoom q (entryRow r) (ySide w) (yLow w) at yup
  exact (not_lt_of_ge (h.trans (add_le_add xup yup))) bad

theorem coincident_exclusion : Heavy71 → CoincidentExclusion := by
  intro heavy C U Q cell hc al e ew en ed ez
  obtain ⟨A,B,G,k,tau,k0,side,⟨va,vb,vg⟩,pr,kn,kl,fits⟩ :=
    physical_valid_profile heavy cell (show Coincident U Q e from ⟨hc,al,ew,en,ed,ez⟩)
  exact no_fitting_profile va vb vg pr k0 kn kl side fits

theorem parent_coverage : ParentCoverage := coverage_of_coincident coincident_exclusion

-- Size of the finite covering table, counted by base and selector.
theorem record_count :
    ((List.finRange 60).map (fun q => ((List.finRange 16).map
      (fun s => (records q s).length)).sum)).sum=732 := by decide +kernel

#check coincident_exclusion
#check parent_coverage
#print axioms no_fitting_profile
#print axioms coincident_exclusion
#print axioms parent_coverage
end Binary73.Coincident52