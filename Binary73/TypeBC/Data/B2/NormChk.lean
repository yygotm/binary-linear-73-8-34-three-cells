import Binary73.TypeBC.Data.B2.Prm
import Binary73.TypeBC.Data.B2.T0.Common

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay Sym

def dflt : Tf := ⟨[], [], 0⟩

theorem rowFull_eq : rowFull = T0.T.toList := by decide +kernel
theorem rowTr_cov : ∀ r ∈ rowFull, ∃ e ∈ rowTr, e.1 = r := by decide +kernel
theorem colTr_cov : ∀ c ∈ colFull, ∃ e ∈ colTr, e.1 = c := by decide +kernel
theorem rowTr_ok : ∀ e ∈ rowTr, e.2.2 < tfs.length ∧ e.2.1 < (rowL d k0).length ∧
    rowImg KK (lis.getD e.2.2 []) (css.getD e.2.2 []) e.1 = (rowL d k0).getD e.2.1 0 ∧
    (∀ l' < 16, (lis.getD e.2.2 []).getD l' 0 < 16 ∧ Lm (tfs.getD e.2.2 dflt) ((lis.getD e.2.2 []).getD l' 0) = l') ∧
    (∀ l < 16, (css.getD e.2.2 []).getD l 0 ≤ 1 ∧
      ∀ p < 16, dotp (Pm (tfs.getD e.2.2 dflt) l p) z0 = (dotp p z0 + (css.getD e.2.2 []).getD l 0) % 2) := by
  decide +kernel
theorem colTr_ok : ∀ e ∈ colTr, e.2.2 < tfs.length ∧ e.2.1 < (colL d 1).length ∧
    (∀ l < 16, Lm (tfs.getD e.2.2 dflt) l = l) ∧
    (∀ l < 16, ∀ p < 16, dotp (Pm (tfs.getD e.2.2 dflt) l p) z0 = dotp p z0) ∧
    push (Pm (tfs.getD e.2.2 dflt) 2) e.1 = (colL d 1).getD e.2.1 0 := by
  decide +kernel

end Binary73.TypeBC.Data.B2
