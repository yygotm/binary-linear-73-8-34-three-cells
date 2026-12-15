import Binary73.TypeBC.Small.B0a.C2
import Binary73.TypeBC.Small.B0a.C5
import Binary73.TypeBC.Small.B0a.C7
import Binary73.TypeBC.Small.B0a.C9
import Binary73.TypeBC.Small.B0a.C11
import Binary73.TypeBC.Small.B0a.C12




namespace Binary73.TypeBC.Small.B0a
open Model Refine Vec VecW VecProof Pipe

def Z : List (Nat × Nat) := [(C2.MASK, 1), (C5.MASK, 2), (C7.MASK, 3), (C9.MASK, 4), (C11.MASK, 5), (C12.MASK, 6)]
def D2 : List (List Nat) := [[0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 3, 4], [0, 1, 4, 5], [0, 1, 4, 5], [0, 1, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 3, 4], [0, 1, 4, 5], [0, 1, 4, 5], [0, 1, 4, 5]]

theorem r0 : rowOK (K.m 1) 0 Z 7 (D2.getD 0 []) = true := by decide +kernel
theorem r1 : rowOK (K.m 2) 1 Z 7 (D2.getD 1 []) = true := by decide +kernel
theorem r2 : rowOK (K.m 3) 2 Z 7 (D2.getD 2 []) = true := by decide +kernel
theorem r3 : rowOK (K.m 4) 3 Z 7 (D2.getD 3 []) = true := by decide +kernel
theorem r4 : rowOK (K.m 5) 4 Z 7 (D2.getD 4 []) = true := by decide +kernel
theorem r5 : rowOK (K.m 6) 5 Z 7 (D2.getD 5 []) = true := by decide +kernel
theorem r6 : rowOK (K.m 7) 6 Z 7 (D2.getD 6 []) = true := by decide +kernel
theorem r7 : rowOK (K.m 8) 7 Z 7 (D2.getD 7 []) = true := by decide +kernel
theorem r8 : rowOK (K.m 9) 8 Z 7 (D2.getD 8 []) = true := by decide +kernel
theorem r9 : rowOK (K.m 10) 9 Z 7 (D2.getD 9 []) = true := by decide +kernel
theorem r10 : rowOK (K.m 11) 10 Z 7 (D2.getD 10 []) = true := by decide +kernel
theorem r11 : rowOK (K.m 12) 11 Z 7 (D2.getD 11 []) = true := by decide +kernel
theorem r12 : rowOK (K.m 13) 12 Z 7 (D2.getD 12 []) = true := by decide +kernel
theorem r13 : rowOK (K.m 14) 13 Z 7 (D2.getD 13 []) = true := by decide +kernel
theorem r14 : rowOK (K.m 15) 14 Z 7 (D2.getD 14 []) = true := by decide +kernel

theorem rows_ok : ∀ j < 15, rowOK (K.m (j+1)) j Z 7 (D2.getD j []) = true := by
  intro j hj
  interval_cases j
  exacts [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]

theorem d2_eq : lams.map (fun j => D2.getD j []) = D2 := by decide +kernel
theorem d2_dom : DomOK K 0 D2 := domB_ok K 0 _ (by decide +kernel)
theorem last : dfsW K 14 0 D2 (pkL (vecOf (fun _ => outer K.e 14))) (sumM K 0 D2) 0 = 0 := by decide +kernel

theorem none (P : Nat → Nat) : ¬ Valid K P := by
  intro hv
  have hD : ∀ j < 15, tval (P (j+1)) 14 ∈ D2.getD j [] := by
    intro j hj
    apply row_sound pi hpi hcell (K.m (j+1)) j Z 7 14 (D2.getD j []) (by decide +kernel) (rows_ok j hj)
      (P (j+1)) (hv.1 j hj)
    intro x hx
    simp only [Z, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by decide +kernel, C2.bits P hv j hj⟩
    · exact ⟨5, by decide +kernel, C5.bits P hv j hj⟩
    · exact ⟨7, by decide +kernel, C7.bits P hv j hj⟩
    · exact ⟨9, by decide +kernel, C9.bits P hv j hj⟩
    · exact ⟨11, by decide +kernel, C11.bits P hv j hj⟩
    · exact ⟨12, by decide +kernel, C12.bits P hv j hj⟩
  have hmem := mem_dom K P hv 14 (by omega) (by omega) (fun j => D2.getD j []) hD
  rw [d2_eq] at hmem
  have h := (dfsW_sound K 14 (hq 14) hub D2 0 (fun _ => outer K.e 14) 0 (colOf P 14) (by decide) d2_dom
    (fun _ _ => by decide +kernel) hmem).2 0 (by rw [colOf_length]; omega)
  rw [last] at h
  simp at h

end Binary73.TypeBC.Small.B0a
