import Binary73.TypeBC.Sym









namespace Binary73.TypeBC.Replay
open Model Refine Vec VecProof Rows RowTab RowMem Assemble

theorem chain2 (d : CData) (P : Nat → Nat) (hA : ArcOK d) (hR : RealOK d P)
    (ents : List (List Nat)) (pfs : List Pf) (sp : Nat)
    (hsp : ∀ D', Inv2 d P D' → subD D' (ents.getD sp []) = true → (ents.getD sp []).length = 29 → False)
    (hall : ∀ k < ents.length, k ≠ sp → run d ents k (ents.getD k []) (pfs.getD k (.e [] 0)) = true) :
    ∀ n k, ents.length - k = n → k < ents.length → ∀ D', Inv2 d P D' → subD D' (ents.getD k []) = true →
      (ents.getD k []).length = 29 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hn hk D' hD' hs hl
    by_cases e : k = sp
    · subst e; exact hsp D' hD' hs hl
    · have hE := sub_inv d P D' _ hD' hs hl
      apply run_sound d P hA hR ents k _ (pfs.getD k (.e [] 0)) _ hE (hall k hk e)
      intro k' hk' hk'l D'' hD'' hs' hl'
      exact ih (ents.length - k') (by omega) k' rfl hk'l D'' hD'' hs' hl'

theorem cnt_zero (Q l z : Nat) : cnt Q l 0 z = tval Q z := by
  unfold cnt tval count16
  congr 1
  apply List.filter_congr
  intro p _
  have h0 : dotp l 0 = 0 := by unfold dotp par4; simp
  have := dotp_lt p z
  rw [h0, Nat.zero_add, Nat.mod_eq_of_lt this]

theorem term_sound (K : Case) (d : CData) (P : Nat → Nat) (hv : Valid K P) (E : List Nat) (zw : Nat)
    (hz1 : 1 ≤ zw) (hz : zw < 16)
    (hE : ∀ v < 15, gD E v = maskOf (fun Q => tval Q zw == 0) (colL d v))
    (hout : outer K.e zw < 34) :
    ∀ D', Inv2 d P D' → subD D' E = true → E.length = 29 → False := by
  intro D' hD' hs hl
  have hInv := sub_inv d P D' E hD' hs hl
  have h0 : ∀ i < 15, tval (P (i+1)) zw = 0 := by
    intro i hi
    obtain ⟨c, hc, hb⟩ := hInv.2 i (by omega)
    obtain ⟨hc1, hc2⟩ := isReal_col d P i c hi hc
    rw [hE i hi, testBit_maskOf _ _ _ hc1, hc2, colP, tval_mod] at hb
    simpa using hb
  have w := (hv.2 0 (by omega) zw hz (by omega)).1
  unfold weight lams at w
  have hs0 : ((List.range 15).map (fun i => cnt (P (i+1)) (i+1) 0 zw)).sum = 0 := by
    rw [List.sum_eq_zero]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [cnt_zero, h0 i hi]
  rw [hs0] at w
  omega

end Binary73.TypeBC.Replay
