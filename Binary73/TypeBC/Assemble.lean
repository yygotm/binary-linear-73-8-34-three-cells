import Binary73.TypeBC.ReplayProof







namespace Binary73.TypeBC.Assemble
open Model Refine Vec VecProof Rows RowTab RowMem Replay


theorem row_eqs (K : Case) (P : Nat → Nat) (hv : Valid K P) (z : Nat) (hz1 : 1 ≤ z) (hz : z < 16)
    (hq : ∀ u, K.q u z < 2) (p : RP)
    (hK : 4 * p.K + 544 + 2 * ((List.range 16).map (fun u => 1 - K.q u z)).sum =
      16 * outer K.e z + ((List.range 15).map (fun i => 8 * K.m (i+1))).sum)
    (hnum : ∀ j < 15, p.num.getD j 0 = 8 * K.m (j+1) + 2 * ((U0 j).map (fun u => 1 - K.q u z)).sum + 4 * p.K)
    (hbase : ∀ j < 15, p.base.getD j 0 = 2 * ((U1 j).map (fun u => 1 - K.q u z)).sum) :
    ∀ j < 15, ∃ s ≤ p.K, p.num.getD j 0 = p.base.getD j 0 + 8 * s + 16 * tval (P (j+1)) z := by
  set g : Nat → Nat := fun i => tval (P (i+1)) z with hgdef
  have hg : ∀ i < 15, g i ≤ K.m (i+1) := fun i hi => by
    have := tval_le_card (P (i+1)) z; rw [hv.1 i hi] at this; exact this
  have hw0 : ∀ u < 16, 34 ≤ Wt K z g u ∧ Wt K z g u % 4 = 2 * K.q u z := fun u hu => by
    have v := hv.2 u hu z hz (by omega)
    rw [weight_Wt K P hv.1 u z] at v
    exact ⟨v.1, v.2.2⟩
  have hwk : ∀ u ∈ List.range 16, Wt K z g u = 34 + 2 * (1 - K.q u z) +
      4 * ((Wt K z g u - 34 - 2 * (1 - K.q u z)) / 4) := by
    intro u hu
    have hu' := List.mem_range.mp hu
    obtain ⟨h1, h2⟩ := hw0 u hu'
    have := hq u
    rcases Nat.lt_or_ge (K.q u z) 1 with h | h
    · rw [show K.q u z = 0 by omega] at h2 ⊢; omega
    · rw [show K.q u z = 1 by omega] at h2 ⊢; omega
  have tot := walsh_total K z g hg
  rw [sum_decomp (Wt K z g) (fun u => 1 - K.q u z) (fun u => (Wt K z g u - 34 - 2 * (1 - K.q u z)) / 4) _ hwk,
    List.length_range] at tot
  generalize hkdef : (fun u => (Wt K z g u - 34 - 2 * (1 - K.q u z)) / 4) = k at tot hwk
  have hwk' : ∀ u ∈ List.range 16, Wt K z g u = 34 + 2 * (1 - K.q u z) + 4 * k u := by
    intro u hu; rw [← hkdef]; exact hwk u hu
  have hsumk : ((List.range 16).map k).sum = p.K := by omega
  intro j hj
  refine ⟨((List.range 16).map (fun v => k v * dotp (j+1) v)).sum, ?_, ?_⟩
  · rw [← hsumk]
    apply sum_le_of
    intro u _
    have := dotp_lt (j+1) u
    rcases Nat.lt_or_ge (dotp (j+1) u) 1 with h | h
    · rw [show dotp (j+1) u = 0 by omega]; simp
    · rw [show dotp (j+1) u = 1 by omega]; simp
  · have wr := walsh_row K z g hg j hj
    have d0 := sum_decomp (Wt K z g) (fun u => 1 - K.q u z) k (U0 j) (fun u hu => hwk' u (by
      simp only [U0, List.mem_filter] at hu; exact hu.1))
    have d1 := sum_decomp (Wt K z g) (fun u => 1 - K.q u z) k (U1 j) (fun u hu => hwk' u (by
      simp only [U1, List.mem_filter] at hu; exact hu.1))
    rw [d0, d1, (len_U j hj).1, (len_U j hj).2] at wr
    have split := sum_filter_split (fun u => dotp (j+1) u == 0) k (List.range 16)
    have s1 := sum_U1 j k (List.range 16)
    rw [hnum j hj, hbase j hj]
    simp only [U0, U1] at wr split ⊢
    rw [hsumk, s1] at split
    have : g j = tval (P (j+1)) z := rfl
    omega


end Binary73.TypeBC.Assemble
