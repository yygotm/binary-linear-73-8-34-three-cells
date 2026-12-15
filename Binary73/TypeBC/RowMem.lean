import Binary73.TypeBC.RowTab








namespace Binary73.TypeBC.RowMem
open Model Refine Vec VecProof Rows RowTab


theorem weight_Wt (K : Case) (P : Nat → Nat) (hc : ∀ i < 15, card (P (i+1)) = K.m (i+1)) (u z : Nat) :
    weight K P u z = Wt K z (fun i => tval (P (i+1)) z) u := by
  rw [weight_eq K P hc u z]
  unfold Wt colOf lams
  have := total_range K (fun j => tval (P (j+1)) z) u 15 0
  simp only [Nat.zero_add] at this
  rw [this]

theorem sum_filter_split (q : Nat → Bool) (f : Nat → Nat) : ∀ L : List Nat,
    ((L.filter q).map f).sum + ((L.filter (fun u => !q u)).map f).sum = (L.map f).sum
  | [] => by simp
  | u :: L => by
    have ih := sum_filter_split q f L
    cases h : q u <;> simp [List.filter_cons, h] <;> omega

theorem sum_U1 (j : Nat) (k : Nat → Nat) : ∀ L : List Nat,
    ((L.filter (fun u => !(dotp (j+1) u == 0))).map k).sum = (L.map (fun u => k u * dotp (j+1) u)).sum
  | [] => by simp
  | u :: L => by
    have ih := sum_U1 j k L
    have hl := dotp_lt (j+1) u
    by_cases h : dotp (j+1) u = 0
    · simp [List.filter_cons, h, ih]
    · have h1 : dotp (j+1) u = 1 := by omega
      simp [List.filter_cons, h1, ih]

theorem sum_decomp (W a k : Nat → Nat) : ∀ L : List Nat, (∀ u ∈ L, W u = 34 + 2 * a u + 4 * k u) →
    (L.map W).sum = 34 * L.length + 2 * (L.map a).sum + 4 * (L.map k).sum
  | [], _ => by simp
  | u :: L, h => by
    have ih := sum_decomp W a k L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hu := h u (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, hu]; ring

theorem pack_sum (ms : List Nat) (hms : ∀ u < 16, ms.getD u 0 = maskU u) (k : Nat → Nat) :
    ∀ L : List Nat, (∀ u ∈ L, u < 16) →
      (L.map (fun v => k v * ms.getD v 0)).sum = pk 15 (fun j => (L.map (fun v => k v * dotp (j+1) v)).sum)
  | [], _ => by simp [pk_zero]
  | u :: L, h => by
    have ih := pack_sum ms hms k L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    rw [ih, hms u (h u (List.mem_cons_self ..)), maskU, pk_mul, pk_add]

theorem sOf_pk (h : Nat → Nat) (hb : ∀ i < 15, h i < 4096) (j : Nat) (hj : j < 15) :
    sOf (pk 15 h) j = h j := by
  unfold sOf
  have := blk_pk j 1 15 h (by omega) hb
  rw [pow_one] at this
  rw [this]
  simp [pk]

theorem sum_le_of (f g : Nat → Nat) : ∀ L : List Nat, (∀ u ∈ L, f u ≤ g u) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => by simp
  | u :: L, h => by
    have ih := sum_le_of f g L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h u (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]; omega


theorem row_mem_core (K : Case) (z : Nat) (g : Nat → Nat) (hg : ∀ i < 15, g i ≤ K.m (i+1))
    (hw0 : ∀ u < 16, 34 ≤ Wt K z g u ∧ Wt K z g u % 4 = 2 * K.q u z)
    (hq : ∀ u, K.q u z < 2) (p : RP) (T : Tr) (ms : List Nat) (hms : ∀ u < 16, ms.getD u 0 = maskU u)
    (hKs : p.K < 4096)
    (hK : 4 * p.K + 544 + 2 * ((List.range 16).map (fun u => 1 - K.q u z)).sum =
      16 * outer K.e z + ((List.range 15).map (fun i => 8 * K.m (i+1))).sum)
    (hnum : ∀ j < 15, p.num.getD j 0 = 8 * K.m (j+1) + 2 * ((U0 j).map (fun u => 1 - K.q u z)).sum + 4 * p.K)
    (hbase : ∀ j < 15, p.base.getD j 0 = 2 * ((U1 j).map (fun u => 1 - K.q u z)).sum)
    (hmm : ∀ j < 15, p.mm.getD j 0 = K.m (j+1))
    (hchk : enumF p T ms 16 0 p.K 0 = true) :
    keyL ((List.range 15).map g) ∈ T.toList := by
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
  have hS' : ((List.range 16).map (fun v => k (0+v) * ms.getD (0+v) 0)).sum =
      pk 15 (fun j => ((List.range 16).map (fun v => k v * dotp (j+1) v)).sum) := by
    simp only [Nat.zero_add]
    exact pack_sum ms hms k _ (fun u hu => List.mem_range.mp hu)
  generalize hSdef : ((List.range 16).map (fun v => k (0+v) * ms.getD (0+v) 0)).sum = S at hS'
  have hsj : ∀ j < 15, ((List.range 16).map (fun v => k v * dotp (j+1) v)).sum ≤ p.K := by
    intro j _
    rw [← hsumk]
    apply sum_le_of
    intro u _
    have := dotp_lt (j+1) u
    rcases Nat.lt_or_ge (dotp (j+1) u) 1 with h | h
    · rw [show dotp (j+1) u = 0 by omega]; simp
    · rw [show dotp (j+1) u = 1 by omega]; simp
  have hsOf : ∀ j < 15, sOf S j = ((List.range 16).map (fun v => k v * dotp (j+1) v)).sum := by
    intro j hj
    rw [hS']
    exact sOf_pk _ (fun i hi => by have := hsj i hi; omega) j hj
  have hrow : ∀ j < 15, p.num.getD j 0 - subOf p S j = 16 * g j ∧ subOf p S j ≤ p.num.getD j 0 := by
    intro j hj
    have wr := walsh_row K z g hg j hj
    have d0 := sum_decomp (Wt K z g) (fun u => 1 - K.q u z) k (U0 j) (fun u hu => hwk' u (by
      simp only [U0, List.mem_filter] at hu; exact hu.1))
    have d1 := sum_decomp (Wt K z g) (fun u => 1 - K.q u z) k (U1 j) (fun u hu => hwk' u (by
      simp only [U1, List.mem_filter] at hu; exact hu.1))
    rw [d0, d1, (len_U j hj).1, (len_U j hj).2] at wr
    have split := sum_filter_split (fun u => dotp (j+1) u == 0) k (List.range 16)
    have s1 := sum_U1 j k (List.range 16)
    unfold subOf
    rw [hnum j hj, hbase j hj, hsOf j hj]
    simp only [U0, U1] at wr split ⊢
    rw [hsumk, s1] at split
    constructor <;> omega
  have hok : (List.range 15).all (okJ p S) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hj' := List.mem_range.mp hj
    obtain ⟨e, le⟩ := hrow j hj'
    unfold okJ gOf
    rw [e, hmm j hj']
    have h16 : (16 * g j) % 16 = 0 := by omega
    have h' : 16 * g j / 16 ≤ K.m (j+1) := by have := hg j hj'; omega
    simp only [le, h16, h', decide_true, Bool.and_self, beq_self_eq_true]
  have hgOf : (List.range 15).map (gOf p S) = (List.range 15).map g := by
    apply List.map_congr_left
    intro j hj
    unfold gOf
    rw [(hrow j (List.mem_range.mp hj)).1]
    omega
  have leaf := enumF_sound p T ms 16 0 p.K 0 hchk k (by simpa using hsumk)
  rw [Nat.zero_add, hSdef] at leaf
  unfold leafOK at leaf
  rw [hok] at leaf
  simp only [Bool.not_true, Bool.false_or] at leaf
  rw [hgOf] at leaf
  exact Tr.find_mem T _ leaf


theorem row_mem (K : Case) (P : Nat → Nat) (hv : Valid K P) (z : Nat) (hz1 : 1 ≤ z) (hz : z < 16)
    (hq : ∀ u, K.q u z < 2) (p : RP) (T : Tr) (ms : List Nat) (hms : ∀ u < 16, ms.getD u 0 = maskU u)
    (hKs : p.K < 4096)
    (hK : 4 * p.K + 544 + 2 * ((List.range 16).map (fun u => 1 - K.q u z)).sum =
      16 * outer K.e z + ((List.range 15).map (fun i => 8 * K.m (i+1))).sum)
    (hnum : ∀ j < 15, p.num.getD j 0 = 8 * K.m (j+1) + 2 * ((U0 j).map (fun u => 1 - K.q u z)).sum + 4 * p.K)
    (hbase : ∀ j < 15, p.base.getD j 0 = 2 * ((U1 j).map (fun u => 1 - K.q u z)).sum)
    (hmm : ∀ j < 15, p.mm.getD j 0 = K.m (j+1))
    (hchk : enumF p T ms 16 0 p.K 0 = true) :
    keyL ((List.range 15).map (fun j => tval (P (j+1)) z)) ∈ T.toList := by
  apply row_mem_core K z (fun j => tval (P (j+1)) z) (fun i hi => by
      have := tval_le_card (P (i+1)) z; rw [hv.1 i hi] at this; exact this)
    (fun u hu => by
      have v := hv.2 u hu z hz (by omega)
      rw [weight_Wt K P hv.1 u z] at v
      exact ⟨v.1, v.2.2⟩)
    hq p T ms hms hKs hK hnum hbase hmm hchk

end Binary73.TypeBC.RowMem
