import Binary73.TypeBC.VecProof












namespace Binary73.TypeBC.Pipe
open Model Refine Vec VecW VecProof



theorem mem_dom (K : Case) (P : Nat → Nat) (hv : Valid K P) (z : Nat) (hz1 : 1 ≤ z) (hz : z < 16)
    (D : Nat → List Nat) (hD : ∀ j < 15, tval (P (j+1)) z ∈ D j) :
    colOf P z ∈ dfs K z 0 (lams.map D) (fun _ => outer K.e z) (sumM K 0 (lams.map D)) := by
  apply dfs_complete
  · simp [lams]
  · unfold lams colOf
    have := fits_range K D (fun j => tval (P (j+1)) z) 15 0
    simp only [Nat.zero_add] at this
    apply this
    intro j hj
    refine ⟨hD j hj, ?_⟩
    have := tval_le_card (P (j+1)) z
    rw [hv.1 j hj] at this
    exact this
  · simp only [final, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    intro u hu
    have w := hv.2 u hu z hz (by omega)
    rw [weight_eq K P hv.1 u z] at w
    exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩

theorem colOf_getD (P : Nat → Nat) (z j : Nat) (hj : j < 15) : (colOf P z).getD j 0 = tval (P (j+1)) z := by
  simp [colOf, lams, List.getD_eq_getElem?_getD, hj]

theorem colOf_length (P : Nat → Nat) (z : Nat) : (colOf P z).length = 15 := by
  simp [colOf, lams]



def domB (K : Case) : Nat → List (List Nat) → Bool
  | _, [] => true
  | i, d :: ds => d.all (fun v => decide (v ≤ K.m (i+1))) && domB K (i+1) ds

theorem domB_ok (K : Case) : ∀ (i : Nat) (ds : List (List Nat)), domB K i ds = true → DomOK K i ds
  | _, [], _ => trivial
  | i, d :: ds, h => by
    simp only [domB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, domB_ok K (i+1) ds h.2⟩



theorem dfs_len (K : Case) (z : Nat) : ∀ (ds : List (List Nat)) (i : Nat) (h : Nat → Nat) (r : Nat) (t : List Nat),
    t ∈ dfs K z i ds h r → t.length = ds.length
  | [], _, _, _, t, ht => by
    simp only [dfs] at ht
    split at ht <;> simp_all
  | d :: ds, i, h, r, t, ht => by
    simp only [dfs, List.mem_flatMap] at ht
    obtain ⟨v, _, ht⟩ := ht
    split at ht
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      simp [dfs_len K z ds _ _ _ t' ht']
    · simp at ht

theorem peel (K : Case) (z i : Nat) (d : List Nat) (ds : List (List Nat)) (h : Nat → Nat) (t : List Nat)
    (ht : t ∈ dfs K z i (d :: ds) h (sumM K i (d :: ds))) :
    ∃ v ∈ d, ∃ t', t = v :: t' ∧ prune2 K z i (fun u => h u + contrib K i u v) (sumM K (i+1) ds) = true ∧
      t' ∈ dfs K z (i+1) ds (fun u => h u + contrib K i u v) (sumM K (i+1) ds) := by
  have hrest : sumM K i (d :: ds) - K.m (i+1) = sumM K (i+1) ds := by simp [sumM]
  simp only [dfs, List.mem_flatMap] at ht
  obtain ⟨v, hv, ht⟩ := ht
  rw [hrest] at ht
  split at ht
  · rename_i hp
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact ⟨v, hv, t', rfl, hp, ht'⟩
  · simp at ht

def acc1 (K : Case) (z v0 : Nat) : Nat → Nat := fun u => outer K.e z + contrib K 0 u v0
def acc2 (K : Case) (z v0 v1 : Nat) : Nat → Nat := fun u => acc1 K z v0 u + contrib K 1 u v1
def pth2 (v0 v1 : Nat) : Nat := 2 ^ v0 ||| 2 ^ (17 + v1)

theorem outer_le (e z : Nat) : outer e z ≤ 16 := by
  unfold outer count16
  exact (List.length_filter_le _ _).trans (by simp)

theorem colBits (K : Case) (z : Nat) (hq : ∀ u, K.q u z < 2) (hub : K.ub ≤ 400)
    (d0 d1 : List Nat) (ds : List (List Nat)) (hlen : ds.length = 13)
    (hdom : DomOK K 0 (d0 :: d1 :: ds)) (hbd : 16 + sumM K 0 (d0 :: d1 :: ds) < 256)
    (MASK : Nat)
    (hjob : ∀ v0 ∈ d0, ∀ v1 ∈ d1, prune2 K z 0 (acc1 K z v0) (sumM K 1 (d1 :: ds)) = true →
      prune2 K z 1 (acc2 K z v0 v1) (sumM K 2 ds) = true →
      Nat.lor (dfsW K z 2 ds (pkL (vecOf (acc2 K z v0 v1))) (sumM K 2 ds) (pth2 v0 v1)) MASK = MASK)
    (t : List Nat) (ht : t ∈ dfs K z 0 (d0 :: d1 :: ds) (fun _ => outer K.e z) (sumM K 0 (d0 :: d1 :: ds))) :
    ∀ j < 15, MASK.testBit (17 * j + t.getD j 0) = true := by
  obtain ⟨v0, hv0, t1, rfl, hp1, ht1⟩ := peel K z 0 d0 (d1 :: ds) _ t ht
  obtain ⟨v1, hv1, t2, rfl, hp2, ht2⟩ := peel K z (0+1) d1 ds _ t1 ht1
  have hp1' : prune2 K z 0 (acc1 K z v0) (sumM K 1 (d1 :: ds)) = true := hp1
  have hp2' : prune2 K z 1 (acc2 K z v0 v1) (sumM K 2 ds) = true := hp2
  have ht2' : t2 ∈ dfs K z 2 ds (acc2 K z v0 v1) (sumM K 2 ds) := ht2
  have hj := hjob v0 hv0 v1 hv1 hp1' hp2'
  obtain ⟨hd0, hd1, hd2⟩ := hdom
  have hm0 := hd0 v0 hv0
  have hm1 := hd1 v1 hv1
  have hbd2 : ∀ u < 16, acc2 K z v0 v1 u + sumM K 2 ds < 256 := by
    intro u _
    have c0 : contrib K 0 u v0 ≤ K.m 1 := contrib_le K 0 u v0 hm0
    have c1 : contrib K 1 u v1 ≤ K.m 2 := contrib_le K 1 u v1 hm1
    have := outer_le K.e z
    have e : sumM K 0 (d0 :: d1 :: ds) = K.m 1 + (K.m 2 + sumM K 2 ds) := rfl
    rw [e] at hbd
    show outer K.e z + contrib K 0 u v0 + contrib K 1 u v1 + sumM K 2 ds < 256
    omega
  obtain ⟨b1, b2⟩ := dfsW_sound K z hq hub ds 2 (acc2 K z v0 v1) (pth2 v0 v1) t2 (by omega) hd2 hbd2 ht2'
  have sub : ∀ b, (dfsW K z 2 ds (pkL (vecOf (acc2 K z v0 v1))) (sumM K 2 ds) (pth2 v0 v1)).testBit b = true →
      MASK.testBit b = true := by
    intro b hb
    rw [← hj]
    simp [Nat.lor_eq, Nat.testBit_or, hb]
  intro j hj15
  match j, hj15 with
  | 0, _ =>
    apply sub; apply b1
    simp [pth2, Nat.testBit_or, Nat.testBit_two_pow_self]
  | 1, _ =>
    apply sub; apply b1
    simp [pth2, Nat.testBit_or, Nat.testBit_two_pow_self]
  | j+2, hj =>
    apply sub
    have hl2 := dfs_len K z ds 2 _ _ t2 ht2'
    have := b2 j (by omega)
    rw [show 17 * (j + 2) = 17 * (2 + j) by ring]
    simpa using this



theorem sum_ind : ∀ k < 8, ((List.range 8).map (fun a => if (k == a) = true then 1 else 0)).sum = 1 := by
  decide

theorem part (f : Nat → Bool) (pi : Nat → Nat) : ∀ l : List Nat, (∀ p ∈ l, pi p < 8) →
    (l.filter f).length = ((List.range 8).map (fun a => (l.filter (fun p => f p && pi p == a)).length)).sum
  | [], _ => by simp
  | x :: l, h => by
    have ih := part f pi l (fun p hp => h p (List.mem_cons_of_mem x hp))
    have hx := h x (List.mem_cons_self ..)
    have e : ∀ a, ((x :: l).filter (fun p => f p && pi p == a)).length =
        (if (f x && pi x == a) = true then 1 else 0) + (l.filter (fun p => f p && pi p == a)).length := by
      intro a
      rw [List.filter_cons]
      split <;> simp_all <;> omega
    rw [List.map_congr_left (fun a _ => e a), List.sum_map_add, ← ih, List.filter_cons]
    cases hf : f x
    · simp
    · have := sum_ind (pi x) hx
      simp only [Bool.true_and, hf]
      rw [this]
      simp
      omega


def cnt8 (pi : Nat → Nat) (P a : Nat) : Nat := count16 (fun p => P.testBit p && pi p == a)

theorem card_cells (pi : Nat → Nat) (hpi : ∀ p < 16, pi p < 8) (P : Nat) :
    card P = ((List.range 8).map (cnt8 pi P)).sum := by
  unfold card cnt8 count16
  exact part _ pi _ (fun p hp => hpi p (List.mem_range.mp hp))

theorem dotp_le (a b : Nat) : dotp a b ≤ 1 := by
  unfold dotp par4; omega

theorem tval_cells (pi : Nat → Nat) (hpi : ∀ p < 16, pi p < 8) (z s : Nat)
    (hz : ∀ p < 16, dotp p z = dotp (pi p) s) (P : Nat) :
    tval P z = ((List.range 8).map (fun a => cnt8 pi P a * dotp a s)).sum := by
  unfold tval
  unfold count16
  rw [part _ pi _ (fun p hp => hpi p (List.mem_range.mp hp))]
  congr 1
  apply List.map_congr_left
  intro a _
  unfold cnt8 count16
  rcases Nat.lt_or_ge (dotp a s) 1 with h0 | h1
  · have hd : dotp a s = 0 := by omega
    rw [hd, Nat.mul_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp
    have hp16 := List.mem_range.mp hp
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro hc h2
    have h1 := hc.2
    rw [hz p hp16, h2, hd] at h1
    simp at h1
  · have hd : dotp a s = 1 := by have := dotp_le a s; omega
    rw [hd, Nat.mul_one]
    congr 1
    apply List.filter_congr
    intro p hp
    have hp16 := List.mem_range.mp hp
    cases hP : P.testBit p <;> cases hpa : (pi p == a) <;> simp_all

theorem cnt8_le (pi : Nat → Nat) (hcell : ∀ a < 8, count16 (fun p => pi p == a) ≤ 2) (P a : Nat) (ha : a < 8) :
    cnt8 pi P a ≤ 2 := by
  refine le_trans ?_ (hcell a ha)
  unfold cnt8 count16
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro p _ h
  simp only [Bool.and_eq_true] at h
  exact h.2




def dig (code a : Nat) : Nat := code / 3 ^ a % 3

def tsum (code s : Nat) : Nat := ((List.range 8).map (fun a => dig code a * dotp a s)).sum



def rowOK (m j : Nat) (Z : List (Nat × Nat)) (s4 : Nat) (D : List Nat) : Bool :=
  (List.range 6561).all (fun code =>
    !(decide (((List.range 8).map (dig code)).sum = m) && Z.all (fun x => x.1.testBit (17 * j + tsum code x.2)))
      || D.contains (tsum code s4))

theorem digits (c : Nat → Nat) (hc : ∀ a < 8, c a ≤ 2) :
    ((List.range 8).map (fun a => c a * 3 ^ a)).sum < 6561 ∧
    ∀ a < 8, dig ((List.range 8).map (fun a => c a * 3 ^ a)).sum a = c a := by
  have h0 := hc 0 (by omega); have h1 := hc 1 (by omega); have h2 := hc 2 (by omega)
  have h3 := hc 3 (by omega); have h4 := hc 4 (by omega); have h5 := hc 5 (by omega)
  have h6 := hc 6 (by omega); have h7 := hc 7 (by omega)
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil]
  norm_num
  refine ⟨by omega, ?_⟩
  intro a ha
  unfold dig
  interval_cases a <;> norm_num <;> omega

theorem row_sound (pi : Nat → Nat) (hpi : ∀ p < 16, pi p < 8)
    (hcell : ∀ a < 8, count16 (fun p => pi p == a) ≤ 2)
    (m j : Nat) (Z : List (Nat × Nat)) (s4 z4 : Nat) (D : List Nat)
    (hz4 : ∀ p < 16, dotp p z4 = dotp (pi p) s4)
    (hok : rowOK m j Z s4 D = true) (P : Nat) (hc : card P = m)
    (hZ : ∀ x ∈ Z, ∃ z, (∀ p < 16, dotp p z = dotp (pi p) x.2) ∧ x.1.testBit (17 * j + tval P z) = true) :
    tval P z4 ∈ D := by
  have hcl : ∀ a < 8, cnt8 pi P a ≤ 2 := fun a ha => cnt8_le pi hcell P a ha
  obtain ⟨hlt, hdig⟩ := digits (cnt8 pi P) hcl
  set code := ((List.range 8).map (fun a => cnt8 pi P a * 3 ^ a)).sum
  have ht : ∀ s, tsum code s = ((List.range 8).map (fun a => cnt8 pi P a * dotp a s)).sum := by
    intro s
    unfold tsum
    rw [List.map_congr_left (fun a ha => by rw [hdig a (List.mem_range.mp ha)])]
  have hsum : ((List.range 8).map (dig code)).sum = m := by
    rw [← hc, card_cells pi hpi P]
    rw [List.map_congr_left (fun a ha => hdig a (List.mem_range.mp ha))]
  unfold rowOK at hok
  rw [List.all_eq_true] at hok
  have := hok code (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq] at this
  rcases this with h | h
  · exfalso
    have hall : Z.all (fun x => x.1.testBit (17 * j + tsum code x.2)) = true := by
      rw [List.all_eq_true]
      intro x hx
      obtain ⟨z, hzs, hb⟩ := hZ x hx
      rw [ht, ← tval_cells pi hpi z x.2 hzs P]
      exact hb
    rw [h hsum] at hall
    exact Bool.false_ne_true hall
  · rw [List.contains_iff_mem, ht, ← tval_cells pi hpi z4 s4 hz4 P] at h
    exact h

end Binary73.TypeBC.Pipe
