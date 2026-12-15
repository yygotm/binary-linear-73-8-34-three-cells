import Binary73.TypeBC.Replay









namespace Binary73.TypeBC.Replay
open Model Refine Vec VecProof Rows RowTab RowMem



def keyF (a : Nat) (l : List Nat) : Nat := l.foldl (fun a x => 8 * a + x) a

theorem keyF_eq : ∀ (l : List Nat) (a : Nat), keyF a l = a * 8 ^ l.length + keyF 0 l
  | [], a => by simp [keyF]
  | x :: l, a => by
    simp only [keyF, List.foldl_cons] at *
    rw [show (fun a x => 8 * a + x) = (fun (a x : Nat) => 8 * a + x) from rfl]
    have h1 := keyF_eq l (8 * a + x)
    have h2 := keyF_eq l (8 * 0 + x)
    simp only [keyF] at h1 h2
    rw [h1, h2, List.length_cons, pow_succ]
    ring

theorem keyF_lt : ∀ (l : List Nat), (∀ x ∈ l, x < 8) → keyF 0 l < 8 ^ l.length
  | [], _ => by simp [keyF]
  | x :: l, h => by
    have := keyF_eq l (8 * 0 + x)
    simp only [keyF, List.foldl_cons] at this ⊢
    rw [this, List.length_cons, pow_succ]
    have hx := h x (List.mem_cons_self ..)
    have hl := keyF_lt l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [keyF] at hl
    nlinarith

theorem dig_keyL (l : List Nat) (hl : l.length = 15) (h8 : ∀ x ∈ l, x < 8) (i : Nat) (hi : i < 15) :
    dig (keyL l) i = l.getD i 0 := by
  have hi' : i < l.length := by omega
  have hget : l.getD i 0 = l[i] := by simp [List.getD_eq_getElem?_getD, hi']
  have hsplit : l = l.take i ++ l[i] :: l.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons hi', List.take_append_drop]
  have hkey : keyL l = (keyF 0 (l.take i) * 8 + l[i]) * 8 ^ (14 - i) + keyF 0 (l.drop (i+1)) := by
    conv_lhs => rw [hsplit]
    unfold keyL
    rw [List.foldl_append, List.foldl_cons]
    have := keyF_eq (l.drop (i+1)) (8 * keyF 0 (l.take i) + l[i])
    simp only [keyF] at this ⊢
    rw [this, List.length_drop, hl, show 15 - (i+1) = 14 - i by omega]
    ring
  have hlt := keyF_lt (l.drop (i+1)) (fun x hx => h8 x (List.mem_of_mem_drop hx))
  rw [List.length_drop, hl, show 15 - (i+1) = 14 - i by omega] at hlt
  have hx : l[i] < 8 := h8 _ (List.getElem_mem ..)
  have hn : 0 < 8 ^ (14 - i) := by positivity
  have e : ((keyF 0 (l.take i) * 8 + l[i]) * 8 ^ (14 - i) + keyF 0 (l.drop (i+1))) / 8 ^ (14 - i) =
      keyF 0 (l.take i) * 8 + l[i] := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hlt, Nat.zero_add]
  unfold dig
  rw [hkey, e, hget]
  omega



theorem tval_mod (P z : Nat) : tval (P % 65536) z = tval P z := by
  unfold tval count16
  congr 1
  apply List.filter_congr
  intro p hp
  have hp' := List.mem_range.mp hp
  rw [show (65536 : Nat) = 2 ^ 16 by norm_num, Nat.testBit_mod_two_pow]
  simp [hp']

theorem dig_rowKey (P : Nat → Nat) (z : Nat) (h8 : ∀ j < 15, tval (P (j+1)) z < 8) (i : Nat) (hi : i < 15) :
    dig (rowKey P z) i = tval (P (i+1)) z := by
  unfold rowKey
  rw [dig_keyL _ (by simp) (by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact h8 j hj) i hi]
  simp [List.getD_eq_getElem?_getD, hi]


def IsReal (d : CData) (P : Nat → Nat) (v c : Nat) : Prop :=
  (v < 15 ∧ c < (colL d v).length ∧ (colL d v).getD c 0 = colP P v) ∨
  (15 ≤ v ∧ v < 29 ∧ c < (rowL d (v - 15)).length ∧ (rowL d (v - 15)).getD c 0 = rowKey P (zOf d (v - 15)))

def Inv2 (d : CData) (P : Nat → Nat) (D : List Nat) : Prop :=
  D.length = 29 ∧ ∀ v < 29, ∃ c, IsReal d P v c ∧ (gD D v).testBit c = true


def RealOK (d : CData) (P : Nat → Nat) : Prop :=
  ∀ k < 14, ∀ j < 15, tval (P (j+1)) (zOf d k) < 8

theorem gD_set (D : List Nat) (j x v : Nat) (hj : j < D.length) :
    gD (D.set j x) v = if v = j then x else gD D v := by
  unfold gD
  by_cases h : v = j
  · subst h; simp [List.getD_eq_getElem?_getD, hj]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set, h, Ne.symm h]

theorem inv_set (d : CData) (P : Nat → Nat) (D : List Nat) (hD : Inv2 d P D) (j x : Nat)
    (hx : ∀ c, IsReal d P j c → (gD D j).testBit c = true → x.testBit c = true) :
    Inv2 d P (D.set j x) := by
  obtain ⟨hl, hw⟩ := hD
  refine ⟨by simp [hl], ?_⟩
  intro v hv
  obtain ⟨c, hc, hb⟩ := hw v hv
  refine ⟨c, hc, ?_⟩
  by_cases hj : j < D.length
  · rw [gD_set D j x v hj]
    by_cases e : v = j
    · subst e; simp only [if_true]; exact hx c hc hb
    · simp only [e, if_false]; exact hb
  · rw [List.set_eq_of_length_le (by omega)]; exact hb

theorem getD_map_range (g : Nat → Nat) (a n : Nat) (ha : a < n) :
    ((List.range n).map g).getD a 0 = g a := by
  simp [List.getD_eq_getElem?_getD, ha]

theorem arcC_bit (d : CData) (hA : ArcOK d) (i k c : Nat) (hi : i < 15) (hk : k < 14)
    (hc : c < (colL d i).length) (h8 : tval ((colL d i).getD c 0) (zOf d k) < 8) :
    ((aC d i k).getD (tval ((colL d i).getD c 0) (zOf d k)) 0).testBit c = true := by
  rw [hA.1 i hi k hk, getD_map_range _ _ _ h8, testBit_maskOf _ _ _ hc]
  simp

theorem arcR_bit (d : CData) (hA : ArcOK d) (k i r : Nat) (hk : k < 14) (hi : i < 15)
    (hr : r < (rowL d k).length) :
    ((aR d k i).getD (dig ((rowL d k).getD r 0) i) 0).testBit r = true := by
  rw [hA.2 k hk i hi, getD_map_range _ _ _ (by unfold dig; omega), testBit_maskOf _ _ _ hr]
  simp

theorem orFold_bit (g : Nat → Nat) (b : Nat) : ∀ (L : List Nat) (acc : Nat) (y : Nat),
    (y ∈ L ∧ (g y).testBit b = true) ∨ acc.testBit b = true →
    ((L.map g).foldl (· ||| ·) acc).testBit b = true
  | [], acc, y, h => by
    rcases h with ⟨h, _⟩ | h
    · simp at h
    · simpa using h
  | x :: L, acc, y, h => by
    simp only [List.map_cons, List.foldl_cons]
    apply orFold_bit g b L (acc ||| g x) y
    rcases h with ⟨hy, hg⟩ | h
    · rcases List.mem_cons.mp hy with e | hy'
      · subst e; right; rw [Nat.testBit_or, hg]; simp
      · left; exact ⟨hy', hg⟩
    · right; rw [Nat.testBit_or, h]; simp



theorem isReal_col (d : CData) (P : Nat → Nat) (i c : Nat) (hi : i < 15) (h : IsReal d P i c) :
    c < (colL d i).length ∧ (colL d i).getD c 0 = colP P i := by
  rcases h with ⟨_, h1, h2⟩ | ⟨h, _⟩
  · exact ⟨h1, h2⟩
  · omega

theorem isReal_row (d : CData) (P : Nat → Nat) (v r : Nat) (hv : 15 ≤ v) (h : IsReal d P v r) :
    r < (rowL d (v - 15)).length ∧ (rowL d (v - 15)).getD r 0 = rowKey P (zOf d (v - 15)) := by
  rcases h with ⟨h, _⟩ | ⟨_, _, h1, h2⟩
  · omega
  · exact ⟨h1, h2⟩

theorem len_aC (d : CData) (hA : ArcOK d) (i k : Nat) (hi : i < 15) (hk : k < 14) : (aC d i k).length = 8 := by
  rw [hA.1 i hi k hk]; simp
theorem len_aR (d : CData) (hA : ArcOK d) (k i : Nat) (hk : k < 14) (hi : i < 15) : (aR d k i).length = 8 := by
  rw [hA.2 k hk i hi]; simp


theorem colVal (d : CData) (P : Nat → Nat) (i c k : Nat) (hc : (colL d i).getD c 0 = colP P i) :
    tval ((colL d i).getD c 0) (zOf d k) = tval (P (i+1)) (zOf d k) := by
  rw [hc, colP, tval_mod]

theorem rowVal (d : CData) (P : Nat → Nat) (hR : RealOK d P) (k r i : Nat) (hk : k < 14) (hi : i < 15)
    (hr : (rowL d k).getD r 0 = rowKey P (zOf d k)) :
    dig ((rowL d k).getD r 0) i = tval (P (i+1)) (zOf d k) := by
  rw [hr, dig_rowKey P _ (hR k hk) i hi]

theorem arcOp_bit (d : CData) (P : Nat → Nat) (hA : ArcOK d) (hR : RealOK d P) (D : List Nat)
    (hD : Inv2 d P D) (i j : Nat) :
    ∀ c, IsReal d P j c → (gD D j).testBit c = true → (arcOp d D i j).testBit c = true := by
  intro c hcj hbj
  unfold arcOp
  split_ifs with h1 h2
  ·                 
    obtain ⟨ci, hci, hbi⟩ := hD.2 i (by omega)
    obtain ⟨hci1, hci2⟩ := isReal_col d P i ci h1.1 hci
    obtain ⟨hc1, hc2⟩ := isReal_row d P j c h1.2.1 hcj
    have hk : j - 15 < 14 := by omega
    have e1 := colVal d P i ci (j - 15) hci2
    have e2 := rowVal d P hR (j - 15) c i hk h1.1 hc2
    have h8 : tval (P (i+1)) (zOf d (j - 15)) < 8 := hR _ hk i h1.1
    rw [Nat.testBit_and, hbj, Bool.true_and]
    apply orSel_bit (gD D i) _ _ (tval (P (i+1)) (zOf d (j - 15))) ci c
    · rw [len_aC d hA i _ h1.1 hk]; exact h8
    · rw [len_aR d hA _ i hk h1.1]; exact h8
    · exact hbi
    · have := arcC_bit d hA i (j - 15) ci h1.1 hk hci1 (by rw [e1]; exact h8)
      rwa [e1] at this
    · have := arcR_bit d hA (j - 15) i c hk h1.1 hc1
      rwa [e2] at this
  ·                 
    obtain ⟨ri, hri, hbi⟩ := hD.2 i (by omega)
    obtain ⟨hri1, hri2⟩ := isReal_row d P i ri h2.1 hri
    obtain ⟨hc1, hc2⟩ := isReal_col d P j c h2.2.2 hcj
    have hk : i - 15 < 14 := by omega
    have e1 := rowVal d P hR (i - 15) ri j hk h2.2.2 hri2
    have e2 := colVal d P j c (i - 15) hc2
    have h8 : tval (P (j+1)) (zOf d (i - 15)) < 8 := hR _ hk j h2.2.2
    rw [Nat.testBit_and, hbj, Bool.true_and]
    apply orSel_bit (gD D i) _ _ (tval (P (j+1)) (zOf d (i - 15))) ri c
    · rw [len_aR d hA _ j hk h2.2.2]; exact h8
    · rw [len_aC d hA j _ h2.2.2 hk]; exact h8
    · exact hbi
    · have := arcR_bit d hA (i - 15) j ri hk h2.2.2 hri1
      rwa [e1] at this
    · have := arcC_bit d hA j (i - 15) c h2.2.2 hk hc1 (by rw [e2]; exact h8)
      rwa [e2] at this
  · exact hbj

theorem pairOp_bit (d : CData) (P : Nat → Nat) (hA : ArcOK d) (hR : RealOK d P) (D : List Nat)
    (hD : Inv2 d P D) (i j : Nat) :
    ∀ c, IsReal d P j c → (gD D j).testBit c = true → (pairOp d D i j).testBit c = true := by
  intro c hcj hbj
  unfold pairOp
  split_ifs with h1
  · obtain ⟨ci, hci, hbi⟩ := hD.2 i (by omega)
    obtain ⟨hci1, hci2⟩ := isReal_col d P i ci h1.1 hci
    obtain ⟨hc1, hc2⟩ := isReal_col d P j c h1.2.1 hcj
    rw [Nat.testBit_and, hbj, Bool.true_and]
    apply orBits_bit _ _ _ ci c hci1 hbi
    apply andL_bit _ _ _ hbj
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [colVal d P i ci k hci2]
    obtain ⟨rk, hrk, _⟩ := hD.2 (15 + k) (by omega)
    obtain ⟨hrk1, hrk2⟩ := isReal_row d P (15 + k) rk (by omega) hrk
    rw [show 15 + k - 15 = k by omega] at hrk1 hrk2
    have ei := rowVal d P hR k rk i hk h1.1 hrk2
    have ej := rowVal d P hR k rk j hk h1.2.1 hrk2
    unfold fwdM
    apply orFold_bit _ c _ 0 (tval (P (j+1)) (zOf d k))
    left
    refine ⟨List.mem_range.mpr (hR k hk j h1.2.1), ?_⟩
    have b1 := arcR_bit d hA k i rk hk h1.1 hrk1
    have b2 := arcR_bit d hA k j rk hk h1.2.1 hrk1
    rw [ei] at b1
    rw [ej] at b2
    have hne : (aR d k i).getD (tval (P (i+1)) (zOf d k)) 0 &&& (aR d k j).getD (tval (P (j+1)) (zOf d k)) 0 ≠ 0 :=
      ne_zero_of_testBit (c := rk) (by rw [Nat.testBit_and, b1, b2]; rfl)
    simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, if_true]
    have := arcC_bit d hA j k c h1.2.1 hk hc1 (by rw [colVal d P j c k hc2]; exact hR k hk j h1.2.1)
    rwa [colVal d P j c k hc2] at this
  · exact hbj

theorem rowPairOp_bit (d : CData) (P : Nat → Nat) (hA : ArcOK d) (hR : RealOK d P) (D : List Nat)
    (hD : Inv2 d P D) (i j : Nat) :
    ∀ c, IsReal d P j c → (gD D j).testBit c = true → (rowPairOp d D i j).testBit c = true := by
  intro c hcj hbj
  unfold rowPairOp
  split_ifs with h1
  · obtain ⟨ri, hri, hbi⟩ := hD.2 i (by omega)
    obtain ⟨hri1, hri2⟩ := isReal_row d P i ri h1.1 hri
    obtain ⟨hc1, hc2⟩ := isReal_row d P j c h1.2.2.1 hcj
    have hk1 : i - 15 < 14 := by omega
    have hk2 : j - 15 < 14 := by omega
    rw [Nat.testBit_and, hbj, Bool.true_and]
    rw [show i - 15 + 15 = i by omega]
    apply orBits_bit _ _ _ ri c hri1 hbi
    apply andL_bit _ _ _ hbj
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rw [rowVal d P hR (i - 15) ri l hk1 hl hri2]
    obtain ⟨cl, hcl, _⟩ := hD.2 l (by omega)
    obtain ⟨hcl1, hcl2⟩ := isReal_col d P l cl hl hcl
    unfold allowM
    rw [Nat.testBit_or]
    apply Bool.or_eq_true_iff.mpr
    right
    apply orFold_bit _ c _ 0 (tval (P (l+1)) (zOf d (j - 15)))
    left
    refine ⟨List.mem_range.mpr (hR _ hk2 l hl), ?_⟩
    have b1 := arcC_bit d hA l (i - 15) cl hl hk1 hcl1
      (by rw [colVal d P l cl _ hcl2]; exact hR _ hk1 l hl)
    have b2 := arcC_bit d hA l (j - 15) cl hl hk2 hcl1
      (by rw [colVal d P l cl _ hcl2]; exact hR _ hk2 l hl)
    rw [colVal d P l cl _ hcl2] at b1 b2
    have hne : (aC d l (i - 15)).getD (tval (P (l+1)) (zOf d (i - 15))) 0 &&&
        (aC d l (j - 15)).getD (tval (P (l+1)) (zOf d (j - 15))) 0 ≠ 0 :=
      ne_zero_of_testBit (c := cl) (by rw [Nat.testBit_and, b1, b2]; rfl)
    simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, if_true]
    have := arcR_bit d hA (j - 15) l c hk2 hl hc1
    rwa [rowVal d P hR (j - 15) c l hk2 hl hc2] at this
  · exact hbj

theorem step_inv (d : CData) (P : Nat → Nat) (hA : ArcOK d) (hR : RealOK d P) (D : List Nat)
    (hD : Inv2 d P D) (op : Nat × Nat × Nat) : Inv2 d P (stepOp d D op) := by
  obtain ⟨t, i, j⟩ := op
  match t with
  | 0 => exact inv_set d P D hD j _ (arcOp_bit d P hA hR D hD i j)
  | 1 => exact inv_set d P D hD j _ (pairOp_bit d P hA hR D hD i j)
  | 2 => exact inv_set d P D hD j _ (rowPairOp_bit d P hA hR D hD i j)
  | t+3 => exact hD

theorem ops_inv (d : CData) (P : Nat → Nat) (hA : ArcOK d) (hR : RealOK d P) :
    ∀ (ops : List (Nat × Nat × Nat)) (D : List Nat), Inv2 d P D → Inv2 d P (applyOps d D ops)
  | [], D, h => h
  | op :: ops, D, h => by
    unfold applyOps
    rw [List.foldl_cons]
    exact ops_inv d P hA hR ops _ (step_inv d P hA hR D h op)



theorem inv_set_w (d : CData) (P : Nat → Nat) (D : List Nat) (hD : Inv2 d P D) (j x c : Nat)
    (hc : IsReal d P j c) (hx : x.testBit c = true) : Inv2 d P (D.set j x) := by
  obtain ⟨hl, hw⟩ := hD
  refine ⟨by simp [hl], ?_⟩
  intro v hv
  by_cases hj : j < D.length
  · by_cases e : v = j
    · subst e; exact ⟨c, hc, by rw [gD_set D v x v hj]; simpa using hx⟩
    · obtain ⟨c', hc', hb'⟩ := hw v hv
      exact ⟨c', hc', by rw [gD_set D j x v hj]; simpa [e] using hb'⟩
  · rw [List.set_eq_of_length_le (by omega)]; exact hw v hv

theorem sub_inv (d : CData) (P : Nat → Nat) (D E : List Nat) (hD : Inv2 d P D) (hs : subD D E = true)
    (hE : E.length = 29) : Inv2 d P E := by
  refine ⟨hE, ?_⟩
  intro v hv
  obtain ⟨c, hc, hb⟩ := hD.2 v hv
  refine ⟨c, hc, ?_⟩
  unfold subD at hs
  rw [List.all_eq_true] at hs
  have := hs v (List.mem_range.mpr hv)
  simp only [beq_iff_eq] at this
  have h2 : (gD D v &&& gD E v).testBit c = true := by rw [this]; exact hb
  rw [Nat.testBit_and, hb] at h2
  simpa using h2

theorem run_sound (d : CData) (P : Nat → Nat) (hA : ArcOK d) (hR : RealOK d P)
    (ents : List (List Nat)) (cur : Nat)
    (hents : ∀ k, cur < k → k < ents.length → ∀ D', Inv2 d P D' → subD D' (ents.getD k []) = true →
      (ents.getD k []).length = 29 → False) :
    ∀ (pf : Pf) (D : List Nat), Inv2 d P D → run d ents cur D pf = true → False
  | .e ops i, D, hD, h => by
    simp only [run, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hi, h0⟩ := h
    have hD' := ops_inv d P hA hR ops D hD
    obtain ⟨c, _, hb⟩ := hD'.2 i hi
    rw [h0] at hb
    simp at hb
  | .s ops i sel l r, D, hD, h => by
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, hl⟩, hr⟩ := h
    have hD' := ops_inv d P hA hR ops D hD
    obtain ⟨c, hc, hb⟩ := hD'.2 i hi
    by_cases hs : sel.testBit c = true
    · exact run_sound d P hA hR ents cur hents l _ (inv_set_w d P _ hD' i sel c hc hs) hl
    · have hx : (gD (applyOps d D ops) i ^^^ sel).testBit c = true := by
        rw [Nat.testBit_xor, hb]; simpa using hs
      exact run_sound d P hA hR ents cur hents r _ (inv_set_w d P _ hD' i _ c hc hx) hr
  | .h ops k, D, hD, h => by
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hk, hkl⟩, hlen⟩, hsub⟩ := h
    exact hents k hk hkl _ (ops_inv d P hA hR ops D hD) hsub hlen


theorem chain (d : CData) (P : Nat → Nat) (hA : ArcOK d) (hR : RealOK d P)
    (ents : List (List Nat)) (pfs : List Pf)
    (hall : ∀ k < ents.length, run d ents k (ents.getD k []) (pfs.getD k (.e [] 0)) = true) :
    ∀ n k, ents.length - k = n → k < ents.length → ∀ D', Inv2 d P D' → subD D' (ents.getD k []) = true →
      (ents.getD k []).length = 29 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hn hk D' hD' hs hl
    have hE := sub_inv d P D' _ hD' hs hl
    apply run_sound d P hA hR ents k _ (pfs.getD k (.e [] 0)) _ hE (hall k hk)
    intro k' hk' hk'l D'' hD'' hs' hl'
    exact ih (ents.length - k') (by omega) k' rfl hk'l D'' hD'' hs' hl'

end Binary73.TypeBC.Replay
