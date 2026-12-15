import Binary73.TypeBC.Assemble













namespace Binary73.TypeBC.Sym
open Model Refine Vec VecProof Rows RowTab RowMem Replay Assemble

structure Tf where
  aT : List Nat
  gT : List Nat
  h : Nat

def trp (tab : List Nat) (x : Nat) : Nat :=
  dotp x (tab.getD 1 0) + 2 * dotp x (tab.getD 2 0) + 4 * dotp x (tab.getD 4 0) + 8 * dotp x (tab.getD 8 0)

def Lm (t : Tf) (l : Nat) : Nat := trp t.aT l
def Pm (t : Tf) (l p : Nat) : Nat := trp t.gT p ^^^ (if dotp l 2 = 1 then t.h else 0)
def Uw (t : Tf) (u z : Nat) : Nat := t.aT.getD u 0 ^^^ (2 * dotp t.h z)
def Zw (t : Tf) (z : Nat) : Nat := t.gT.getD z 0


def push (σ : Nat → Nat) (Q : Nat) : Nat :=
  ((List.range 16).map (fun p => if Q.testBit p then 2 ^ σ p else 0)).foldl (· ||| ·) 0


def act (t : Tf) (P : Nat → Nat) (l' : Nat) : Nat :=
  ((List.range 16).map (fun l => if Lm t l == l' then push (Pm t l) (P l) else 0)).foldl (· ||| ·) 0


def TfOK (K : Case) (t : Tf) : Prop :=

  (∀ l < 16, ∀ p < 16, ∀ u < 16, ∀ z < 16,
    (dotp (Lm t l) u + dotp (Pm t l p) z) % 2 = (dotp l (Uw t u z) + dotp p (Zw t z)) % 2) ∧

  (∀ l < 16, Lm t l < 16) ∧ (∀ l < 16, ∀ l2 < 16, Lm t l = Lm t l2 → l = l2) ∧ Lm t 0 = 0 ∧
  (∀ l' < 16, ∃ l < 16, Lm t l = l') ∧
  (∀ l < 16, ∀ p < 16, Pm t l p < 16) ∧ (∀ l < 16, ∀ p < 16, ∀ p2 < 16, Pm t l p = Pm t l p2 → p = p2) ∧
  (∀ u < 16, ∀ z < 16, Uw t u z < 16 ∧ Zw t z < 16) ∧
  True ∧                             
  (∀ u < 16, ∀ z < 16, (Uw t u z = 0 ∧ Zw t z = 0) → (u = 0 ∧ z = 0)) ∧

  (∀ l < 16, 1 ≤ l → K.m (Lm t l) = K.m l) ∧
  (∀ z < 16, outer K.e z = outer K.e (Zw t z)) ∧
  (∀ u < 16, ∀ z < 16, K.q u z = K.q (Uw t u z) (Zw t z))



theorem foldl_or_bit (y : Nat) : ∀ (L : List Nat) (acc : Nat),
    (L.foldl (· ||| ·) acc).testBit y = (acc.testBit y || L.any (fun x => x.testBit y))
  | [], acc => by simp
  | x :: L, acc => by
    simp only [List.foldl_cons, List.any_cons]
    rw [foldl_or_bit y L (acc ||| x), Nat.testBit_or]
    cases acc.testBit y <;> cases x.testBit y <;> simp

theorem perm_of_inj (σ : Nat → Nat) (hr : ∀ p < 16, σ p < 16) (hi : ∀ p < 16, ∀ q < 16, σ p = σ q → p = q) :
    ((List.range 16).map σ).Perm (List.range 16) := by
  have hnd : ((List.range 16).map σ).Nodup := by
    apply List.Nodup.map_on _ (List.nodup_range)
    intro x hx y hy e
    exact hi x (List.mem_range.mp hx) y (List.mem_range.mp hy) e
  have hsub : (List.range 16).map σ ⊆ List.range 16 := by
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact List.mem_range.mpr (hr x hx)
  exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)

theorem count_reindex (σ : Nat → Nat) (hr : ∀ p < 16, σ p < 16) (hi : ∀ p < 16, ∀ q < 16, σ p = σ q → p = q)
    (f : Nat → Bool) : count16 f = count16 (fun p => f (σ p)) := by
  unfold count16
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  rw [← (perm_of_inj σ hr hi).countP_eq f, List.countP_map]
  rfl

theorem push_bit (σ : Nat → Nat) (hr : ∀ p < 16, σ p < 16) (hi : ∀ p < 16, ∀ q < 16, σ p = σ q → p = q)
    (Q p : Nat) (hp : p < 16) : (push σ Q).testBit (σ p) = Q.testBit p := by
  unfold push
  rw [foldl_or_bit, Nat.zero_testBit, Bool.false_or]
  cases hq : Q.testBit p
  · rw [List.any_eq_false]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨q, hq', rfl⟩ := hx
    by_cases hb : Q.testBit q = true
    · have hne : σ q ≠ σ p := fun e => by
        have := hi p hp q hq' e.symm
        subst this; rw [hq] at hb; simp at hb
      simp [hb, Nat.testBit_two_pow, hne]
    · simp [hb]
  · rw [List.any_eq_true]
    exact ⟨2 ^ σ p, List.mem_map.mpr ⟨p, List.mem_range.mpr hp, by simp [hq]⟩, by simp⟩


theorem count_push (σ : Nat → Nat) (hr : ∀ p < 16, σ p < 16) (hi : ∀ p < 16, ∀ q < 16, σ p = σ q → p = q)
    (Q : Nat) (c : Nat → Bool) :
    count16 (fun p' => (push σ Q).testBit p' && c p') = count16 (fun p => Q.testBit p && c (σ p)) := by
  rw [count_reindex σ hr hi]
  unfold count16
  congr 1
  apply List.filter_congr
  intro p hp
  rw [push_bit σ hr hi Q p (List.mem_range.mp hp)]



theorem act_eq (K : Case) (t : Tf) (ht : TfOK K t) (P : Nat → Nat) (l : Nat) (hl : l < 16) :
    act t P (Lm t l) = push (Pm t l) (P l) := by
  obtain ⟨_, _, hinj, _⟩ := ht
  unfold act
  apply Nat.eq_of_testBit_eq
  intro y
  rw [foldl_or_bit, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [List.any_eq_true] at h
    obtain ⟨x, hx, hb⟩ := h
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨l2, hl2, rfl⟩ := hx
    by_cases e : Lm t l2 == Lm t l
    · have := hinj l2 hl2 l hl (by simpa using e)
      subst this; simpa using hb
    · simp [e] at hb
  · intro h
    rw [List.any_eq_true]
    exact ⟨_, List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩, by simpa using h⟩

theorem card_act (K : Case) (t : Tf) (ht : TfOK K t) (P : Nat → Nat) (l : Nat) (hl : l < 16) :
    card (act t P (Lm t l)) = card (P l) := by
  have hpr : ∀ l < 16, ∀ p < 16, Pm t l p < 16 := ht.2.2.2.2.2.1
  have hpi : ∀ l < 16, ∀ p < 16, ∀ p2 < 16, Pm t l p = Pm t l p2 → p = p2 := ht.2.2.2.2.2.2.1
  rw [act_eq K t ht P l hl]
  unfold card
  have := count_push (Pm t l) (fun p hp => hpr l hl p hp) (fun p hp q hq e => hpi l hl p hp q hq e) (P l) (fun _ => true)
  simpa using this

theorem cnt_act (K : Case) (t : Tf) (ht : TfOK K t) (P : Nat → Nat) (l u z : Nat) (hl : l < 16)
    (hu : u < 16) (hz : z < 16) :
    cnt (act t P (Lm t l)) (Lm t l) u z = cnt (P l) l (Uw t u z) (Zw t z) := by
  have heq := ht.1
  have hpr : ∀ l < 16, ∀ p < 16, Pm t l p < 16 := ht.2.2.2.2.2.1
  have hpi : ∀ l < 16, ∀ p < 16, ∀ p2 < 16, Pm t l p = Pm t l p2 → p = p2 := ht.2.2.2.2.2.2.1
  rw [act_eq K t ht P l hl]
  unfold cnt
  rw [count_push (Pm t l) (fun p hp => hpr l hl p hp) (fun p hp q hq e => hpi l hl p hp q hq e)]
  unfold count16
  congr 1
  apply List.filter_congr
  intro p hp
  rw [heq l hl p (List.mem_range.mp hp) u hu z hz]


theorem sum_lm (K : Case) (t : Tf) (ht : TfOK K t) (f : Nat → Nat) :
    ((List.range 15).map (fun i => f (i+1))).sum = ((List.range 15).map (fun i => f (Lm t (i+1)))).sum := by
  obtain ⟨_, hr, hinj, h0, _⟩ := ht
  have hperm : ((List.range 15).map (fun i => Lm t (i+1) - 1)).Perm (List.range 15) := by
    have hnd : ((List.range 15).map (fun i => Lm t (i+1) - 1)).Nodup := by
      apply List.Nodup.map_on _ (List.nodup_range)
      intro x hx y hy e
      have hx' := List.mem_range.mp hx
      have hy' := List.mem_range.mp hy
      have a1 : Lm t (x+1) ≠ 0 := fun h => by have := hinj (x+1) (by omega) 0 (by omega) (by rw [h, h0]); omega
      have a2 : Lm t (y+1) ≠ 0 := fun h => by have := hinj (y+1) (by omega) 0 (by omega) (by rw [h, h0]); omega
      have := hinj (x+1) (by omega) (y+1) (by omega) (by omega)
      omega
    have hsub : (List.range 15).map (fun i => Lm t (i+1) - 1) ⊆ List.range 15 := by
      intro y hy
      simp only [List.mem_map, List.mem_range] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := hr (x+1) (by omega)
      exact List.mem_range.mpr (by omega)
    exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)
  have := (hperm.map (fun j => f (j+1))).sum_eq
  rw [List.map_map] at this
  rw [← this]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have a1 : Lm t (i+1) ≠ 0 := fun h => by have := hinj (i+1) (by omega) 0 (by omega) (by rw [h, h0]); omega
  simp only [Function.comp]
  congr 1
  omega

theorem weight_act (K : Case) (t : Tf) (ht : TfOK K t) (P : Nat → Nat) (u z : Nat) (hu : u < 16) (hz : z < 16) :
    weight K (act t P) u z = weight K P (Uw t u z) (Zw t z) := by
  have hout : ∀ z < 16, outer K.e z = outer K.e (Zw t z) := ht.2.2.2.2.2.2.2.2.2.2.2.1
  have e1 : ((List.range 15).map (fun i => cnt (act t P (i+1)) (i+1) u z)).sum =
      ((List.range 15).map (fun i => cnt (act t P (Lm t (i+1))) (Lm t (i+1)) u z)).sum :=
    sum_lm K t ht (fun l => cnt (act t P l) l u z)
  have e2 : (List.range 15).map (fun i => cnt (act t P (Lm t (i+1))) (Lm t (i+1)) u z) =
      (List.range 15).map (fun i => cnt (P (i+1)) (i+1) (Uw t u z) (Zw t z)) :=
    List.map_congr_left (fun i hi => cnt_act K t ht P (i+1) u z (by have := List.mem_range.mp hi; omega) hu hz)
  show outer K.e z + ((List.range 15).map (fun i => cnt (act t P (i+1)) (i+1) u z)).sum =
    outer K.e (Zw t z) + ((List.range 15).map (fun i => cnt (P (i+1)) (i+1) (Uw t u z) (Zw t z))).sum
  rw [e1, e2, hout z hz]

theorem valid_act (K : Case) (t : Tf) (ht : TfOK K t) (P : Nat → Nat) (hv : Valid K P) : Valid K (act t P) := by
  have h0 : Lm t 0 = 0 := ht.2.2.2.1
  have hsurj : ∀ l' < 16, ∃ l < 16, Lm t l = l' := ht.2.2.2.2.1
  have hw : ∀ u < 16, ∀ z < 16, Uw t u z < 16 ∧ Zw t z < 16 := ht.2.2.2.2.2.2.2.1
  have hw0 : ∀ u < 16, ∀ z < 16, (Uw t u z = 0 ∧ Zw t z = 0) → (u = 0 ∧ z = 0) := ht.2.2.2.2.2.2.2.2.2.1
  have hm : ∀ l < 16, 1 ≤ l → K.m (Lm t l) = K.m l := ht.2.2.2.2.2.2.2.2.2.2.1
  have hq : ∀ u < 16, ∀ z < 16, K.q u z = K.q (Uw t u z) (Zw t z) := ht.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun i hi => ?_, fun u hu z hz hne => ?_⟩
  · obtain ⟨l, hl, e⟩ := hsurj (i+1) (by omega)
    have hl1 : 1 ≤ l := by
      rcases Nat.eq_zero_or_pos l with h | h
      · subst h; rw [h0] at e; omega
      · exact h
    rw [← e, card_act K t ht P l hl]
    have := hv.1 (l - 1) (by omega)
    rw [show l - 1 + 1 = l by omega] at this
    rw [this, hm l hl hl1]
  · rw [weight_act K t ht P u z hu hz]
    obtain ⟨hu', hz'⟩ := hw u hu z hz
    have hne' : ¬(Uw t u z = 0 ∧ Zw t z = 0) := fun h => hne (hw0 u hu z hz h)
    obtain ⟨a, b, c⟩ := hv.2 _ hu' _ hz' hne'
    exact ⟨a, b, by rw [c, ← hq u hu z hz]⟩



theorem tval_act (K : Case) (t : Tf) (ht : TfOK K t) (P : Nat → Nat) (l z0 c : Nat) (hl : l < 16)
    (hc : ∀ p < 16, dotp (Pm t l p) z0 = (dotp p z0 + c) % 2) (hc1 : c ≤ 1) :
    tval (act t P (Lm t l)) z0 = if c = 1 then card (P l) - tval (P l) z0 else tval (P l) z0 := by
  have hpr : ∀ l < 16, ∀ p < 16, Pm t l p < 16 := ht.2.2.2.2.2.1
  have hpi : ∀ l < 16, ∀ p < 16, ∀ p2 < 16, Pm t l p = Pm t l p2 → p = p2 := ht.2.2.2.2.2.2.1
  rw [act_eq K t ht P l hl]
  unfold tval
  rw [count_push (Pm t l) (fun p hp => hpr l hl p hp) (fun p hp q hq e => hpi l hl p hp q hq e)]
  have hcong : count16 (fun p => (P l).testBit p && (dotp (Pm t l p) z0 == 1)) =
      count16 (fun p => (P l).testBit p && ((dotp p z0 + c) % 2 == 1)) := by
    unfold count16; congr 1; apply List.filter_congr; intro p hp; rw [hc p (List.mem_range.mp hp)]
  rw [hcong]
  have hsplit := count16_split (fun p => (P l).testBit p) (fun p => dotp p z0 == 1)
  unfold card
  rcases Nat.lt_or_ge c 1 with h | h
  · have : c = 0 := by omega
    subst this
    simp only [Nat.add_zero, if_neg (show ¬ (0 = 1) by omega)]
    unfold count16; congr 1; apply List.filter_congr; intro p hp
    have := dotp_lt p z0
    rw [Nat.mod_eq_of_lt this]
  · have : c = 1 := by omega
    subst this
    rw [if_pos rfl]
    have e : count16 (fun p => (P l).testBit p && ((dotp p z0 + 1) % 2 == 1)) =
        count16 (fun p => (P l).testBit p && !(dotp p z0 == 1)) := by
      unfold count16; congr 1; apply List.filter_congr; intro p hp
      have := dotp_lt p z0
      rcases Nat.lt_or_ge (dotp p z0) 1 with h2 | h2
      · rw [show dotp p z0 = 0 by omega]; rfl
      · rw [show dotp p z0 = 1 by omega]; rfl
    rw [e]
    omega


def rowImg (K : Case) (li cs : List Nat) (key : Nat) : Nat :=
  keyL ((List.range 15).map (fun i =>
    let l := li.getD (i+1) 0
    if cs.getD l 0 = 1 then K.m l - dig key (l - 1) else dig key (l - 1)))

theorem rowKey_act (K : Case) (t : Tf) (ht : TfOK K t) (P : Nat → Nat) (hv : Valid K P) (z0 : Nat)
    (hz : z0 < 16) (li cs : List Nat)
    (hli : ∀ l' < 16, li.getD l' 0 < 16 ∧ Lm t (li.getD l' 0) = l')
    (hcs : ∀ l < 16, cs.getD l 0 ≤ 1 ∧ ∀ p < 16, dotp (Pm t l p) z0 = (dotp p z0 + cs.getD l 0) % 2)
    (hm8 : ∀ j < 15, K.m (j+1) < 8) :
    rowKey (act t P) z0 = rowImg K li cs (rowKey P z0) := by
  have h0 : Lm t 0 = 0 := ht.2.2.2.1
  have h8 : ∀ j < 15, tval (P (j+1)) z0 < 8 := fun j hj => by
    have := tval_le_card (P (j+1)) z0; rw [hv.1 j hj] at this; have := hm8 j hj; omega
  have hd : ∀ l, 1 ≤ l → l < 16 → dig (rowKey P z0) (l - 1) = tval (P l) z0 := by
    intro l h1 h2
    rw [dig_rowKey P z0 h8 (l - 1) (by omega), show l - 1 + 1 = l by omega]
  unfold rowImg
  generalize rowKey P z0 = key at hd
  show keyL ((List.range 15).map (fun i => tval (act t P (i+1)) z0)) = _
  congr 1
  apply List.map_congr_left
  intro i hi
  dsimp only
  have hi' := List.mem_range.mp hi
  obtain ⟨hl16, hlm⟩ := hli (i+1) (by omega)
  generalize hl : li.getD (i+1) 0 = l at hl16 hlm
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h, h0] at hlm; omega
    · exact h
  obtain ⟨hc1, hc⟩ := hcs l hl16
  have e := tval_act K t ht P l z0 (cs.getD l 0) hl16 hc hc1
  rw [hlm] at e
  rw [e, hd l hl1 hl16]
  have hcard := hv.1 (l - 1) (by omega)
  rw [show l - 1 + 1 = l by omega] at hcard
  rw [hcard]

theorem push_lt (σ : Nat → Nat) (hr : ∀ p < 16, σ p < 16) (Q : Nat) : push σ Q < 65536 := by
  have hb : ∀ y, 16 ≤ y → (push σ Q).testBit y = false := by
    intro y hy
    unfold push
    rw [foldl_or_bit, Nat.zero_testBit, Bool.false_or, List.any_eq_false]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    split
    · rw [Nat.testBit_two_pow]; have := hr p hp; simp; omega
    · simp
  have : push σ Q % 2 ^ 16 = push σ Q := by
    apply Nat.eq_of_testBit_eq
    intro y
    rw [Nat.testBit_mod_two_pow]
    by_cases h : y < 16
    · simp [h]
    · simp [h, hb y (by omega)]
  have := Nat.mod_lt (push σ Q) (show 0 < 2 ^ 16 by norm_num)
  omega

theorem push_mod (σ : Nat → Nat) (Q : Nat) : push σ (Q % 65536) = push σ Q := by
  unfold push
  congr 1
  apply List.map_congr_left
  intro p hp
  have hp' := List.mem_range.mp hp
  rw [show (65536 : Nat) = 2 ^ 16 by norm_num, Nat.testBit_mod_two_pow]
  simp [hp']

end Binary73.TypeBC.Sym
