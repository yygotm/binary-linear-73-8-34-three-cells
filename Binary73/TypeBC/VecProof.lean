import Binary73.TypeBC.VecW












namespace Binary73.TypeBC.VecProof
open Model Refine Vec VecW



theorem pk_congr : ∀ (n : Nat) (h g : Nat → Nat), (∀ i < n, h i = g i) → pk n h = pk n g
  | 0, _, _, _ => rfl
  | n+1, h, g, e => by
    simp only [pk]
    rw [e 0 (by omega), pk_congr n (fun i => h (i+1)) (fun i => g (i+1)) (fun i hi => e (i+1) (by omega))]

theorem pk_add : ∀ (n : Nat) (f g : Nat → Nat), pk n f + pk n g = pk n (fun i => f i + g i)
  | 0, _, _ => rfl
  | n+1, f, g => by
    simp only [pk]
    rw [← pk_add n (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem pk_mul : ∀ (n c : Nat) (f : Nat → Nat), c * pk n f = pk n (fun i => c * f i)
  | 0, _, _ => by simp [pk]
  | n+1, c, f => by
    simp only [pk]
    rw [← pk_mul n c (fun i => f (i+1))]
    ring

theorem pk_zero : ∀ n : Nat, pk n (fun _ => 0) = 0
  | 0 => rfl
  | n+1 => by simp only [pk]; rw [pk_zero n]

theorem pk_mod (n : Nat) (h : Nat → Nat) (h0 : h 0 < 4096) : pk (n+1) h % 4096 = h 0 := by
  simp only [pk]; omega

theorem pk_div (n : Nat) (h : Nat → Nat) (h0 : h 0 < 4096) :
    pk (n+1) h / 4096 = pk n (fun i => h (i+1)) := by
  simp only [pk]; omega

theorem pk_lt : ∀ (n : Nat) (h : Nat → Nat), (∀ i < n, h i < 4096) → pk n h < 4096 ^ n
  | 0, _, _ => by simp [pk]
  | n+1, h, hb => by
    simp only [pk]
    have h1 := pk_lt n (fun i => h (i+1)) (fun i hi => hb (i+1) (by omega))
    have h2 := hb 0 (by omega)
    rw [pow_succ]
    omega

theorem pk_eq_iff : ∀ (n : Nat) (h g : Nat → Nat), (∀ i < n, h i < 4096) → (∀ i < n, g i < 4096) →
    (pk n h = pk n g ↔ ∀ i < n, h i = g i)
  | 0, _, _, _, _ => by simp [pk]
  | n+1, h, g, hb, gb => by
    constructor
    · intro e i hi
      have e0 : h 0 = g 0 := by
        rw [← pk_mod n h (hb 0 (by omega)), ← pk_mod n g (gb 0 (by omega)), e]
      have e1 := (pk_eq_iff n (fun i => h (i+1)) (fun i => g (i+1)) (fun i hi => hb (i+1) (by omega))
        (fun i hi => gb (i+1) (by omega))).mp
        (by rw [← pk_div n h (hb 0 (by omega)), ← pk_div n g (gb 0 (by omega)), e])
      cases i with
      | zero => exact e0
      | succ i => exact e1 i (by omega)
    · intro e
      exact pk_congr (n+1) h g e

theorem land_split (X Y : Nat) :
    X &&& Y = ((X % 4096) &&& (Y % 4096)) + 4096 * ((X / 4096) &&& (Y / 4096)) := by
  have e1 : (X &&& Y) % 4096 = (X % 4096) &&& (Y % 4096) := Nat.and_mod_two_pow (n := 12)
  have e2 : (X &&& Y) / 4096 = (X / 4096) &&& (Y / 4096) := Nat.and_div_two_pow (n := 12)
  rw [← e1, ← e2]
  omega

theorem pk_land : ∀ (n : Nat) (h g : Nat → Nat), (∀ i < n, h i < 4096) → (∀ i < n, g i < 4096) →
    pk n h &&& pk n g = pk n (fun i => h i &&& g i)
  | 0, _, _, _, _ => by simp [pk]
  | n+1, h, g, hb, gb => by
    rw [land_split, pk_mod n h (hb 0 (by omega)), pk_mod n g (gb 0 (by omega)),
      pk_div n h (hb 0 (by omega)), pk_div n g (gb 0 (by omega)),
      pk_land n (fun i => h (i+1)) (fun i => g (i+1)) (fun i hi => hb (i+1) (by omega))
        (fun i hi => gb (i+1) (by omega))]
    rfl

theorem pk_split : ∀ (a b : Nat) (h : Nat → Nat),
    pk (a + b) h = pk a h + 4096 ^ a * pk b (fun i => h (a + i))
  | 0, b, h => by simp [pk]
  | a+1, b, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [pk]
    rw [pk_split a b (fun i => h (i+1)), pow_succ]
    have e : (fun i => h (a + 1 + i)) = (fun i => h (a + i + 1)) := by
      funext i; congr 1; omega
    rw [e]
    ring

theorem blk_pk (a b n : Nat) (h : Nat → Nat) (hab : a + b ≤ n) (hb : ∀ i < n, h i < 4096) :
    pk n h / 4096 ^ a % 4096 ^ b = pk b (fun i => h (a + i)) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = a + b + c := ⟨n - (a + b), by omega⟩
  rw [Nat.add_assoc, pk_split a (b + c), pk_split b c]
  have h1 := pk_lt a h (fun i hi => hb i (by omega))
  have h2 := pk_lt b (fun i => h (a + i)) (fun i hi => hb (a + i) (by omega))
  have hp : 0 < 4096 ^ a := by positivity
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h1, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h2]

theorem pkL_map {α : Type} (g : α → Nat) (d : α) :
    ∀ l : List α, pkL (l.map g) = pk l.length (fun k => g (l.getD k d))
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, pkL, List.length_cons, pk, List.getD_cons_zero, List.getD_cons_succ]
    rw [pkL_map g d l]

theorem pkL_replicate : ∀ (n c : Nat), pkL (List.replicate n c) = pk n (fun _ => c)
  | 0, _ => rfl
  | n+1, c => by
    rw [List.replicate_succ]
    simp only [pkL, pk]
    rw [pkL_replicate n c]

theorem rep_eq (n c : Nat) : rep n c = pk n (fun _ => c) := pkL_replicate n c



theorem land2048 (y : Nat) (hy : y < 4096) : y &&& 2048 = 2048 * (y / 2048) := by
  have e1 : (y &&& 2048) % 2048 = (y % 2048) &&& (2048 % 2048) := Nat.and_mod_two_pow (n := 11)
  have e2 : (y &&& 2048) / 2048 = (y / 2048) &&& (2048 / 2048) := Nat.and_div_two_pow (n := 11)
  have e3 : (y / 2048) &&& 1 = y / 2048 % 2 := Nat.and_one_is_mod _
  simp only [Nat.mod_self, Nat.and_zero, Nat.div_self (show 0 < 2048 by omega)] at e1 e2
  rw [e3] at e2
  omega

theorem fU : ∀ y < 4096, (y &&& 2048 = 0 ↔ y < 2048) := by
  intro y hy; rw [land2048 y hy]; omega
theorem fL : ∀ y < 4096, (y &&& 2048 = 2048 ↔ 2048 ≤ y) := by
  intro y hy; rw [land2048 y hy]; omega

theorem chkU_pk (n : Nat) (s a : Nat → Nat) (hs : ∀ i < n, s i < 2048) (ha : ∀ i < n, a i < 2048) :
    chkU (pk n s) (pk n a) (M n) = true ↔ ∀ i < n, s i + a i < 2048 := by
  unfold chkU M
  rw [rep_eq]
  simp only [Nat.add_eq, Nat.land_eq, Nat.beq_eq]
  rw [pk_add, pk_land n _ _ (fun i hi => by have := hs i hi; have := ha i hi; omega) (fun _ _ => by omega)]
  have := pk_eq_iff n (fun i => (s i + a i) &&& 2048) (fun _ => 0)
    (fun i _ => lt_of_le_of_lt Nat.and_le_right (by omega)) (fun _ _ => by omega)
  rw [pk_zero] at this
  rw [this]
  constructor
  · intro h i hi
    exact (fU _ (by have := hs i hi; have := ha i hi; omega)).mp (h i hi)
  · intro h i hi
    exact (fU _ (by have := hs i hi; have := ha i hi; omega)).mpr (h i hi)

theorem chkL_pk (n : Nat) (s a : Nat → Nat) (hs : ∀ i < n, s i < 2048) (ha : ∀ i < n, a i ≤ 2048) :
    chkL (pk n s) (pk n a) (M n) = true ↔ ∀ i < n, 2048 ≤ s i + a i := by
  unfold chkL M
  rw [rep_eq]
  simp only [Nat.add_eq, Nat.land_eq, Nat.beq_eq]
  rw [pk_add, pk_land n _ _ (fun i hi => by have := hs i hi; have := ha i hi; omega) (fun _ _ => by omega),
    pk_eq_iff n _ _ (fun i _ => lt_of_le_of_lt Nat.and_le_right (by omega)) (fun _ _ => by omega)]
  constructor
  · intro h i hi
    exact (fL _ (by have := hs i hi; have := ha i hi; omega)).mp (h i hi)
  · intro h i hi
    exact (fL _ (by have := hs i hi; have := ha i hi; omega)).mpr (h i hi)

theorem chkM_pk (n : Nat) (s t : Nat → Nat) (hs : ∀ i < n, s i < 4096) (ht : ∀ i < n, t i < 4) :
    Nat.beq (Nat.land (pk n s) (rep n 3)) (pk n t) = true ↔ ∀ i < n, s i % 4 = t i := by
  rw [rep_eq]
  simp only [Nat.land_eq, Nat.beq_eq]
  rw [pk_land n _ _ hs (fun _ _ => by omega)]
  have e : (fun i => s i &&& 3) = (fun i => s i % 4) := by
    funext i
    have := Nat.and_two_pow_sub_one_eq_mod (s i) 2
    simpa using this
  rw [e, pk_eq_iff n _ _ (fun i _ => by omega) (fun i hi => by have := ht i hi; omega)]



theorem flds_len : flds.length = NF := by decide +kernel
theorem flds_single : ∀ u < 16, flds.getD u [] = [u] := by decide +kernel
theorem flds_coset : ∀ i < 15, ∀ k < len i, flds.getD (off i + k) [] = (cons.getD i []).getD k [] := by
  decide +kernel
theorem flds_shape : ∀ f < NF, (flds.getD f []).length ≤ 4 ∧ ∀ u ∈ flds.getD f [], u < 16 := by
  decide +kernel
theorem off_len : ∀ i < 15, off i + len i ≤ NF := by decide +kernel
theorem cons_len4 : ∀ i < 15, ∀ k < len i, ((cons.getD i []).getD k []).length ≤ 4 := by decide +kernel
theorem cons_mem : ∀ i < 15, ∀ k < len i, (cons.getD i []).getD k [] ∈ cons.getD i [] := by decide +kernel

theorem lift_single (h : Nat → Nat) (u : Nat) (hu : u < 16) : lift h u = h u := by
  unfold lift; rw [flds_single u hu]; simp

theorem lift_coset (h : Nat → Nat) (i k : Nat) (hi : i < 15) (hk : k < len i) :
    lift h (off i + k) = (((cons.getD i []).getD k []).map h).sum := by
  unfold lift; rw [flds_coset i hi k hk]

theorem lift_lt (h : Nat → Nat) (hb : ∀ u < 16, h u < 256) (f : Nat) (hf : f < NF) : lift h f < 2048 := by
  unfold lift
  obtain ⟨hl, hu⟩ := flds_shape f hf
  have := sum_upper h 255 (flds.getD f []) (fun u hm => by have := hb u (hu u hm); omega)
  omega

theorem pkL_vecOf (h : Nat → Nat) : pkL (vecOf h) = pk NF (lift h) := by
  unfold vecOf
  rw [pkL_map _ [] flds, flds_len]
  rfl

theorem low16 (h : Nat → Nat) (hb : ∀ u < 16, h u < 256) :
    pk NF (lift h) % P16 = pk 16 h := by
  unfold P16
  have := blk_pk 0 16 NF (lift h) (by simp [NF]) (fun f hf => by have := lift_lt h hb f hf; omega)
  rw [pow_zero, Nat.div_one] at this
  rw [this]
  exact pk_congr 16 _ _ (fun u hu => by rw [Nat.zero_add]; exact lift_single h u hu)

theorem blk_eq (h : Nat → Nat) (hb : ∀ u < 16, h u < 256) (i : Nat) (hi : i < 15) :
    blk (pk NF (lift h)) (off i) (len i) = pk (len i) (fun k => (((cons.getD i []).getD k []).map h).sum) := by
  unfold blk
  rw [blk_pk (off i) (len i) NF _ (off_len i hi) (fun f hf => by have := lift_lt h hb f hf; omega)]
  exact pk_congr _ _ _ (fun k hk => lift_coset h i k hi hk)



theorem sum_lin (a b e : Nat → Nat) (c d : Nat) : ∀ U : List Nat,
    (U.map (fun u => a u + (c * b u + d * e u))).sum = (U.map a).sum + c * (U.map b).sum + d * (U.map e).sum
  | [] => by simp
  | u :: U => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_lin a b e c d U]
    ring

theorem contrib_lin (K : Case) (i u v : Nat) :
    contrib K i u v = v * (if dotp (i+1) u = 0 then 1 else 0) + (K.m (i+1) - v) * (if dotp (i+1) u = 0 then 0 else 1) := by
  unfold contrib; split <;> simp

theorem upd_eq (K : Case) (i v : Nat) (h : Nat → Nat) :
    upd K i (pk NF (lift h)) v = pk NF (lift (fun u => h u + contrib K i u v)) := by
  unfold upd D0 D1
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rw [pkL_vecOf, pkL_vecOf, pk_mul, pk_mul, pk_add, pk_add]
  apply pk_congr
  intro f _
  unfold lift
  have e : (fun u => h u + contrib K i u v) = (fun u => h u + (v * (if dotp (i+1) u = 0 then 1 else 0) +
      (K.m (i+1) - v) * (if dotp (i+1) u = 0 then 0 else 1))) := by
    funext u; rw [contrib_lin]
  rw [e, sum_lin]



theorem all_getD {α : Type} (d : α) (p : α → Bool) :
    ∀ l : List α, l.all p = true ↔ ∀ k < l.length, p (l.getD k d) = true
  | [] => by simp
  | a :: l => by
    simp only [List.all_cons, Bool.and_eq_true, List.length_cons]
    rw [all_getD d p l]
    constructor
    · rintro ⟨h0, h1⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k => simpa using h1 k (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun k hk => by simpa using h (k+1) (by omega)⟩

theorem prune_iff (K : Case) (h : Nat → Nat) (r : Nat) :
    prune K h r = true ↔ ∀ u < 16, h u ≤ K.ub ∧ 34 ≤ h u + r := by
  simp [prune, List.all_eq_true, List.mem_range]

theorem pruneW_eq (K : Case) (z i : Nat) (h : Nat → Nat) (r : Nat) (hi : i < 15)
    (hb : ∀ u < 16, h u < 256) (hub : K.ub ≤ 400) :
    pruneW K z i (pk NF (lift h)) r = prune2 K z i h r := by
  apply Bool.eq_iff_iff.mpr
  unfold pruneW prune2
  rw [low16 h hb, blk_eq h hb i hi]
  unfold len
  simp only [Bool.and_eq_true]
  rw [prune_iff, all_getD [] _ (cons.getD i []), rep_eq, rep_eq,
    chkU_pk 16 h _ (fun u hu => by have := hb u hu; omega) (fun _ _ => by omega),
    chkL_pk 16 h _ (fun u hu => by have := hb u hu; omega) (fun _ _ => by omega)]
  have hX : ∀ k < (cons.getD i []).length, (((cons.getD i []).getD k []).map h).sum < 2048 := by
    intro k hk
    have := sum_upper h 255 ((cons.getD i []).getD k []) (fun u hm => by
      have := hb u ((cons_ok i hi _ (cons_mem i hi k hk)).1 u hm); omega)
    have := cons_len4 i hi k hk
    omega
  unfold feas CU CL CT
  rw [all_getD [] _ (cons.getD i []), pkL_map _ [] (cons.getD i []), pkL_map _ [] (cons.getD i []),
    pkL_map _ [] (cons.getD i [])]
  rw [chkU_pk _ _ _ hX (fun _ _ => by omega), chkL_pk _ _ _ hX (fun _ _ => by omega),
    chkM_pk _ (fun k => (((cons.getD i []).getD k []).map h).sum) (fun k => tgU K z r ((cons.getD i []).getD k []))
      (fun k hk => by have := hX k hk; omega) (fun _ _ => Nat.mod_lt _ (by omega))]
  unfold cosetOK hiU loU tgU
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun u hu => ⟨by have := h1 u hu; omega, by have := h2 u hu; omega⟩, fun k hk => ?_⟩
    have a3 := h3 k hk; have a4 := h4 k hk; have a5 := h5 k hk; have a6 := h6 k hk
    have := cons_len4 i hi k hk
    have hU := Nat.mul_le_mul hub (cons_len4 i hi k hk)
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun u hu => by have := (h1 u hu).1; omega, fun u hu => by have := (h1 u hu).2; omega,
      fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    all_goals
      obtain ⟨⟨a1, a2⟩, a3⟩ := h2 k hk
      have := cons_len4 i hi k hk
      have hU := Nat.mul_le_mul hub (cons_len4 i hi k hk)
      omega

theorem finW_eq (K : Case) (z : Nat) (h : Nat → Nat) (hb : ∀ u < 16, h u < 256) (hub : K.ub ≤ 400)
    (hq : ∀ u, K.q u z < 2) : finW K z (pk NF (lift h)) = final K z h := by
  apply Bool.eq_iff_iff.mpr
  unfold finW final
  rw [low16 h hb]
  simp only [Bool.and_eq_true]
  rw [rep_eq, rep_eq, pkL_map _ 0 (List.range 16), List.length_range,
    chkU_pk 16 h _ (fun u hu => by have := hb u hu; omega) (fun _ _ => by omega),
    chkL_pk 16 h _ (fun u hu => by have := hb u hu; omega) (fun _ _ => by omega),
    chkM_pk 16 h _ (fun u hu => by have := hb u hu; omega) (fun u hu => by
      have := hq ((List.range 16).getD u 0); omega)]
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  have e : ∀ u < 16, (List.range 16).getD u 0 = u := by decide +kernel
  constructor
  · rintro ⟨h1, h2, h3⟩ u hu
    have := h3 u hu; rw [e u hu] at this
    exact ⟨⟨by have := h2 u hu; omega, by have := h1 u hu; omega⟩, this⟩
  · intro h
    refine ⟨fun u hu => by have := (h u hu).1.2; omega, fun u hu => by have := (h u hu).1.1; omega,
      fun u hu => by rw [e u hu]; exact (h u hu).2⟩




def DomOK (K : Case) : Nat → List (List Nat) → Prop
  | _, [] => True
  | i, d :: ds => (∀ v ∈ d, v ≤ K.m (i+1)) ∧ DomOK K (i+1) ds

theorem kidsW_mem (K : Case) (z i : Nat) (go : Nat → Nat → Nat) (S r path : Nat) (d : List Nat) (v : Nat)
    (hv : v ∈ d) (b : Nat)
    (hb : (cond (pruneW K z i (upd K i S v) r) (go (upd K i S v) (Nat.lor path (Nat.pow 2 (17 * i + v)))) 0).testBit b = true) :
    (kidsW K z i go S r path d).testBit b = true := by
  induction d with
  | nil => simp at hv
  | cons w d ih =>
    simp only [kidsW, Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Or.inl hb
    · exact Or.inr (ih hv)

theorem dfsW_sound (K : Case) (z : Nat) (hq : ∀ u, K.q u z < 2) (hub : K.ub ≤ 400) :
    ∀ (ds : List (List Nat)) (i : Nat) (h : Nat → Nat) (path : Nat) (t : List Nat),
    i + ds.length = 15 → DomOK K i ds → (∀ u < 16, h u + sumM K i ds < 256) →
    t ∈ dfs K z i ds h (sumM K i ds) →
    (∀ b, path.testBit b = true → (dfsW K z i ds (pkL (vecOf h)) (sumM K i ds) path).testBit b = true) ∧
    (∀ j < t.length, (dfsW K z i ds (pkL (vecOf h)) (sumM K i ds) path).testBit (17 * (i + j) + t.getD j 0) = true)
  | [], i, h, path, t, _, _, hb, ht => by
    have hb' : ∀ u < 16, h u < 256 := fun u hu => by have := hb u hu; simp [sumM] at this; omega
    simp only [dfs] at ht
    split at ht
    · rename_i hf
      simp only [List.mem_singleton] at ht
      subst ht
      have hw : finW K z (pkL (vecOf h)) = true := by rw [pkL_vecOf, finW_eq K z h hb' hub hq]; exact hf
      simp only [dfsW, hw, Bool.cond_true]
      exact ⟨fun b hb => hb, fun j hj => by simp at hj⟩
    · simp at ht
  | d :: ds, i, h, path, t, hl, hd, hb, ht => by
    simp only [List.length_cons] at hl
    obtain ⟨hd1, hd2⟩ := hd
    have hrest : Nat.sub (sumM K i (d :: ds)) (K.m (i+1)) = sumM K (i+1) ds := by
      show sumM K i (d :: ds) - K.m (i+1) = _
      simp [sumM]
    simp only [dfs, List.mem_flatMap] at ht
    obtain ⟨v, hv, ht⟩ := ht
    split at ht
    · rename_i hp
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      have hr2 : sumM K i (d :: ds) - K.m (i+1) = sumM K (i+1) ds := hrest
      rw [hr2] at ht' hp
      have hvm := hd1 v hv
      have hb' : ∀ u < 16, (h u + contrib K i u v) + sumM K (i+1) ds < 256 := by
        intro u hu
        have := hb u hu
        have := contrib_le K i u v hvm
        simp only [sumM] at *
        omega
      have hbh : ∀ u < 16, h u < 256 := fun u hu => by have := hb u hu; omega
      have hb'' : ∀ u < 16, h u + contrib K i u v < 256 := fun u hu => by have := hb' u hu; omega
      have hupd : upd K i (pkL (vecOf h)) v = pkL (vecOf (fun u => h u + contrib K i u v)) := by
        rw [pkL_vecOf, pkL_vecOf, upd_eq]
      have hpw : pruneW K z i (upd K i (pkL (vecOf h)) v) (sumM K (i+1) ds) = true := by
        rw [hupd, pkL_vecOf, pruneW_eq K z i _ _ (by omega) hb'' hub]
        exact hp
      obtain ⟨ih1, ih2⟩ := dfsW_sound K z hq hub ds (i+1) (fun u => h u + contrib K i u v)
        (Nat.lor path (Nat.pow 2 (17 * i + v))) t' (by omega) hd2 hb' ht'
      have hk : ∀ b, (dfsW K z (i+1) ds (pkL (vecOf (fun u => h u + contrib K i u v))) (sumM K (i+1) ds)
          (Nat.lor path (Nat.pow 2 (17 * i + v)))).testBit b = true →
          (dfsW K z i (d :: ds) (pkL (vecOf h)) (sumM K i (d :: ds)) path).testBit b = true := by
        intro b hbit
        show (kidsW K z i (fun S' p => dfsW K z (i+1) ds S' (Nat.sub (sumM K i (d :: ds)) (K.m (i+1))) p)
          (pkL (vecOf h)) (Nat.sub (sumM K i (d :: ds)) (K.m (i+1))) path d).testBit b = true
        rw [hrest]
        apply kidsW_mem _ _ _ _ _ _ _ d v hv b
        rw [hpw, Bool.cond_true, hupd]
        exact hbit
      have hpath' : ∀ b, path.testBit b = true → (Nat.lor path (Nat.pow 2 (17 * i + v))).testBit b = true := by
        intro b hb0
        simp only [Nat.lor_eq, Nat.testBit_or, hb0, Bool.true_or]
      refine ⟨fun b hb0 => hk b (ih1 b (hpath' b hb0)), fun j hj => ?_⟩
      cases j with
      | zero =>
        apply hk
        apply ih1
        simp only [Nat.lor_eq, Nat.pow_eq, Nat.testBit_or, List.getD_cons_zero, Nat.add_zero,
          Nat.testBit_two_pow_self, Bool.or_true]
      | succ j =>
        apply hk
        simp only [List.length_cons] at hj
        have := ih2 j (by omega)
        rw [show 17 * (i + (j + 1)) = 17 * (i + 1 + j) by ring, List.getD_cons_succ]
        exact this
    · simp at ht

end Binary73.TypeBC.VecProof
