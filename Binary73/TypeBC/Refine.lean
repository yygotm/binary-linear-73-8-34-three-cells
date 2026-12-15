import Binary73.TypeBC.Model



















namespace Binary73.TypeBC.Refine
open Model




def contrib (K : Case) (i u t : Nat) : Nat := if dotp (i+1) u = 0 then t else K.m (i+1) - t

theorem contrib_le (K : Case) (i u t : Nat) (h : t ≤ K.m (i+1)) : contrib K i u t ≤ K.m (i+1) := by
  unfold contrib; split <;> omega

theorem tval_le_card (P z : Nat) : tval P z ≤ card P := by
  unfold tval card count16
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro p _ h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem count16_split (a b : Nat → Bool) :
    count16 (fun p => a p && b p) + count16 (fun p => a p && !b p) = count16 a := by
  unfold count16
  simp only [← List.countP_eq_length_filter]
  induction (List.range 16) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases a x <;> cases b x <;> simp <;> omega

theorem cnt_eq (K : Case) (P i u z : Nat) (hc : card P = K.m (i+1)) :
    cnt P (i+1) u z = contrib K i u (tval P z) := by
  have hl := dotp_lt (i+1) u
  have split := count16_split (fun p => P.testBit p) (fun p => dotp p z == 1)
  have hle := tval_le_card P z
  unfold contrib
  by_cases h0 : dotp (i+1) u = 0
  · rw [if_pos h0]
    unfold cnt tval
    congr 1
    funext p
    rw [h0]
    have := dotp_lt p z
    cases P.testBit p <;> simp <;> omega
  · rw [if_neg h0]
    have h1 : dotp (i+1) u = 1 := by omega
    have e : cnt P (i+1) u z = count16 (fun p => P.testBit p && !(dotp p z == 1)) := by
      unfold cnt
      congr 1
      funext p
      rw [h1]
      rcases (show dotp p z = 0 ∨ dotp p z = 1 by have := dotp_lt p z; omega) with h | h <;>
        rw [h] <;> cases P.testBit p <;> decide
    rw [e]
    unfold tval at hle ⊢
    unfold card at hc
    omega



def prune (K : Case) (acc : Nat → Nat) (r : Nat) : Bool :=
  (List.range 16).all (fun u => decide (acc u ≤ K.ub) && decide (34 ≤ acc u + r))

def final (K : Case) (z : Nat) (acc : Nat → Nat) : Bool :=
  (List.range 16).all (fun u =>
    decide (34 ≤ acc u) && decide (acc u ≤ K.ub) && decide (acc u % 4 = 2 * K.q u z))


def sumM (K : Case) : Nat → List (List Nat) → Nat
  | _, [] => 0
  | i, _ :: ds => K.m (i+1) + sumM K (i+1) ds









def cons : List (List (List Nat)) := [
  [],
  [],
  [[0,4,8,12], [1,5,9,13], [2,6,10,14], [3,7,11,15]],
  [],
  [[0,2,8,10], [1,3,9,11], [4,6,12,14], [5,7,13,15]],
  [[0,1,8,9], [0,7,8,15], [1,6,9,14], [2,3,10,11], [2,5,10,13], [3,4,11,12], [4,5,12,13], [6,7,14,15]],
  [[0,3,8,11], [0,5,8,13], [0,6,8,14], [0,8], [1,2,9,10], [1,4,9,12], [1,7,9,15], [1,9], [2,4,10,12], [2,7,10,15], [2,10], [3,5,11,13], [3,6,11,14], [3,11], [4,7,12,15], [4,12], [5,6,13,14], [5,13], [6,14], [7,15]],
  [],
  [[0,2,4,6], [1,3,5,7], [8,10,12,14], [9,11,13,15]],
  [[0,1,4,5], [0,4,11,15], [1,5,10,14], [2,3,6,7], [2,6,9,13], [3,7,8,12], [8,9,12,13], [10,11,14,15]],
  [[0,3,4,7], [0,4], [0,4,9,13], [0,4,10,14], [1,2,5,6], [1,5], [1,5,8,12], [1,5,11,15], [2,6], [2,6,8,12], [2,6,11,15], [3,7], [3,7,9,13], [3,7,10,14], [8,11,12,15], [8,12], [9,10,13,14], [9,13], [10,14], [11,15]],
  [[0,1,2,3], [0,1,14,15], [0,2,13,15], [0,3,13,14], [1,2,12,15], [1,3,12,14], [2,3,12,13], [4,5,6,7], [4,5,10,11], [4,6,9,11], [4,7,9,10], [5,6,8,11], [5,7,8,10], [6,7,8,9], [8,9,10,11], [12,13,14,15]],
  [[0,2], [0,2,5,7], [0,2,9,11], [0,2,12,14], [0,5,11,14], [0,7,9,14], [0,14], [1,3], [1,3,4,6], [1,3,8,10], [1,3,13,15], [1,4,10,15], [1,6,8,15], [1,15], [2,5,11,12], [2,7,9,12], [2,12], [3,4,10,13], [3,6,8,13], [3,13], [4,6], [4,6,8,10], [4,6,13,15], [4,10], [5,7], [5,7,9,11], [5,7,12,14], [5,11], [6,8], [7,9], [8,10], [8,10,13,15], [9,11], [9,11,12,14], [12,14], [13,15]],
  [[0,1], [0,1,6,7], [0,1,10,11], [0,1,12,13], [0,6,11,13], [0,7], [0,7,10,13], [0,7,11,12], [0,11], [0,13], [1,6], [1,6,10,13], [1,6,11,12], [1,7,10,12], [1,10], [1,12], [2,3], [2,3,4,5], [2,3,8,9], [2,3,14,15], [2,4,9,15], [2,5], [2,5,8,15], [2,5,9,14], [2,9], [2,15], [3,4], [3,4,8,15], [3,4,9,14], [3,5,8,14], [3,8], [3,14], [4,5], [4,5,8,9], [4,5,14,15], [4,9], [4,15], [5,8], [5,14], [6,7], [6,7,10,11], [6,7,12,13], [6,11], [6,13], [7,10], [7,12], [8,9], [8,9,14,15], [8,15], [9,14], [10,11], [10,11,12,13], [10,13], [11,12], [12,13], [14,15]],
  [[0,3], [0,3,5,6], [0,3,9,10], [0,3,12,15], [0,5], [0,5,9,12], [0,5,10,15], [0,6], [0,6,9,15], [0,6,10,12], [0,9], [0,10], [0,12], [0,15], [1,2], [1,2,4,7], [1,2,8,11], [1,2,13,14], [1,4], [1,4,8,13], [1,4,11,14], [1,7], [1,7,8,14], [1,7,11,13], [1,8], [1,11], [1,13], [1,14], [2,4], [2,4,8,14], [2,4,11,13], [2,7], [2,7,8,13], [2,7,11,14], [2,8], [2,11], [2,13], [2,14], [3,5], [3,5,9,15], [3,5,10,12], [3,6], [3,6,9,12], [3,6,10,15], [3,9], [3,10], [3,12], [3,15], [4,7], [4,7,8,11], [4,7,13,14], [4,8], [4,11], [4,13], [4,14], [5,6], [5,6,9,10], [5,6,12,15], [5,9], [5,10], [5,12], [5,15], [6,9], [6,10], [6,12], [6,15], [7,8], [7,11], [7,13], [7,14], [8,11], [8,11,13,14], [8,13], [8,14], [9,10], [9,10,12,15], [9,12], [9,15], [10,12], [10,15], [11,13], [11,14], [12,15], [13,14]]]

def zeroCount (j : Nat) (U : List Nat) : Nat := (U.filter (fun u => dotp (j+1) u == 0)).length
def oneCount (j : Nat) (U : List Nat) : Nat := (U.filter (fun u => !(dotp (j+1) u == 0))).length


theorem cons_ok : ∀ i < 15, ∀ U ∈ cons.getD i [],
    (∀ u ∈ U, u < 16) ∧ ∀ j < 15, i < j → 2 * zeroCount j U = U.length := by decide +kernel

def cosetOK (K : Case) (z : Nat) (acc : Nat → Nat) (r : Nat) (U : List Nat) : Bool :=
  decide (34 * U.length ≤ (U.map acc).sum + U.length / 2 * r) &&
  decide ((U.map acc).sum + U.length / 2 * r ≤ K.ub * U.length) &&
  decide (((U.map acc).sum + U.length / 2 * r) % 4 = (U.map (fun u => 2 * K.q u z)).sum % 4)

def prune2 (K : Case) (z i : Nat) (acc : Nat → Nat) (r : Nat) : Bool :=
  prune K acc r && (cons.getD i []).all (cosetOK K z acc r)



def dfs (K : Case) (z : Nat) : Nat → List (List Nat) → (Nat → Nat) → Nat → List (List Nat)
  | _, [], acc, _ => if final K z acc then [[]] else []
  | i, d :: ds, acc, rest =>
    d.flatMap (fun v =>
      if prune2 K z i (fun u => acc u + contrib K i u v) (rest - K.m (i+1)) then
        (dfs K z (i+1) ds (fun u => acc u + contrib K i u v) (rest - K.m (i+1))).map (v :: ·)
      else [])


def Fits (K : Case) : Nat → List (List Nat) → List Nat → Prop
  | _, [], [] => True
  | i, d :: ds, v :: t => v ∈ d ∧ v ≤ K.m (i+1) ∧ Fits K (i+1) ds t
  | _, _, _ => False


def total (K : Case) : Nat → List Nat → Nat → Nat
  | _, [], _ => 0
  | i, v :: t, u => contrib K i u v + total K (i+1) t u

theorem total_le (K : Case) : ∀ (ds : List (List Nat)) (i : Nat) (t : List Nat) (u : Nat),
    Fits K i ds t → total K i t u ≤ sumM K i ds
  | [], _, [], _, _ => by simp [total, sumM]
  | [], _, _ :: _, _, h => by simp [Fits] at h
  | _ :: _, _, [], _, h => by simp [Fits] at h
  | d :: ds, i, v :: t, u, h => by
    obtain ⟨_, hv, hf⟩ := h
    have := total_le K ds (i+1) t u hf
    have := contrib_le K i u v hv
    simp only [total, sumM]; omega

theorem sum_contrib_split (K : Case) (j v : Nat) : ∀ U : List Nat,
    (U.map (fun u => contrib K j u v)).sum = zeroCount j U * v + oneCount j U * (K.m (j+1) - v) ∧
    zeroCount j U + oneCount j U = U.length
  | [] => by simp [zeroCount, oneCount]
  | u :: U => by
    obtain ⟨ih1, ih2⟩ := sum_contrib_split K j v U
    by_cases h : dotp (j+1) u = 0
    · have e0 : zeroCount j (u :: U) = zeroCount j U + 1 := by simp [zeroCount, List.filter_cons, h]
      have e1 : oneCount j (u :: U) = oneCount j U := by simp [oneCount, List.filter_cons, h]
      have hc : contrib K j u v = v := by simp [contrib, h]
      rw [List.map_cons, List.sum_cons, ih1, hc, e0, e1, List.length_cons]
      constructor
      · ring
      · omega
    · have e0 : zeroCount j (u :: U) = zeroCount j U := by simp [zeroCount, List.filter_cons, h]
      have e1 : oneCount j (u :: U) = oneCount j U + 1 := by simp [oneCount, List.filter_cons, h]
      have hc : contrib K j u v = K.m (j+1) - v := by simp [contrib, h]
      rw [List.map_cons, List.sum_cons, ih1, hc, e0, e1, List.length_cons]
      constructor
      · ring
      · omega

theorem sum_contrib_bal (K : Case) (j v : Nat) (U : List Nat) (hv : v ≤ K.m (j+1))
    (hb : 2 * zeroCount j U = U.length) :
    (U.map (fun u => contrib K j u v)).sum = U.length / 2 * K.m (j+1) := by
  obtain ⟨h1, h2⟩ := sum_contrib_split K j v U
  have hc : oneCount j U = zeroCount j U := by omega
  have hl : U.length / 2 = zeroCount j U := by omega
  rw [h1, hc, hl, ← Nat.mul_add, Nat.add_sub_cancel' hv]

theorem sum_total_bal (K : Case) (U : List Nat) : ∀ (ds : List (List Nat)) (i : Nat) (t : List Nat),
    Fits K i ds t → (∀ j, i ≤ j → j < i + ds.length → 2 * zeroCount j U = U.length) →
    (U.map (total K i t)).sum = U.length / 2 * sumM K i ds
  | [], _, [], _, _ => by simp [total, sumM]
  | [], _, _ :: _, h, _ => by simp [Fits] at h
  | _ :: _, _, [], h, _ => by simp [Fits] at h
  | d :: ds, i, v :: t, h, hb => by
    obtain ⟨_, hv, hf⟩ := h
    have e : (U.map (total K i (v :: t))) = U.map (fun u => contrib K i u v + total K (i+1) t u) := by
      apply List.map_congr_left; intro u _; simp [total]
    rw [e, List.sum_map_add, sum_contrib_bal K i v U hv (hb i (by omega) (by simp)),
      sum_total_bal K U ds (i+1) t hf (fun j h1 h2 => hb j (by omega) (by simp; omega))]
    simp only [sumM, Nat.mul_add]

theorem sum_lower (f : Nat → Nat) (a : Nat) : ∀ U : List Nat, (∀ u ∈ U, a ≤ f u) →
    a * U.length ≤ (U.map f).sum
  | [], _ => by simp
  | u :: U, h => by
    have := sum_lower f a U (fun x hx => h x (List.mem_cons_of_mem u hx))
    have := h u (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

theorem sum_upper (f : Nat → Nat) (b : Nat) : ∀ U : List Nat, (∀ u ∈ U, f u ≤ b) →
    (U.map f).sum ≤ b * U.length
  | [], _ => by simp
  | u :: U, h => by
    have := sum_upper f b U (fun x hx => h x (List.mem_cons_of_mem u hx))
    have := h u (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

theorem sum_mod4 (f g : Nat → Nat) : ∀ U : List Nat, (∀ u ∈ U, f u % 4 = g u % 4) →
    (U.map f).sum % 4 = (U.map g).sum % 4
  | [], _ => by simp
  | u :: U, h => by
    have := sum_mod4 f g U (fun x hx => h x (List.mem_cons_of_mem u hx))
    have := h u (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]; omega

theorem dfs_complete (K : Case) (z : Nat) : ∀ (ds : List (List Nat)) (i : Nat) (acc : Nat → Nat)
    (t : List Nat), i + ds.length = 15 → Fits K i ds t →
    final K z (fun u => acc u + total K i t u) = true →
    t ∈ dfs K z i ds acc (sumM K i ds)
  | [], _, acc, [], _, _, hf => by
    simp only [total, Nat.add_zero] at hf
    simp [dfs, hf]
  | [], _, _, _ :: _, _, h, _ => by simp [Fits] at h
  | _ :: _, _, _, [], _, h, _ => by simp [Fits] at h
  | d :: ds, i, acc, v :: t, hi, h, hf => by
    obtain ⟨hd, hv, hfit⟩ := h
    simp only [List.length_cons] at hi
    have hrest : sumM K i (d :: ds) - K.m (i+1) = sumM K (i+1) ds := by simp [sumM]
    have hle := fun u => total_le K ds (i+1) t u hfit
    have hfin := hf
    simp only [final, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hfin

    have hW : ∀ u, acc u + total K i (v :: t) u = (acc u + contrib K i u v) + total K (i+1) t u := by
      intro u; simp only [total]; omega
    have hp : prune2 K z i (fun u => acc u + contrib K i u v) (sumM K i (d :: ds) - K.m (i+1)) = true := by
      rw [hrest]
      simp only [prune2, Bool.and_eq_true]
      constructor
      · simp only [prune, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        intro u hu
        obtain ⟨⟨h1, h2⟩, _⟩ := hfin u hu
        have := hle u
        rw [hW] at h1 h2
        constructor <;> omega
      · rw [List.all_eq_true]
        intro U hU
        obtain ⟨hr, hb⟩ := cons_ok i (by omega) U hU
        have hsum : (U.map (fun u => acc u + total K i (v :: t) u)).sum =
            (U.map (fun u => acc u + contrib K i u v)).sum + U.length / 2 * sumM K (i+1) ds := by
          have e : U.map (fun u => acc u + total K i (v :: t) u) =
              U.map (fun u => (acc u + contrib K i u v) + total K (i+1) t u) :=
            List.map_congr_left (fun u _ => hW u)
          rw [e, List.sum_map_add, sum_total_bal K U ds (i+1) t hfit
            (fun j h1 h2 => hb j (by omega) (by omega))]
        have lo := sum_lower (fun u => acc u + total K i (v :: t) u) 34 U
          (fun u hu => (hfin u (hr u hu)).1.1)
        have up := sum_upper (fun u => acc u + total K i (v :: t) u) K.ub U
          (fun u hu => (hfin u (hr u hu)).1.2)
        have md := sum_mod4 (fun u => acc u + total K i (v :: t) u) (fun u => 2 * K.q u z) U
          (fun u hu => by have := (hfin u (hr u hu)).2; omega)
        rw [hsum] at lo up md
        simp only [cosetOK, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨lo, up⟩, md⟩
    have ih := dfs_complete K z ds (i+1) (fun u => acc u + contrib K i u v) t (by omega) hfit (by
      have e : (fun u => (acc u + contrib K i u v) + total K (i+1) t u) =
          (fun u => acc u + total K i (v :: t) u) := by
        funext u; exact (hW u).symm
      rw [e]; exact hf)
    simp only [dfs, List.mem_flatMap]
    refine ⟨v, hd, ?_⟩
    rw [if_pos hp, hrest]
    exact List.mem_map.mpr ⟨t, ih, rfl⟩



def orMask (f : List Nat → Nat) (xs : List (List Nat)) (a : Nat) : Nat :=
  xs.foldl (fun acc x => acc ||| 2 ^ f x) a

theorem orMask_keep (f : List Nat → Nat) : ∀ (xs : List (List Nat)) (a k : Nat),
    a.testBit k = true → (orMask f xs a).testBit k = true
  | [], _, _, h => h
  | x :: xs, a, k, h => by
    unfold orMask
    simp only [List.foldl_cons]
    apply orMask_keep f xs
    rw [Nat.testBit_or, h, Bool.true_or]

theorem orMask_mem (f : List Nat → Nat) : ∀ (xs : List (List Nat)) (a : Nat) (x : List Nat),
    x ∈ xs → (orMask f xs a).testBit (f x) = true
  | [], _, _, h => by simp at h
  | y :: ys, a, x, h => by
    unfold orMask
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · apply orMask_keep f ys
      rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
    · exact orMask_mem f ys _ x h




def tvec (P : Nat) : List Nat := (List.range 16).map (tval P)

theorem tvec_get (P z : Nat) (hz : z < 16) : (tvec P).getD z 0 = tval P z := by
  simp [tvec, List.getD_eq_getElem?_getD, hz]


def domList (R : List (List Nat)) (z : Nat) : List Nat :=
  (List.range 17).filter (fun v => (orMask (fun r => r.getD z 0) R 0).testBit v)

def column (K : Case) (rows : List (List (List Nat))) (z : Nat) : List (List Nat) :=
  dfs K z 0 (lams.map (fun i => domList (rows.getD i []) z)) (fun _ => outer K.e z)
    (sumM K 0 (lams.map (fun i => domList (rows.getD i []) z)))


def projMask (col : List (List Nat)) (i : Nat) : Nat := orMask (fun c => c.getD i 0) col 0

def zs : List Nat := List.range' 1 15

def keepRow (cols : List (List (List Nat))) (i : Nat) (r : List Nat) : Bool :=
  (List.range 15).all (fun j => (projMask (cols.getD j []) i).testBit (r.getD (j+1) 0))

def step (K : Case) (rows : List (List (List Nat))) : Option (List (List (List Nat))) :=
  stepWith rows (zs.map (column K rows))
where
  stepWith (rows : List (List (List Nat))) (cols : List (List (List Nat))) :
      Option (List (List (List Nat))) :=
    if cols.any (fun c => c.isEmpty) then none
    else
      let rows' := lams.map (fun i => (rows.getD i []).filter (keepRow cols i))
      if rows'.any (fun R => R.isEmpty) then none else some rows'

def refine (K : Case) : Nat → List (List (List Nat)) → Option (List (List (List Nat)))
  | 0, rows => some rows
  | n+1, rows =>
    match step K rows with
    | none => none
    | some rows' => refine K n rows'


def Keeps (rows : List (List (List Nat))) (P : Nat → Nat) : Prop :=
  rows.length = 15 ∧ ∀ i < 15, tvec (P (i+1)) ∈ rows.getD i []




def colOf (P : Nat → Nat) (z : Nat) : List Nat := lams.map (fun i => tval (P (i+1)) z)

theorem fits_range (K : Case) (D : Nat → List Nat) (g : Nat → Nat) :
    ∀ (n i : Nat), (∀ j < n, g (i+j) ∈ D (i+j) ∧ g (i+j) ≤ K.m (i+j+1)) →
    Fits K i ((List.range n).map (fun j => D (i+j))) ((List.range n).map (fun j => g (i+j)))
  | 0, _, _ => by simp [Fits]
  | n+1, i, h => by
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    refine ⟨h0.1, h0.2, ?_⟩
    have e1 : ((fun j => D (i+j)) ∘ Nat.succ) = (fun j => D ((i+1)+j)) := by
      funext j; simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    have e2 : ((fun j => g (i+j)) ∘ Nat.succ) = (fun j => g ((i+1)+j)) := by
      funext j; simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    rw [e1, e2]
    apply fits_range K D g n (i+1)
    intro j hj
    have := h (j+1) (by omega)
    rw [show i+(j+1) = i+1+j by omega] at this
    exact this

theorem total_range (K : Case) (g : Nat → Nat) (u : Nat) :
    ∀ (n i : Nat), total K i ((List.range n).map (fun j => g (i+j))) u =
      ((List.range n).map (fun j => contrib K (i+j) u (g (i+j)))).sum
  | 0, _ => by simp [total]
  | n+1, i => by
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.sum_cons, total, Nat.add_zero]
    congr 1
    have e1 : ((fun j => g (i+j)) ∘ Nat.succ) = (fun j => g ((i+1)+j)) := by
      funext j; simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    have e2 : ((fun j => contrib K (i+j) u (g (i+j))) ∘ Nat.succ) =
        (fun j => contrib K ((i+1)+j) u (g ((i+1)+j))) := by
      funext j; simp only [Function.comp, Nat.succ_eq_add_one]; rw [show i+(j+1) = i+1+j by omega]
    rw [e1, e2]
    exact total_range K g u n (i+1)

theorem weight_eq (K : Case) (P : Nat → Nat) (hc : ∀ i < 15, card (P (i+1)) = K.m (i+1))
    (u z : Nat) : weight K P u z = outer K.e z + total K 0 (colOf P z) u := by
  unfold weight colOf lams
  have := total_range K (fun j => tval (P (j+1)) z) u 15 0
  simp only [Nat.zero_add] at this
  rw [this]
  have hm : (List.range 15).map (fun i => cnt (P (i+1)) (i+1) u z) =
      (List.range 15).map (fun j => contrib K j u (tval (P (j+1)) z)) :=
    List.map_congr_left (fun j hj => cnt_eq K (P (j+1)) j u z (hc j (List.mem_range.mp hj)))
  rw [hm]

theorem mem_column (K : Case) (rows : List (List (List Nat))) (P : Nat → Nat)
    (hv : Valid K P) (hk : Keeps rows P) (z : Nat) (hz1 : 1 ≤ z) (hz : z < 16) :
    colOf P z ∈ column K rows z := by
  unfold column
  apply dfs_complete
  · simp [lams]
  · unfold lams colOf
    have := fits_range K (fun j => domList (rows.getD j []) z) (fun j => tval (P (j+1)) z) 15 0
    simp only [Nat.zero_add] at this
    apply this
    intro j hj
    refine ⟨?_, ?_⟩
    · unfold domList
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr ?_, ?_⟩
      · have := tval_le_card (P (j+1)) z
        have : card (P (j+1)) ≤ 16 := by
          unfold card count16
          exact (List.length_filter_le _ _).trans (by simp)
        omega
      · have hm := orMask_mem (fun r => r.getD z 0) (rows.getD j []) 0 (tvec (P (j+1))) (hk.2 j hj)
        simp only [tvec_get _ _ hz] at hm
        exact hm
    · have := tval_le_card (P (j+1)) z
      rw [hv.1 j hj] at this
      exact this
  · simp only [final, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    intro u hu
    have w := hv.2 u hu z hz (by omega)
    rw [weight_eq K P hv.1 u z] at w
    exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩

theorem step_sound (K : Case) (rows : List (List (List Nat))) (P : Nat → Nat)
    (hv : Valid K P) (hk : Keeps rows P) :
    ∃ rows', step K rows = some rows' ∧ Keeps rows' P := by
  have hcol : ∀ j < 15, colOf P (j+1) ∈ (zs.map (column K rows)).getD j [] := by
    intro j hj
    have e : (zs.map (column K rows)).getD j [] = column K rows (j+1) := by
      simp [zs, List.getD_eq_getElem?_getD, hj, Nat.add_comm]
    rw [e]
    exact mem_column K rows P hv hk (j+1) (by omega) (by omega)
  have hne : (zs.map (column K rows)).any (fun c => c.isEmpty) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨c, hc, he⟩ := h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    have hz' := List.mem_range'.mp hz
    have := mem_column K rows P hv hk z (by omega) (by omega)
    rw [List.isEmpty_iff] at he
    rw [he] at this
    simp at this
  have hkeep : ∀ i < 15, keepRow (zs.map (column K rows)) i (tvec (P (i+1))) = true := by
    intro i hi
    simp only [keepRow, List.all_eq_true, List.mem_range]
    intro j hj
    rw [tvec_get _ _ (by omega)]
    have hm := orMask_mem (fun c => c.getD i 0) _ 0 (colOf P (j+1)) (hcol j hj)
    have e : (colOf P (j+1)).getD i 0 = tval (P (i+1)) (j+1) := by
      simp [colOf, lams, List.getD_eq_getElem?_getD, hi]
    rw [e] at hm
    exact hm
  obtain ⟨rows', hr⟩ : ∃ r : List (List (List Nat)),
      r = lams.map (fun i => (rows.getD i []).filter (keepRow (zs.map (column K rows)) i)) := ⟨_, rfl⟩
  have hget : ∀ i < 15, rows'.getD i [] = (rows.getD i []).filter (keepRow (zs.map (column K rows)) i) := by
    intro i hi
    simp [hr, lams, List.getD_eq_getElem?_getD, hi]
  have hk' : Keeps rows' P := by
    refine ⟨by simp [hr, lams], ?_⟩
    intro i hi
    rw [hget i hi, List.mem_filter]
    exact ⟨hk.2 i hi, hkeep i hi⟩
  have hne' : rows'.any (fun R => R.isEmpty) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨R, hR, he⟩ := h
    rw [hr] at hR
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hR
    have hi' := List.mem_range.mp hi
    have := hk'.2 i hi'
    rw [hget i hi'] at this
    rw [List.isEmpty_iff] at he
    rw [he] at this
    simp at this
  refine ⟨rows', ?_, hk'⟩
  have h1 : ¬ ((zs.map (column K rows)).any (fun c => c.isEmpty) = true) := by
    rw [hne]; simp
  have h2 : ¬ ((lams.map (fun i => (rows.getD i []).filter (keepRow (zs.map (column K rows)) i))).any
      (fun R => R.isEmpty) = true) := by
    rw [← hr, hne']; simp
  unfold step step.stepWith
  rw [if_neg h1]
  dsimp only
  rw [if_neg h2, hr]

theorem refine_sound (K : Case) (P : Nat → Nat) (hv : Valid K P) :
    ∀ (n : Nat) (rows : List (List (List Nat))), Keeps rows P → refine K n rows ≠ none
  | 0, _, _ => by simp [refine]
  | n+1, rows, hk => by
    obtain ⟨rows', hs, hk'⟩ := step_sound K rows P hv hk
    simp only [refine, hs]
    exact refine_sound K P hv n rows' hk'




def initRow (K : Case) (i : Nat) : List (List Nat) :=
  ((List.range 65536).filter (fun P => card P == K.m (i+1))).map tvec

def initRows (K : Case) : List (List (List Nat)) := lams.map (initRow K)

theorem testBit_mod (P p : Nat) (hp : p < 16) : (P % 65536).testBit p = P.testBit p := by
  rw [show (65536 : Nat) = 2^16 by norm_num, Nat.testBit_mod_two_pow]
  simp [hp]

theorem count16_mod (P : Nat) (f : Nat → Bool) :
    count16 (fun p => (P % 65536).testBit p && f p) = count16 (fun p => P.testBit p && f p) := by
  unfold count16
  congr 1
  apply List.filter_congr
  intro p hp
  rw [testBit_mod P p (List.mem_range.mp hp)]

theorem init_keeps (K : Case) (P : Nat → Nat) (hv : Valid K P) : Keeps (initRows K) P := by
  refine ⟨by simp [initRows, lams], ?_⟩
  intro i hi
  have e : (initRows K).getD i [] = initRow K i := by
    simp [initRows, lams, List.getD_eq_getElem?_getD, hi]
  rw [e]
  unfold initRow
  apply List.mem_map.mpr
  refine ⟨P (i+1) % 65536, ?_, ?_⟩
  · rw [List.mem_filter]
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
    have hc := hv.1 i hi
    have : card (P (i+1) % 65536) = card (P (i+1)) := by
      unfold card count16
      congr 1
      apply List.filter_congr
      intro p hp
      exact testBit_mod _ p (List.mem_range.mp hp)
    simp [this, hc]
  · unfold tvec
    apply List.map_congr_left
    intro z _
    unfold tval
    have := count16_mod (P (i+1)) (fun p => dotp p z == 1)
    exact this


theorem no_solution (K : Case) (n : Nat) (h : refine K n (initRows K) = none) (P : Nat → Nat) :
    ¬ Valid K P := fun hv => refine_sound K P hv n (initRows K) (init_keeps K P hv) h

end Binary73.TypeBC.Refine
