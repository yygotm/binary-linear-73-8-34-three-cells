import Binary73.TypeBC.Rows
import Binary73.TypeBC.VecProof












namespace Binary73.TypeBC.RowTab
open Model Refine Vec VecProof Rows



inductive Tr where
  | nil
  | node (l : Tr) (k : Nat) (r : Tr)

def Tr.find : Tr → Nat → Bool
  | .nil, _ => false
  | .node l k r, x => if x < k then l.find x else if k < x then r.find x else true

def Tr.toList : Tr → List Nat
  | .nil => []
  | .node l k r => l.toList ++ k :: r.toList

theorem Tr.find_mem : ∀ (t : Tr) (x : Nat), t.find x = true → x ∈ t.toList
  | .nil, _, h => by simp [Tr.find] at h
  | .node l k r, x, h => by
    simp only [Tr.find] at h
    simp only [Tr.toList, List.mem_append, List.mem_cons]
    by_cases h1 : x < k
    · rw [if_pos h1] at h; exact Or.inl (Tr.find_mem l x h)
    · rw [if_neg h1] at h
      by_cases h2 : k < x
      · rw [if_pos h2] at h; exact Or.inr (Or.inr (Tr.find_mem r x h))
      · exact Or.inr (Or.inl (by omega))




def keyL (l : List Nat) : Nat := l.foldl (fun a x => 8 * a + x) 0




structure RP where
  K : Nat
  num : List Nat
  base : List Nat
  mm : List Nat


def maskU (u : Nat) : Nat := pk 15 (fun j => dotp (j+1) u)


def sOf (S j : Nat) : Nat := S / 4096 ^ j % 4096
def subOf (p : RP) (S j : Nat) : Nat := p.base.getD j 0 + 8 * sOf S j
def gOf (p : RP) (S j : Nat) : Nat := (p.num.getD j 0 - subOf p S j) / 16
def okJ (p : RP) (S j : Nat) : Bool :=
  decide (subOf p S j ≤ p.num.getD j 0) && (p.num.getD j 0 - subOf p S j) % 16 == 0 &&
    decide (gOf p S j ≤ p.mm.getD j 0)

def leafOK (p : RP) (T : Tr) (S : Nat) : Bool :=
  !((List.range 15).all (okJ p S)) || T.find (keyL ((List.range 15).map (gOf p S)))

def allC (go : Nat → Bool) : Nat → Bool
  | 0 => go 0
  | c+1 => go (c+1) && allC go c

theorem allC_spec (go : Nat → Bool) : ∀ r, allC go r = true → ∀ c ≤ r, go c = true
  | 0, h, c, hc => by simp only [allC] at h; rw [show c = 0 by omega]; exact h
  | r+1, h, c, hc => by
    simp only [allC, Bool.and_eq_true] at h
    by_cases e : c = r+1
    · subst e; exact h.1
    · exact allC_spec go r h.2 c (by omega)


def enumF (p : RP) (T : Tr) (ms : List Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, r, S => r != 0 || leafOK p T S
  | n+1, u, r, S => allC (fun c => enumF p T ms n (u+1) (r - c) (S + c * ms.getD u 0)) r

theorem enumF_sound (p : RP) (T : Tr) (ms : List Nat) : ∀ (n u r S : Nat), enumF p T ms n u r S = true →
    ∀ k : Nat → Nat, ((List.range n).map (fun v => k (u+v))).sum = r →
      leafOK p T (S + ((List.range n).map (fun v => k (u+v) * ms.getD (u+v) 0)).sum) = true
  | 0, u, r, S, h, k, hk => by
    simp only [List.range_zero, List.map_nil, List.sum_nil] at hk ⊢
    subst hk
    simp only [enumF, bne_self_eq_false, Bool.false_or] at h
    simpa using h
  | n+1, u, r, S, h, k, hk => by
    simp only [enumF] at h
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map] at hk
    have hc : k u ≤ r := by simp at hk; omega
    have h2 := allC_spec _ r h (k u) hc
    have ih := enumF_sound p T ms n (u+1) (r - k u) (S + k u * ms.getD u 0) h2 (fun v => k v)
      (by
        have : ((List.range n).map (fun v => k (u+1+v))).sum = r - k u := by
          have e : ((List.range n).map ((fun v => k (u+v)) ∘ Nat.succ)).sum =
              ((List.range n).map (fun v => k (u+1+v))).sum := by
            congr 1; apply List.map_congr_left; intro v _; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]
          simp at hk; omega
        exact this)
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have e : ((List.range n).map ((fun v => k (u+v) * ms.getD (u+v) 0) ∘ Nat.succ)).sum =
        ((List.range n).map (fun v => k (u+1+v) * ms.getD (u+1+v) 0)).sum := by
      congr 1; apply List.map_congr_left; intro v _; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]
    rw [e, Nat.add_zero, ← Nat.add_assoc]
    exact ih

theorem allC_of (go : Nat → Bool) : ∀ r, (∀ c ≤ r, go c = true) → allC go r = true
  | 0, h => by simp only [allC]; exact h 0 (Nat.le_refl 0)
  | r+1, h => by
    simp only [allC, Bool.and_eq_true]
    exact ⟨h (r+1) (Nat.le_refl _), allC_of go r (fun c hc => h c (by omega))⟩


theorem enumF_of (p : RP) (T : Tr) (ms : List Nat) (n u r S : Nat)
    (h : ∀ c ≤ r, enumF p T ms n (u+1) (r - c) (S + c * ms.getD u 0) = true) :
    enumF p T ms (n+1) u r S = true := by
  simp only [enumF]
  exact allC_of _ r h

end Binary73.TypeBC.RowTab
