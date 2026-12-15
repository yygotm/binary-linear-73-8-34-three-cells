import Binary73.TypeBC.ReplayProof

namespace Binary73.TypeBC.Replay.Prepared
open Binary73.TypeBC.Replay

def binsFrom : List Nat → List Nat → List (Nat × Nat)
  | a :: as, b :: bs =>
    if a == 0 || b == 0 then binsFrom as bs else (a,b) :: binsFrom as bs
  | _, _ => []

def bins (d : CData) (i j : Nat) : List (Nat × Nat) :=
  if i < 15 ∧ 15 ≤ j ∧ j < 29 then binsFrom (aC d i (j - 15)) (aR d (j - 15) i)
  else if 15 ≤ i ∧ i < 29 ∧ j < 15 then binsFrom (aR d (i - 15) j) (aC d j (i - 15))
  else []

def arcAllowed (i j : Nat) : Prop :=
  (i < 15 ∧ 15 ≤ j ∧ j < 29) ∨ (15 ≤ i ∧ i < 29 ∧ j < 15)

def join (A : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b)::xs => (if A &&& a == 0 then 0 else b) ||| join A xs

theorem join_eq (A : Nat) (as bs : List Nat) :
    join A (binsFrom as bs) = orSel A as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      by_cases ha : a = 0
      · subst a
        simp [binsFrom, orSel, ih]
      by_cases hb : b = 0
      · subst b
        simp [binsFrom, orSel, ih]
      simp [binsFrom, orSel, join, ih, ha, hb]

theorem arc_formula (d : CData) (D : List Nat) (i j : Nat) (h : arcAllowed i j) :
    arcOp d D i j = gD D j &&& join (gD D i) (bins d i j) := by
  rcases h with h | h
  · simp [arcOp, bins, h, join_eq]
  · have hn : ¬ (i < 15 ∧ 15 ≤ j ∧ j < 29) := by omega
    simp [arcOp, bins, h, hn, join_eq]

theorem landAssoc (a b c : Nat) : (a &&& b) &&& c = a &&& (b &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp [Nat.testBit_and, Bool.and_assoc]

theorem landDistribute (a b c : Nat) : a &&& (b ||| c) = (a &&& b) ||| (a &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp [Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_left]

theorem landSelf (a b : Nat) : a &&& (a &&& b) = a &&& b := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp [Nat.testBit_and]

def allMeet : List Nat → Nat
  | [] => 0
  | a::as => andL a as

theorem andL_factor (a b : Nat) (xs : List Nat) :
    andL (a &&& b) xs = a &&& andL b xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change andL ((a &&& b) &&& x) xs = a &&& andL (b &&& x) xs
    rw [landAssoc, ih]

theorem andL_allMeet (A : Nat) (xs : List Nat) (h : xs ≠ []) :
    andL A xs = A &&& allMeet xs := by
  cases xs with
  | nil => contradiction
  | cons a as => exact andL_factor A a as

theorem orBits_factor (A : Nat) (F : Nat → List Nat) (hF : ∀ x, F x ≠ [])
    (xs : List Nat) (B : Nat) :
    orBits (fun x => andL A (F x)) xs B =
      A &&& orBits (fun x => allMeet (F x)) xs B := by
  induction xs generalizing B with
  | nil => simp [orBits]
  | cons x xs ih =>
    simp only [orBits, ih, andL_allMeet A _ (hF x), landDistribute]
    split <;> simp_all

def pairAllowed (row : Bool) (i j : Nat) : Prop :=
  if row then 15 ≤ i ∧ i < 29 ∧ 15 ≤ j ∧ j < 29 ∧ i ≠ j
  else i < 15 ∧ j < 15 ∧ i ≠ j

def rowTerms (d : CData) (i j key : Nat) : List Nat :=
  (List.range 15).map (fun l => allowM d l (i - 15) (j - 15) (dig key l))

def colTerms (d : CData) (i j P : Nat) : List Nat :=
  (List.range 14).map (fun k => fwdM d k i j (Model.tval P (zOf d k)))

def pairMask (d : CData) (row : Bool) (i j A : Nat) : Nat :=
  if row then orBits (fun key => allMeet (rowTerms d i j key)) (rowL d (i - 15)) A
  else orBits (fun P => allMeet (colTerms d i j P)) (colL d i) A

theorem pair_formula (d : CData) (D : List Nat) (row : Bool) (i j : Nat)
    (h : pairAllowed row i j) :
    (if row then rowPairOp d D i j else pairOp d D i j) =
      gD D j &&& pairMask d row i j (gD D i) := by
  cases row with
  | false =>
    simp only [pairAllowed, Bool.false_eq_true, ite_false] at h
    simp only [Bool.false_eq_true, ite_false, pairOp, ite_eq_left h, pairMask]
    change gD D j &&& orBits (fun x => andL (gD D j) (colTerms d i j x)) (colL d i) (gD D i) = _
    rw [orBits_factor _ _ (fun _ => by simp [colTerms]), landSelf]
  | true =>
    simp only [pairAllowed, ite_true] at h
    simp only [ite_true, rowPairOp, ite_eq_left h, pairMask]
    have hi : i - 15 + 15 = i := by omega
    rw [hi]
    change gD D j &&& orBits (fun x => andL (gD D j) (rowTerms d i j x)) (rowL d (i-15)) (gD D i) = _
    rw [orBits_factor _ _ (fun _ => by simp [rowTerms]), landSelf]

structure Op (d : CData) where
  original : Nat × Nat × Nat
  exec : List Nat → Option (List Nat)
  valid : ∀ D E, exec D = some E → stepOp d D original = E

def arc (d : CData) (i j : Nat) (bs : List (Nat × Nat))
    (h : arcAllowed i j) (ht : bins d i j = bs) : Op d :=
  ⟨(0,i,j), fun D => some (D.set j (gD D j &&& join (gD D i) bs)), by
    intro D E he
    simp only [Option.some.injEq] at he
    rw [← he]
    simp only [stepOp, arc_formula d D i j h, ht]⟩

def pair (d : CData) (row : Bool) (i j A U : Nat)
    (h : pairAllowed row i j) (ht : pairMask d row i j A = U) : Op d :=
  ⟨(if row then 2 else 1,i,j),
    fun D => if gD D i == A then some (D.set j (gD D j &&& U)) else none, by
    intro D E he
    split at he
    next hs =>
      simp only [beq_iff_eq] at hs
      simp only [Option.some.injEq] at he
      have hm := pair_formula d D row i j h
      rw [hs, ht] at hm
      rw [← he]
      cases row <;> simpa [stepOp] using congrArg (D.set j) hm
    next => contradiction⟩

def ops (d : CData) : List (Op d) → List Nat → Option (List Nat)
  | [], D => some D
  | s :: ss, D =>
    match s.exec D with
    | none => none
    | some E => ops d ss E

theorem ops_sound (d : CData) (ss : List (Op d)) (D E : List Nat) :
    ops d ss D = some E → applyOps d D (ss.map Op.original) = E := by
  induction ss generalizing D with
  | nil => simp [ops, applyOps]
  | cons s ss ih =>
    intro h
    cases h1 : s.exec D with
    | none => simp [ops,h1] at h
    | some S =>
      simp only [ops,h1] at h
      simpa only [List.map_cons,applyOps,List.foldl_cons,s.valid D S h1] using ih S h

inductive Tree (d : CData) where
  | e (ss : List (Op d)) (i : Nat)
  | s (ss : List (Op d)) (i sel : Nat) (l r : Tree d)
  | h (ss : List (Op d)) (k : Nat)

def erase {d : CData} : Tree d → Pf
  | .e ss i => .e (ss.map Op.original) i
  | .s ss i sel l r => .s (ss.map Op.original) i sel (erase l) (erase r)
  | .h ss k => .h (ss.map Op.original) k

def check (d : CData) (ents : List (List Nat)) (cur : Nat) :
    Tree d → List Nat → Bool
  | .e ss i, D =>
    match ops d ss D with
    | none => false
    | some E => decide (i < 29) && gD E i == 0
  | .s ss i sel l r, D =>
    match ops d ss D with
    | none => false
    | some E => decide (i < 29) &&
        check d ents cur l (E.set i sel) &&
        check d ents cur r (E.set i (gD E i ^^^ sel))
  | .h ss k, D =>
    match ops d ss D with
    | none => false
    | some E => decide (cur < k) && decide (k < ents.length) &&
        decide ((ents.getD k []).length = 29) && subD E (ents.getD k [])

theorem sound (d : CData) (ents : List (List Nat)) (cur : Nat) (p : Tree d)
    (D : List Nat) (h : check d ents cur p D = true) : run d ents cur D (erase p) = true := by
  induction p generalizing D with
  | e ss i =>
    cases ho : ops d ss D with
    | none => simp [check, ho] at h
    | some E => simpa only [check, ho, erase, run, ops_sound d ss D E ho] using h
  | h ss k =>
    cases ho : ops d ss D with
    | none => simp [check, ho] at h
    | some E => simpa only [check, ho, erase, run, ops_sound d ss D E ho] using h
  | s ss i sel l r ihL ihR =>
    cases ho : ops d ss D with
    | none => simp [check, ho] at h
    | some E =>
      simp only [check, ho, Bool.and_eq_true] at h
      obtain ⟨⟨hi,hl⟩,hr⟩ := h
      simp only [erase, run, ops_sound d ss D E ho, hi, Bool.true_and, ihL _ hl, ihR _ hr]

#print axioms sound
#print axioms arc
#print axioms pair
end Binary73.TypeBC.Replay.Prepared
