import Binary73.TypeBC.Data.C2.HeavyDelivery.PreparedReplay

namespace Binary73.TypeBC.Replay.Prepared.Exact

def withArcLists (d : CData) (i j : Nat) (ss ds : List Nat)
    (h : (i < 15 ∧ 15 ≤ j ∧ j < 29 ∧ aC d i (j-15) = ss ∧ aR d (j-15) i = ds) ∨
      (¬ (i < 15 ∧ 15 ≤ j ∧ j < 29) ∧ 15 ≤ i ∧ i < 29 ∧ j < 15 ∧
        aR d (i-15) j = ss ∧ aC d j (i-15) = ds)) : Op d :=
  ⟨(0,i,j), fun D => some (D.set j (gD D j &&& orSel (gD D i) ss ds)), by
    intro D E he
    rw [← Option.some.inj he]
    rcases h with ⟨hi,hj,hj',hs,hd⟩ | ⟨hn,hi,hi',hj,hs,hd⟩
    · have hpos : i < 15 ∧ 15 ≤ j ∧ j < 29 := ⟨hi,hj,hj'⟩
      simp only [stepOp, arcOp, ite_eq_left hpos, hs, hd]
    · have hpos : 15 ≤ i ∧ i < 29 ∧ j < 15 := ⟨hi,hi',hj⟩
      simp only [stepOp, arcOp, ite_eq_right hn, ite_eq_left hpos, hs, hd]⟩

def pairValue (d : CData) (row : Bool) (i j A B : Nat) : Nat :=
  if row then
    B &&& orBits (fun key => andL B (rowTerms d i j key)) (rowL d (i-15)) A
  else
    B &&& orBits (fun P => andL B (colTerms d i j P)) (colL d i) A

theorem pairValue_eq (d : CData) (row : Bool) (i j : Nat) (D : List Nat)
    (h : pairAllowed row i j) (hi : row = true → i-15+15 = i) :
    (if row then rowPairOp d D i j else pairOp d D i j) =
      pairValue d row i j (gD D i) (gD D j) := by
  cases row with
  | false =>
    change i < 15 ∧ j < 15 ∧ i ≠ j at h
    simp only [Bool.false_eq_true, ite_false, pairOp, ite_eq_left h, pairValue]
    rfl
  | true =>
    change 15 ≤ i ∧ i < 29 ∧ 15 ≤ j ∧ j < 29 ∧ i ≠ j at h
    simp only [ite_true, rowPairOp, ite_eq_left h, hi rfl, pairValue]
    rfl

def withPairValue (d : CData) (row : Bool) (i j A B U : Nat)
    (h : pairAllowed row i j) (hi : row = true → i-15+15 = i)
    (hv : pairValue d row i j A B = U) : Op d :=
  ⟨(if row then 2 else 1,i,j),
    fun D => if gD D i = A ∧ gD D j = B then some (D.set j U) else none, by
    intro D E he
    split at he
    next hs =>
      have heq := pairValue_eq d row i j D h hi
      rw [hs.1, hs.2, hv] at heq
      rw [← Option.some.inj he]
      cases row with
      | false => exact congrArg (D.set j) heq
      | true => exact congrArg (D.set j) heq
    next => contradiction⟩

#print axioms withArcLists
#print axioms pairValue_eq
#print axioms withPairValue
end Binary73.TypeBC.Replay.Prepared.Exact
