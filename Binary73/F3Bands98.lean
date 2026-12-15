import Binary73.F3Test98

namespace Binary73.F3T0

set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

def piece (r : Fin 20) (bs ds : List (Fin 32)) : Bool :=
  bs.all fun b => ds.all fun d => checkAt r b d

def quarter (j : Fin 8) : List (Fin 32) :=
  (List.finRange 32).filter fun b => decide (b.val / 4 = j.val)

def bandOK (r : Fin 20) (j : Fin 8) : Bool := piece r (quarter j) (List.finRange 32)

def ByRow (r : Fin 20) : Prop := ∀ b d, checkAt r b d = true

theorem piece_at {r : Fin 20} {bs ds : List (Fin 32)} (pass : piece r bs ds = true)
    {b d : Fin 32} (hb : b ∈ bs) (hd : d ∈ ds) : checkAt r b d = true :=
  List.all_eq_true.mp (List.all_eq_true.mp pass b hb) d hd

theorem quarters (b : Fin 32) : b ∈ quarter ⟨b.val / 4,by omega⟩ :=
  List.mem_filter.mpr ⟨List.mem_finRange b,decide_eq_true rfl⟩

theorem combine {r : Fin 20}
    (h0 : bandOK r 0 = true)
    (h1 : bandOK r 1 = true)
    (h2 : bandOK r 2 = true)
    (h3 : bandOK r 3 = true)
    (h4 : bandOK r 4 = true)
    (h5 : bandOK r 5 = true)
    (h6 : bandOK r 6 = true)
    (h7 : bandOK r 7 = true) : ByRow r := by
  have each (j : Fin 8) : bandOK r j = true := by
    have h := List.mem_finRange j
    have all8 : List.finRange 8 = [0,1,2,3,4,5,6,7] := by decide
    rw [all8] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  intro b d
  exact piece_at (bs := quarter ⟨b.val/4, by omega⟩) (ds := List.finRange 32)
    (each ⟨b.val/4, by omega⟩) (quarters b) (List.mem_finRange d)


#check piece_at
#check quarters
#check combine
#print axioms piece_at
#print axioms quarters
#print axioms combine

end Binary73.F3T0
