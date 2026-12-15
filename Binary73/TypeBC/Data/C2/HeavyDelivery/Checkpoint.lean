import Binary73.TypeBC.Data.C2.Ents

namespace Binary73.TypeBC.Replay
theorem checkpoint {d : CData} {ents : List (List Nat)} {cur i sel : Nat}
    {ops : List (Nat × Nat × Nat)} {D E : List Nat} {l r : Pf}
    (hi : i < 29) (hE : applyOps d D ops = E)
    (hL : run d ents cur (E.set i sel) l = true)
    (hR : run d ents cur (E.set i (gD E i ^^^ sel)) r = true) :
    run d ents cur D (.s ops i sel l r) = true := by
  simp only [run, hE, hi, decide_true, Bool.true_and, hL, hR]
end Binary73.TypeBC.Replay
