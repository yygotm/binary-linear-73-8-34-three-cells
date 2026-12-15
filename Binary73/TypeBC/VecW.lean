import Binary73.TypeBC.Vec









namespace Binary73.TypeBC.VecW
open Model Refine Vec

def P16 : Nat := 4096 ^ 16

def chkU (S A Mk : Nat) : Bool := Nat.beq (Nat.land (Nat.add S A) Mk) 0
def chkL (S A Mk : Nat) : Bool := Nat.beq (Nat.land (Nat.add S A) Mk) Mk

def pruneW (K : Case) (z i S r : Nat) : Bool :=
  and (chkU ((S % P16)) (rep 16 (2047 - K.ub)) (M 16)) <|
  and (chkL ((S % P16)) (rep 16 (2048 - (34 - r))) (M 16)) <|
  and (feas K i r) <|
  and (chkU (blk S (off i) (len i)) (CU K i r) (M (len i))) <|
  and (chkL (blk S (off i) (len i)) (CL i r) (M (len i)))
    (Nat.beq (Nat.land (blk S (off i) (len i)) (rep (len i) 3)) (CT K z i r))

def finW (K : Case) (z S : Nat) : Bool :=
  and (chkU ((S % P16)) (rep 16 (2047 - K.ub)) (M 16)) <|
  and (chkL ((S % P16)) (rep 16 (2048 - 34)) (M 16))
    (Nat.beq (Nat.land ((S % P16)) (rep 16 3)) (pkL ((List.range 16).map (fun u => 2 * K.q u z))))

def upd (K : Case) (i S v : Nat) : Nat :=
  Nat.add (Nat.add S (Nat.mul v (D0 i))) (Nat.mul (Nat.sub (K.m (i+1)) v) (D1 i))

def kidsW (K : Case) (z i : Nat) (go : Nat → Nat → Nat) (S r path : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => Nat.lor
      (cond (pruneW K z i (upd K i S v) r) (go (upd K i S v) (Nat.lor path (Nat.pow 2 (17 * i + v)))) 0)
      (kidsW K z i go S r path vs)

def dfsW (K : Case) (z : Nat) : Nat → List (List Nat) → Nat → Nat → Nat → Nat
  | _, [], S, _, path => cond (finW K z S) path 0
  | i, d :: ds, S, rest, path =>
    kidsW K z i (fun S' p => dfsW K z (i+1) ds S' (Nat.sub rest (K.m (i+1))) p) S (Nat.sub rest (K.m (i+1))) path d

end Binary73.TypeBC.VecW
