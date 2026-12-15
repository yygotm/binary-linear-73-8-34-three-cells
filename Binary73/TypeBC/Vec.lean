import Binary73.TypeBC.Refine













namespace Binary73.TypeBC.Vec
open Model Refine


def pk : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, h => h 0 + 4096 * pk n (fun i => h (i+1))


def pkL : List Nat → Nat
  | [] => 0
  | a :: l => a + 4096 * pkL l


def flds : List (List Nat) := (List.range 16).map (fun u => [u]) ++ cons.flatten

def NF : Nat := 276

def lift (h : Nat → Nat) (f : Nat) : Nat := ((flds.getD f []).map h).sum


def vecOf (h : Nat → Nat) : List Nat := flds.map (fun U => (U.map h).sum)


def off (i : Nat) : Nat := 16 + ((cons.take i).map List.length).sum
def len (i : Nat) : Nat := (cons.getD i []).length

def D0 (i : Nat) : Nat := pkL (vecOf (fun u => if dotp (i+1) u = 0 then 1 else 0))
def D1 (i : Nat) : Nat := pkL (vecOf (fun u => if dotp (i+1) u = 0 then 0 else 1))


def rep (n c : Nat) : Nat := pkL (List.replicate n c)

def M (n : Nat) : Nat := rep n 2048
def blk (S a b : Nat) : Nat := S / 4096 ^ a % 4096 ^ b

def hiU (K : Case) (r : Nat) (U : List Nat) : Nat := K.ub * U.length - U.length / 2 * r
def loU (r : Nat) (U : List Nat) : Nat := 34 * U.length - U.length / 2 * r
def tgU (K : Case) (z r : Nat) (U : List Nat) : Nat :=
  ((U.map (fun u => 2 * K.q u z)).sum + 3 * (U.length / 2 * r)) % 4

def CU (K : Case) (i r : Nat) : Nat := pkL ((cons.getD i []).map (fun U => 2047 - hiU K r U))
def CL (i r : Nat) : Nat := pkL ((cons.getD i []).map (fun U => 2048 - loU r U))
def CT (K : Case) (z i r : Nat) : Nat := pkL ((cons.getD i []).map (fun U => tgU K z r U))
def feas (K : Case) (i r : Nat) : Bool :=
  (cons.getD i []).all (fun U => decide (U.length / 2 * r ≤ K.ub * U.length))

def pruneV (K : Case) (z i S r : Nat) : Bool :=
  (((S % 4096 ^ 16 + rep 16 (2047 - K.ub)) &&& M 16) == 0) &&
  (((S % 4096 ^ 16 + rep 16 (2048 - (34 - r))) &&& M 16) == M 16) &&
  feas K i r &&
  (((blk S (off i) (len i) + CU K i r) &&& M (len i)) == 0) &&
  (((blk S (off i) (len i) + CL i r) &&& M (len i)) == M (len i)) &&
  ((blk S (off i) (len i) &&& rep (len i) 3) == CT K z i r)

def finV (K : Case) (z S : Nat) : Bool :=
  (((S % 4096 ^ 16 + rep 16 (2047 - K.ub)) &&& M 16) == 0) &&
  (((S % 4096 ^ 16 + rep 16 (2048 - 34)) &&& M 16) == M 16) &&
  ((S % 4096 ^ 16 &&& rep 16 3) == pkL ((List.range 16).map (fun u => 2 * K.q u z)))

def dfsV (K : Case) (z : Nat) : Nat → List (List Nat) → Nat → Nat → List (List Nat)
  | _, [], S, _ => if finV K z S then [[]] else []
  | i, d :: ds, S, rest =>
    d.flatMap (fun v =>
      if pruneV K z i (S + v * D0 i + (K.m (i+1) - v) * D1 i) (rest - K.m (i+1)) then
        (dfsV K z (i+1) ds (S + v * D0 i + (K.m (i+1) - v) * D1 i) (rest - K.m (i+1))).map (v :: ·)
      else [])

end Binary73.TypeBC.Vec
