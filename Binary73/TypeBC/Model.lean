import Binary73.Types











namespace Binary73.TypeBC.Model


def par4 (a : Nat) : Nat := (a % 2 + a / 2 % 2 + a / 4 % 2 + a / 8 % 2) % 2

def dotp (a b : Nat) : Nat := par4 (a &&& b)

theorem dotp_lt (a b : Nat) : dotp a b < 2 := by unfold dotp par4; omega


def count16 (f : Nat → Bool) : Nat := ((List.range 16).filter f).length


def card (P : Nat) : Nat := count16 (fun p => P.testBit p)

def outer (e z : Nat) : Nat := count16 (fun p => dotp p e == 1 && dotp p z == 1)

def cnt (P l u z : Nat) : Nat := count16 (fun p => P.testBit p && (dotp l u + dotp p z) % 2 == 1)

def tval (P z : Nat) : Nat := count16 (fun p => P.testBit p && dotp p z == 1)


def lams : List Nat := List.range 15

structure Case where
  m : Nat → Nat
  q : Nat → Nat → Nat
  e : Nat
  ub : Nat


def weight (K : Case) (P : Nat → Nat) (u z : Nat) : Nat :=
  outer K.e z + (lams.map (fun i => cnt (P (i+1)) (i+1) u z)).sum


def Valid (K : Case) (P : Nat → Nat) : Prop :=
  (∀ i < 15, card (P (i+1)) = K.m (i+1)) ∧
  ∀ u < 16, ∀ z < 16, ¬(u = 0 ∧ z = 0) →
    34 ≤ weight K P u z ∧ weight K P u z ≤ K.ub ∧ weight K P u z % 4 = 2 * K.q u z



def bit (z k : Nat) : Nat := z / 2^k % 2
def qQ (z : Nat) : Nat := (bit z 0 + bit z 0 * bit z 1 + bit z 1) % 2

def mC (l : Nat) : Nat := 3 + ([1,2,4,8,15].map (fun u => dotp l u)).sum / 2
def qC (u z : Nat) : Nat := ((if u ∈ [0,1,2,4,8,15] then 0 else 1) + qQ z) % 2

def mB (l : Nat) : Nat := 3 + (dotp l 1 + dotp l 2 + dotp l 3 + 2 * dotp l 4) / 2
def qUB (u : Nat) : Nat := if u ∈ [0,1,2,3] then 0 else 1
def qB (u z : Nat) : Nat := (qUB u + qQ z + bit z 3 * bit u 0) % 2
def qB0 (u z : Nat) : Nat := (qUB u + qQ z + bit z 2 * bit z 3) % 2

def caseC (e ub : Nat) : Case := ⟨mC, qC, e, ub⟩
def caseB (e ub : Nat) : Case := ⟨mB, qB, e, ub⟩
def caseB0 (e ub : Nat) : Case := ⟨mB, qB0, e, ub⟩

end Binary73.TypeBC.Model
