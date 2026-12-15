import Binary73.TypeBC.RowMem














namespace Binary73.TypeBC.Replay
open Model Refine Vec VecProof Rows RowTab RowMem




def maskOf (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: L => (if f x then 1 else 0) + 2 * maskOf f L

theorem testBit_maskOf (f : Nat → Bool) : ∀ (L : List Nat) (c : Nat), c < L.length →
    (maskOf f L).testBit c = f (L.getD c 0)
  | [], c, h => absurd h (by simp)
  | x :: L, 0, _ => by
    simp only [maskOf, List.getD_cons_zero, Nat.testBit_zero]
    cases f x <;> simp <;> omega
  | x :: L, c+1, h => by
    simp only [maskOf, List.getD_cons_succ, Nat.testBit_succ]
    have : ((if f x = true then 1 else 0) + 2 * maskOf f L) / 2 = maskOf f L := by
      cases f x <;> simp <;> omega
    rw [this]
    exact testBit_maskOf f L c (by simp at h; omega)

theorem ne_zero_of_testBit {n c : Nat} (h : n.testBit c = true) : n ≠ 0 := by
  rintro rfl; simp at h


def orSel (Di : Nat) : List Nat → List Nat → Nat
  | s :: ss, d :: ds => (if Di &&& s != 0 then d else 0) ||| orSel Di ss ds
  | _, _ => 0

theorem orSel_bit (Di : Nat) : ∀ (src dst : List Nat) (a c r : Nat), a < src.length → a < dst.length →
    Di.testBit c = true → (src.getD a 0).testBit c = true → (dst.getD a 0).testBit r = true →
    (orSel Di src dst).testBit r = true
  | [], _, _, _, _, h, _, _, _, _ => absurd h (by simp)
  | _ :: _, [], _, _, _, _, h, _, _, _ => absurd h (by simp)
  | s :: ss, d :: ds, 0, c, r, _, _, hc, hs, hd => by
    simp only [List.getD_cons_zero] at hs hd
    have : Di &&& s ≠ 0 := ne_zero_of_testBit (c := c) (by rw [Nat.testBit_and, hc, hs]; rfl)
    simp only [orSel, Nat.testBit_or]
    simp [this, hd]
  | s :: ss, d :: ds, a+1, c, r, h1, h2, hc, hs, hd => by
    simp only [List.getD_cons_succ] at hs hd
    simp only [orSel, Nat.testBit_or]
    rw [orSel_bit Di ss ds a c r (by simp at h1; omega) (by simp at h2; omega) hc hs hd]
    simp


def orBits (f : Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | x :: L, B => (if B % 2 = 1 then f x else 0) ||| orBits f L (B / 2)

theorem orBits_bit (f : Nat → Nat) : ∀ (L : List Nat) (B r y : Nat), r < L.length → B.testBit r = true →
    (f (L.getD r 0)).testBit y = true → (orBits f L B).testBit y = true
  | [], _, _, _, h, _, _ => absurd h (by simp)
  | x :: L, B, 0, y, _, hb, hf => by
    simp only [List.getD_cons_zero] at hf
    simp only [Nat.testBit_zero] at hb
    have : B % 2 = 1 := by simpa using hb
    simp [orBits, Nat.testBit_or, this, hf]
  | x :: L, B, r+1, y, h, hb, hf => by
    simp only [List.getD_cons_succ] at hf
    rw [Nat.testBit_succ] at hb
    simp only [orBits, Nat.testBit_or]
    rw [orBits_bit f L (B / 2) r y (by simp at h; omega) hb hf]
    simp


def andL (start : Nat) (L : List Nat) : Nat := L.foldl (· &&& ·) start

theorem andL_bit : ∀ (L : List Nat) (start y : Nat), start.testBit y = true →
    (∀ x ∈ L, x.testBit y = true) → (andL start L).testBit y = true
  | [], _, _, h, _ => h
  | x :: L, s, y, hs, h => by
    simp only [andL, List.foldl_cons]
    apply andL_bit L (s &&& x) y _ (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [Nat.testBit_and, hs, h x (List.mem_cons_self ..)]; rfl



structure CData where
  zs : List Nat
  cols : List (List Nat)
  rows : List (List Nat)
  arcC : List (List (List Nat))
  arcR : List (List (List Nat))


def dig (key i : Nat) : Nat := key / 8 ^ (14 - i) % 8

def colL (d : CData) (i : Nat) : List Nat := d.cols.getD i []
def rowL (d : CData) (k : Nat) : List Nat := d.rows.getD k []
def zOf (d : CData) (k : Nat) : Nat := d.zs.getD k 0
def aC (d : CData) (i k : Nat) : List Nat := (d.arcC.getD i []).getD k []
def aR (d : CData) (k i : Nat) : List Nat := (d.arcR.getD k []).getD i []


def ArcOK (d : CData) : Prop :=
  (∀ i < 15, ∀ k < 14, aC d i k = (List.range 8).map (fun a => maskOf (fun P => tval P (zOf d k) == a) (colL d i))) ∧
  (∀ k < 14, ∀ i < 15, aR d k i = (List.range 8).map (fun a => maskOf (fun key => dig key i == a) (rowL d k)))



def gD (D : List Nat) (v : Nat) : Nat := D.getD v 0

def arcOp (d : CData) (D : List Nat) (i j : Nat) : Nat :=
  if i < 15 ∧ 15 ≤ j ∧ j < 29 then gD D j &&& orSel (gD D i) (aC d i (j - 15)) (aR d (j - 15) i)
  else if 15 ≤ i ∧ i < 29 ∧ j < 15 then gD D j &&& orSel (gD D i) (aR d (i - 15) j) (aC d j (i - 15))
  else gD D j


def allowM (d : CData) (l k1 k2 v : Nat) : Nat :=
  orSel 1 [] [] ||| ((List.range 8).map (fun b =>
    if (aC d l k1).getD v 0 &&& (aC d l k2).getD b 0 != 0 then (aR d k2 l).getD b 0 else 0)).foldl (· ||| ·) 0

def rowPairOp (d : CData) (D : List Nat) (i j : Nat) : Nat :=
  if 15 ≤ i ∧ i < 29 ∧ 15 ≤ j ∧ j < 29 ∧ i ≠ j then
    gD D j &&& orBits (fun key => andL (gD D j) ((List.range 15).map (fun l => allowM d l (i - 15) (j - 15) (dig key l))))
      (rowL d (i - 15)) (gD D (i - 15 + 15))
  else gD D j


def fwdM (d : CData) (k i j x : Nat) : Nat :=
  ((List.range 8).map (fun y =>
    if (aR d k i).getD x 0 &&& (aR d k j).getD y 0 != 0 then (aC d j k).getD y 0 else 0)).foldl (· ||| ·) 0

def pairOp (d : CData) (D : List Nat) (i j : Nat) : Nat :=
  if i < 15 ∧ j < 15 ∧ i ≠ j then
    gD D j &&& orBits (fun P => andL (gD D j) ((List.range 14).map (fun k => fwdM d k i j (tval P (zOf d k)))))
      (colL d i) (gD D i)
  else gD D j

def stepOp (d : CData) (D : List Nat) : Nat × Nat × Nat → List Nat
  | (0, i, j) => D.set j (arcOp d D i j)
  | (1, i, j) => D.set j (pairOp d D i j)
  | (2, i, j) => D.set j (rowPairOp d D i j)
  | _ => D

def applyOps (d : CData) (D : List Nat) (ops : List (Nat × Nat × Nat)) : List Nat := ops.foldl (stepOp d) D


inductive Pf where
  | e (ops : List (Nat × Nat × Nat)) (i : Nat)
  | s (ops : List (Nat × Nat × Nat)) (i sel : Nat) (l r : Pf)
  | h (ops : List (Nat × Nat × Nat)) (k : Nat)


def subD (D E : List Nat) : Bool := (List.range 29).all (fun v => gD D v &&& gD E v == gD D v)

def run (d : CData) (ents : List (List Nat)) (cur : Nat) : List Nat → Pf → Bool
  | D, .e ops i => decide (i < 29) && gD (applyOps d D ops) i == 0
  | D, .s ops i sel l r =>
    let D' := applyOps d D ops
    decide (i < 29) && run d ents cur (D'.set i sel) l && run d ents cur (D'.set i (gD D' i ^^^ sel)) r
  | D, .h ops k => decide (cur < k) && decide (k < ents.length) && decide ((ents.getD k []).length = 29) &&
      subD (applyOps d D ops) (ents.getD k [])



def colP (P : Nat → Nat) (i : Nat) : Nat := P (i+1) % 65536
def rowKey (P : Nat → Nat) (z : Nat) : Nat := keyL ((List.range 15).map (fun j => tval (P (j+1)) z))


def Inv (d : CData) (P : Nat → Nat) (D : List Nat) : Prop :=
  D.length = 29 ∧
  (∀ i < 15, ∃ c, c < (colL d i).length ∧ (colL d i).getD c 0 = colP P i ∧ (gD D i).testBit c = true) ∧
  (∀ k < 14, ∃ r, r < (rowL d k).length ∧ (rowL d k).getD r 0 = rowKey P (zOf d k) ∧
    (gD D (15 + k)).testBit r = true)

end Binary73.TypeBC.Replay
