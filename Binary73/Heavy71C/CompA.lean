import Binary73.Heavy71C.Comp38b







namespace Binary73.Heavy71C

set_option maxHeartbeats 0
set_option maxRecDepth 100000


def cA (m0 m1 : ℕ) (al : Bool) (w : ℕ) : ℕ := ones m0 w + fl al (cnt m1) (ones m1 w)


def charsA : List (Bool × ℕ × ℕ) :=
  [(false, 1, 1), (false, 2, 1), (false, 4, 1), (false, 8, 1), (true, 0, 1), (false, 3, 2),
   (false, 5, 2), (false, 6, 2), (false, 9, 2), (false, 10, 2), (false, 12, 2), (true, 1, 2),
   (true, 2, 2), (true, 4, 2), (true, 8, 2), (false, 7, 3), (false, 11, 3), (false, 13, 3),
   (false, 14, 3), (true, 3, 3), (true, 5, 3), (true, 6, 3), (true, 9, 3), (true, 10, 3),
   (true, 12, 3), (false, 15, 4), (true, 7, 4), (true, 11, 4), (true, 13, 4), (true, 14, 4),
   (true, 15, 5)]

theorem charsA_ok : charsA.all (fun c => cA 278 1 c.1 c.2.1 == c.2.2) = true := by decide +kernel

def singA (m : ℕ) : Bool :=
  (List.range 15).all fun i =>
    decide (cnt m + 1 ≤ 2 * ones m (i + 1) + 2 * ones 278 (i + 1)) &&
    decide (2 * ones m (i + 1) + 1 ≤ cnt m + 2 * ones 278 (i + 1))

def L2 : List ℕ :=
  [384, 576, 1056, 2064, 4104, 8196, 16386, 32769]

def chkA (m : ℕ) : Bool := !(singA m && (cnt m == 2 || cnt m == 4)) || L2.contains m

def pairA (m0 n0 m1 n1 : ℕ) : Bool :=
  charsA.all fun c =>
    decide (n0 + n1 + 2 ≤ 2 * (ones m0 c.2.1 + fl c.1 n1 (ones m1 c.2.1)) + 2 * c.2.2) &&
    decide (2 * (ones m0 c.2.1 + fl c.1 n1 (ones m1 c.2.1)) + 2 ≤ n0 + n1 + 2 * c.2.2)

theorem L2_cnt : L2.all (fun m => cnt m == 2) = true := by decide +kernel

theorem pairA_none : L2.all (fun a => L2.all (fun b => !pairA a 2 b 2)) = true := by decide +kernel

def chkAChunk (k : ℕ) : Bool := (List.range 1024).all (fun lo => chkA (k * 1024 + lo))

private theorem chkAChunk_0 : chkAChunk 0 = true := by decide +kernel
private theorem chkAChunk_1 : chkAChunk 1 = true := by decide +kernel
private theorem chkAChunk_2 : chkAChunk 2 = true := by decide +kernel
private theorem chkAChunk_3 : chkAChunk 3 = true := by decide +kernel
private theorem chkAChunk_4 : chkAChunk 4 = true := by decide +kernel
private theorem chkAChunk_5 : chkAChunk 5 = true := by decide +kernel
private theorem chkAChunk_6 : chkAChunk 6 = true := by decide +kernel
private theorem chkAChunk_7 : chkAChunk 7 = true := by decide +kernel
private theorem chkAChunk_8 : chkAChunk 8 = true := by decide +kernel
private theorem chkAChunk_9 : chkAChunk 9 = true := by decide +kernel
private theorem chkAChunk_10 : chkAChunk 10 = true := by decide +kernel
private theorem chkAChunk_11 : chkAChunk 11 = true := by decide +kernel
private theorem chkAChunk_12 : chkAChunk 12 = true := by decide +kernel
private theorem chkAChunk_13 : chkAChunk 13 = true := by decide +kernel
private theorem chkAChunk_14 : chkAChunk 14 = true := by decide +kernel
private theorem chkAChunk_15 : chkAChunk 15 = true := by decide +kernel
private theorem chkAChunk_16 : chkAChunk 16 = true := by decide +kernel
private theorem chkAChunk_17 : chkAChunk 17 = true := by decide +kernel
private theorem chkAChunk_18 : chkAChunk 18 = true := by decide +kernel
private theorem chkAChunk_19 : chkAChunk 19 = true := by decide +kernel
private theorem chkAChunk_20 : chkAChunk 20 = true := by decide +kernel
private theorem chkAChunk_21 : chkAChunk 21 = true := by decide +kernel
private theorem chkAChunk_22 : chkAChunk 22 = true := by decide +kernel
private theorem chkAChunk_23 : chkAChunk 23 = true := by decide +kernel
private theorem chkAChunk_24 : chkAChunk 24 = true := by decide +kernel
private theorem chkAChunk_25 : chkAChunk 25 = true := by decide +kernel
private theorem chkAChunk_26 : chkAChunk 26 = true := by decide +kernel
private theorem chkAChunk_27 : chkAChunk 27 = true := by decide +kernel
private theorem chkAChunk_28 : chkAChunk 28 = true := by decide +kernel
private theorem chkAChunk_29 : chkAChunk 29 = true := by decide +kernel
private theorem chkAChunk_30 : chkAChunk 30 = true := by decide +kernel
private theorem chkAChunk_31 : chkAChunk 31 = true := by decide +kernel
private theorem chkAChunk_32 : chkAChunk 32 = true := by decide +kernel
private theorem chkAChunk_33 : chkAChunk 33 = true := by decide +kernel
private theorem chkAChunk_34 : chkAChunk 34 = true := by decide +kernel
private theorem chkAChunk_35 : chkAChunk 35 = true := by decide +kernel
private theorem chkAChunk_36 : chkAChunk 36 = true := by decide +kernel
private theorem chkAChunk_37 : chkAChunk 37 = true := by decide +kernel
private theorem chkAChunk_38 : chkAChunk 38 = true := by decide +kernel
private theorem chkAChunk_39 : chkAChunk 39 = true := by decide +kernel
private theorem chkAChunk_40 : chkAChunk 40 = true := by decide +kernel
private theorem chkAChunk_41 : chkAChunk 41 = true := by decide +kernel
private theorem chkAChunk_42 : chkAChunk 42 = true := by decide +kernel
private theorem chkAChunk_43 : chkAChunk 43 = true := by decide +kernel
private theorem chkAChunk_44 : chkAChunk 44 = true := by decide +kernel
private theorem chkAChunk_45 : chkAChunk 45 = true := by decide +kernel
private theorem chkAChunk_46 : chkAChunk 46 = true := by decide +kernel
private theorem chkAChunk_47 : chkAChunk 47 = true := by decide +kernel
private theorem chkAChunk_48 : chkAChunk 48 = true := by decide +kernel
private theorem chkAChunk_49 : chkAChunk 49 = true := by decide +kernel
private theorem chkAChunk_50 : chkAChunk 50 = true := by decide +kernel
private theorem chkAChunk_51 : chkAChunk 51 = true := by decide +kernel
private theorem chkAChunk_52 : chkAChunk 52 = true := by decide +kernel
private theorem chkAChunk_53 : chkAChunk 53 = true := by decide +kernel
private theorem chkAChunk_54 : chkAChunk 54 = true := by decide +kernel
private theorem chkAChunk_55 : chkAChunk 55 = true := by decide +kernel
private theorem chkAChunk_56 : chkAChunk 56 = true := by decide +kernel
private theorem chkAChunk_57 : chkAChunk 57 = true := by decide +kernel
private theorem chkAChunk_58 : chkAChunk 58 = true := by decide +kernel
private theorem chkAChunk_59 : chkAChunk 59 = true := by decide +kernel
private theorem chkAChunk_60 : chkAChunk 60 = true := by decide +kernel
private theorem chkAChunk_61 : chkAChunk 61 = true := by decide +kernel
private theorem chkAChunk_62 : chkAChunk 62 = true := by decide +kernel
private theorem chkAChunk_63 : chkAChunk 63 = true := by decide +kernel

theorem chkA_all (m : ℕ) (hm : m < 65536) : chkA m = true := by
  have h : chkAChunk (m / 1024) = true := by
    have hk : m / 1024 < 64 := by omega
    interval_cases (m / 1024)
    · exact chkAChunk_0
    · exact chkAChunk_1
    · exact chkAChunk_2
    · exact chkAChunk_3
    · exact chkAChunk_4
    · exact chkAChunk_5
    · exact chkAChunk_6
    · exact chkAChunk_7
    · exact chkAChunk_8
    · exact chkAChunk_9
    · exact chkAChunk_10
    · exact chkAChunk_11
    · exact chkAChunk_12
    · exact chkAChunk_13
    · exact chkAChunk_14
    · exact chkAChunk_15
    · exact chkAChunk_16
    · exact chkAChunk_17
    · exact chkAChunk_18
    · exact chkAChunk_19
    · exact chkAChunk_20
    · exact chkAChunk_21
    · exact chkAChunk_22
    · exact chkAChunk_23
    · exact chkAChunk_24
    · exact chkAChunk_25
    · exact chkAChunk_26
    · exact chkAChunk_27
    · exact chkAChunk_28
    · exact chkAChunk_29
    · exact chkAChunk_30
    · exact chkAChunk_31
    · exact chkAChunk_32
    · exact chkAChunk_33
    · exact chkAChunk_34
    · exact chkAChunk_35
    · exact chkAChunk_36
    · exact chkAChunk_37
    · exact chkAChunk_38
    · exact chkAChunk_39
    · exact chkAChunk_40
    · exact chkAChunk_41
    · exact chkAChunk_42
    · exact chkAChunk_43
    · exact chkAChunk_44
    · exact chkAChunk_45
    · exact chkAChunk_46
    · exact chkAChunk_47
    · exact chkAChunk_48
    · exact chkAChunk_49
    · exact chkAChunk_50
    · exact chkAChunk_51
    · exact chkAChunk_52
    · exact chkAChunk_53
    · exact chkAChunk_54
    · exact chkAChunk_55
    · exact chkAChunk_56
    · exact chkAChunk_57
    · exact chkAChunk_58
    · exact chkAChunk_59
    · exact chkAChunk_60
    · exact chkAChunk_61
    · exact chkAChunk_62
    · exact chkAChunk_63
  unfold chkAChunk at h
  rw [List.all_eq_true] at h
  have := h (m % 1024) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rwa [Nat.div_add_mod' m 1024] at this

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.chkA_all
#print axioms Binary73.Heavy71C.pairA_none
