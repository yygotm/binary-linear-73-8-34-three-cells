import Mathlib.Tactic










namespace Binary73.Heavy71C

set_option maxHeartbeats 0
set_option maxRecDepth 100000


def par4 (n : ℕ) : Bool :=
  (n.testBit 0 ^^ n.testBit 1) ^^ (n.testBit 2 ^^ n.testBit 3)


def ones (m y : ℕ) : ℕ := (List.range 16).countP (fun x => m.testBit x && par4 (x &&& y))


def cnt (m : ℕ) : ℕ := (List.range 16).countP (fun x => m.testBit x)


def R0m : ℕ := 65504


def r (y : ℕ) : ℕ := ones R0m y


def singleB (m : ℕ) : Bool :=
  (List.range 15).all (fun i => ones m (i + 1) ≤ r (i + 1) && 9 ≤ r (i + 1) + ones m (i + 1))


def r5 : List ℕ := [5, 6, 7, 13, 14, 15]


def sigmaB (m : ℕ) : Bool := r5.all (fun y => ones m y == 5)


def LstarM : List ℕ :=
  [4606, 8958, 17662, 35070, 30478, 47886, 56590, 60942, 3958, 61558,
   4026, 61626, 4060, 61660, 65296]


def chk (m : ℕ) : Bool := !(cnt m == 9 && singleB m && sigmaB m) || LstarM.contains m


def chunk (k : ℕ) : Bool := (List.range 1024).all (fun lo => chk (k * 1024 + lo))

private theorem chunk_0 : chunk 0 = true := by decide +kernel
private theorem chunk_1 : chunk 1 = true := by decide +kernel
private theorem chunk_2 : chunk 2 = true := by decide +kernel
private theorem chunk_3 : chunk 3 = true := by decide +kernel
private theorem chunk_4 : chunk 4 = true := by decide +kernel
private theorem chunk_5 : chunk 5 = true := by decide +kernel
private theorem chunk_6 : chunk 6 = true := by decide +kernel
private theorem chunk_7 : chunk 7 = true := by decide +kernel
private theorem chunk_8 : chunk 8 = true := by decide +kernel
private theorem chunk_9 : chunk 9 = true := by decide +kernel
private theorem chunk_10 : chunk 10 = true := by decide +kernel
private theorem chunk_11 : chunk 11 = true := by decide +kernel
private theorem chunk_12 : chunk 12 = true := by decide +kernel
private theorem chunk_13 : chunk 13 = true := by decide +kernel
private theorem chunk_14 : chunk 14 = true := by decide +kernel
private theorem chunk_15 : chunk 15 = true := by decide +kernel
private theorem chunk_16 : chunk 16 = true := by decide +kernel
private theorem chunk_17 : chunk 17 = true := by decide +kernel
private theorem chunk_18 : chunk 18 = true := by decide +kernel
private theorem chunk_19 : chunk 19 = true := by decide +kernel
private theorem chunk_20 : chunk 20 = true := by decide +kernel
private theorem chunk_21 : chunk 21 = true := by decide +kernel
private theorem chunk_22 : chunk 22 = true := by decide +kernel
private theorem chunk_23 : chunk 23 = true := by decide +kernel
private theorem chunk_24 : chunk 24 = true := by decide +kernel
private theorem chunk_25 : chunk 25 = true := by decide +kernel
private theorem chunk_26 : chunk 26 = true := by decide +kernel
private theorem chunk_27 : chunk 27 = true := by decide +kernel
private theorem chunk_28 : chunk 28 = true := by decide +kernel
private theorem chunk_29 : chunk 29 = true := by decide +kernel
private theorem chunk_30 : chunk 30 = true := by decide +kernel
private theorem chunk_31 : chunk 31 = true := by decide +kernel
private theorem chunk_32 : chunk 32 = true := by decide +kernel
private theorem chunk_33 : chunk 33 = true := by decide +kernel
private theorem chunk_34 : chunk 34 = true := by decide +kernel
private theorem chunk_35 : chunk 35 = true := by decide +kernel
private theorem chunk_36 : chunk 36 = true := by decide +kernel
private theorem chunk_37 : chunk 37 = true := by decide +kernel
private theorem chunk_38 : chunk 38 = true := by decide +kernel
private theorem chunk_39 : chunk 39 = true := by decide +kernel
private theorem chunk_40 : chunk 40 = true := by decide +kernel
private theorem chunk_41 : chunk 41 = true := by decide +kernel
private theorem chunk_42 : chunk 42 = true := by decide +kernel
private theorem chunk_43 : chunk 43 = true := by decide +kernel
private theorem chunk_44 : chunk 44 = true := by decide +kernel
private theorem chunk_45 : chunk 45 = true := by decide +kernel
private theorem chunk_46 : chunk 46 = true := by decide +kernel
private theorem chunk_47 : chunk 47 = true := by decide +kernel
private theorem chunk_48 : chunk 48 = true := by decide +kernel
private theorem chunk_49 : chunk 49 = true := by decide +kernel
private theorem chunk_50 : chunk 50 = true := by decide +kernel
private theorem chunk_51 : chunk 51 = true := by decide +kernel
private theorem chunk_52 : chunk 52 = true := by decide +kernel
private theorem chunk_53 : chunk 53 = true := by decide +kernel
private theorem chunk_54 : chunk 54 = true := by decide +kernel
private theorem chunk_55 : chunk 55 = true := by decide +kernel
private theorem chunk_56 : chunk 56 = true := by decide +kernel
private theorem chunk_57 : chunk 57 = true := by decide +kernel
private theorem chunk_58 : chunk 58 = true := by decide +kernel
private theorem chunk_59 : chunk 59 = true := by decide +kernel
private theorem chunk_60 : chunk 60 = true := by decide +kernel
private theorem chunk_61 : chunk 61 = true := by decide +kernel
private theorem chunk_62 : chunk 62 = true := by decide +kernel
private theorem chunk_63 : chunk 63 = true := by decide +kernel

theorem chunk_all : ∀ k < 64, chunk k = true := by
  intro k hk
  interval_cases k
  · exact chunk_0
  · exact chunk_1
  · exact chunk_2
  · exact chunk_3
  · exact chunk_4
  · exact chunk_5
  · exact chunk_6
  · exact chunk_7
  · exact chunk_8
  · exact chunk_9
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
  · exact chunk_20
  · exact chunk_21
  · exact chunk_22
  · exact chunk_23
  · exact chunk_24
  · exact chunk_25
  · exact chunk_26
  · exact chunk_27
  · exact chunk_28
  · exact chunk_29
  · exact chunk_30
  · exact chunk_31
  · exact chunk_32
  · exact chunk_33
  · exact chunk_34
  · exact chunk_35
  · exact chunk_36
  · exact chunk_37
  · exact chunk_38
  · exact chunk_39
  · exact chunk_40
  · exact chunk_41
  · exact chunk_42
  · exact chunk_43
  · exact chunk_44
  · exact chunk_45
  · exact chunk_46
  · exact chunk_47
  · exact chunk_48
  · exact chunk_49
  · exact chunk_50
  · exact chunk_51
  · exact chunk_52
  · exact chunk_53
  · exact chunk_54
  · exact chunk_55
  · exact chunk_56
  · exact chunk_57
  · exact chunk_58
  · exact chunk_59
  · exact chunk_60
  · exact chunk_61
  · exact chunk_62
  · exact chunk_63


theorem chk_all (m : ℕ) (hm : m < 65536) : chk m = true := by
  have h := chunk_all (m / 1024) (by omega)
  unfold chunk at h
  rw [List.all_eq_true] at h
  have := h (m % 1024) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rwa [Nat.div_add_mod' m 1024] at this

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.chk_all
