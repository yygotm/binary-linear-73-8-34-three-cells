import Binary73.Heavy71C.CompBDefs

namespace Binary73.Heavy71C

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def chkOChunk (k : ℕ) : Bool := (List.range 1024).all (fun lo => chkO (k * 1024 + lo))

private theorem chkOChunk_0 : chkOChunk 0 = true := by decide +kernel
private theorem chkOChunk_1 : chkOChunk 1 = true := by decide +kernel
private theorem chkOChunk_2 : chkOChunk 2 = true := by decide +kernel
private theorem chkOChunk_3 : chkOChunk 3 = true := by decide +kernel
private theorem chkOChunk_4 : chkOChunk 4 = true := by decide +kernel
private theorem chkOChunk_5 : chkOChunk 5 = true := by decide +kernel
private theorem chkOChunk_6 : chkOChunk 6 = true := by decide +kernel
private theorem chkOChunk_7 : chkOChunk 7 = true := by decide +kernel
private theorem chkOChunk_8 : chkOChunk 8 = true := by decide +kernel
private theorem chkOChunk_9 : chkOChunk 9 = true := by decide +kernel
private theorem chkOChunk_10 : chkOChunk 10 = true := by decide +kernel
private theorem chkOChunk_11 : chkOChunk 11 = true := by decide +kernel
private theorem chkOChunk_12 : chkOChunk 12 = true := by decide +kernel
private theorem chkOChunk_13 : chkOChunk 13 = true := by decide +kernel
private theorem chkOChunk_14 : chkOChunk 14 = true := by decide +kernel
private theorem chkOChunk_15 : chkOChunk 15 = true := by decide +kernel
private theorem chkOChunk_16 : chkOChunk 16 = true := by decide +kernel
private theorem chkOChunk_17 : chkOChunk 17 = true := by decide +kernel
private theorem chkOChunk_18 : chkOChunk 18 = true := by decide +kernel
private theorem chkOChunk_19 : chkOChunk 19 = true := by decide +kernel
private theorem chkOChunk_20 : chkOChunk 20 = true := by decide +kernel
private theorem chkOChunk_21 : chkOChunk 21 = true := by decide +kernel
private theorem chkOChunk_22 : chkOChunk 22 = true := by decide +kernel
private theorem chkOChunk_23 : chkOChunk 23 = true := by decide +kernel
private theorem chkOChunk_24 : chkOChunk 24 = true := by decide +kernel
private theorem chkOChunk_25 : chkOChunk 25 = true := by decide +kernel
private theorem chkOChunk_26 : chkOChunk 26 = true := by decide +kernel
private theorem chkOChunk_27 : chkOChunk 27 = true := by decide +kernel
private theorem chkOChunk_28 : chkOChunk 28 = true := by decide +kernel
private theorem chkOChunk_29 : chkOChunk 29 = true := by decide +kernel
private theorem chkOChunk_30 : chkOChunk 30 = true := by decide +kernel
private theorem chkOChunk_31 : chkOChunk 31 = true := by decide +kernel
private theorem chkOChunk_32 : chkOChunk 32 = true := by decide +kernel
private theorem chkOChunk_33 : chkOChunk 33 = true := by decide +kernel
private theorem chkOChunk_34 : chkOChunk 34 = true := by decide +kernel
private theorem chkOChunk_35 : chkOChunk 35 = true := by decide +kernel
private theorem chkOChunk_36 : chkOChunk 36 = true := by decide +kernel
private theorem chkOChunk_37 : chkOChunk 37 = true := by decide +kernel
private theorem chkOChunk_38 : chkOChunk 38 = true := by decide +kernel
private theorem chkOChunk_39 : chkOChunk 39 = true := by decide +kernel
private theorem chkOChunk_40 : chkOChunk 40 = true := by decide +kernel
private theorem chkOChunk_41 : chkOChunk 41 = true := by decide +kernel
private theorem chkOChunk_42 : chkOChunk 42 = true := by decide +kernel
private theorem chkOChunk_43 : chkOChunk 43 = true := by decide +kernel
private theorem chkOChunk_44 : chkOChunk 44 = true := by decide +kernel
private theorem chkOChunk_45 : chkOChunk 45 = true := by decide +kernel
private theorem chkOChunk_46 : chkOChunk 46 = true := by decide +kernel
private theorem chkOChunk_47 : chkOChunk 47 = true := by decide +kernel
private theorem chkOChunk_48 : chkOChunk 48 = true := by decide +kernel
private theorem chkOChunk_49 : chkOChunk 49 = true := by decide +kernel
private theorem chkOChunk_50 : chkOChunk 50 = true := by decide +kernel
private theorem chkOChunk_51 : chkOChunk 51 = true := by decide +kernel
private theorem chkOChunk_52 : chkOChunk 52 = true := by decide +kernel
private theorem chkOChunk_53 : chkOChunk 53 = true := by decide +kernel
private theorem chkOChunk_54 : chkOChunk 54 = true := by decide +kernel
private theorem chkOChunk_55 : chkOChunk 55 = true := by decide +kernel
private theorem chkOChunk_56 : chkOChunk 56 = true := by decide +kernel
private theorem chkOChunk_57 : chkOChunk 57 = true := by decide +kernel
private theorem chkOChunk_58 : chkOChunk 58 = true := by decide +kernel
private theorem chkOChunk_59 : chkOChunk 59 = true := by decide +kernel
private theorem chkOChunk_60 : chkOChunk 60 = true := by decide +kernel
private theorem chkOChunk_61 : chkOChunk 61 = true := by decide +kernel
private theorem chkOChunk_62 : chkOChunk 62 = true := by decide +kernel
private theorem chkOChunk_63 : chkOChunk 63 = true := by decide +kernel

theorem chkO_all (m : ℕ) (hm : m < 65536) : chkO m = true := by
  have h : chkOChunk (m / 1024) = true := by
    have hk : m / 1024 < 64 := by omega
    interval_cases (m / 1024)
    · exact chkOChunk_0
    · exact chkOChunk_1
    · exact chkOChunk_2
    · exact chkOChunk_3
    · exact chkOChunk_4
    · exact chkOChunk_5
    · exact chkOChunk_6
    · exact chkOChunk_7
    · exact chkOChunk_8
    · exact chkOChunk_9
    · exact chkOChunk_10
    · exact chkOChunk_11
    · exact chkOChunk_12
    · exact chkOChunk_13
    · exact chkOChunk_14
    · exact chkOChunk_15
    · exact chkOChunk_16
    · exact chkOChunk_17
    · exact chkOChunk_18
    · exact chkOChunk_19
    · exact chkOChunk_20
    · exact chkOChunk_21
    · exact chkOChunk_22
    · exact chkOChunk_23
    · exact chkOChunk_24
    · exact chkOChunk_25
    · exact chkOChunk_26
    · exact chkOChunk_27
    · exact chkOChunk_28
    · exact chkOChunk_29
    · exact chkOChunk_30
    · exact chkOChunk_31
    · exact chkOChunk_32
    · exact chkOChunk_33
    · exact chkOChunk_34
    · exact chkOChunk_35
    · exact chkOChunk_36
    · exact chkOChunk_37
    · exact chkOChunk_38
    · exact chkOChunk_39
    · exact chkOChunk_40
    · exact chkOChunk_41
    · exact chkOChunk_42
    · exact chkOChunk_43
    · exact chkOChunk_44
    · exact chkOChunk_45
    · exact chkOChunk_46
    · exact chkOChunk_47
    · exact chkOChunk_48
    · exact chkOChunk_49
    · exact chkOChunk_50
    · exact chkOChunk_51
    · exact chkOChunk_52
    · exact chkOChunk_53
    · exact chkOChunk_54
    · exact chkOChunk_55
    · exact chkOChunk_56
    · exact chkOChunk_57
    · exact chkOChunk_58
    · exact chkOChunk_59
    · exact chkOChunk_60
    · exact chkOChunk_61
    · exact chkOChunk_62
    · exact chkOChunk_63
  unfold chkOChunk at h
  rw [List.all_eq_true] at h
  have := h (m % 1024) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rwa [Nat.div_add_mod' m 1024] at this

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.chkO_all
