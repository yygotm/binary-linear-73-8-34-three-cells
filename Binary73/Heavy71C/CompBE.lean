import Binary73.Heavy71C.CompBDefs

namespace Binary73.Heavy71C

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def chkEChunk (k : ℕ) : Bool := (List.range 1024).all (fun lo => chkE (k * 1024 + lo))

private theorem chkEChunk_0 : chkEChunk 0 = true := by decide +kernel
private theorem chkEChunk_1 : chkEChunk 1 = true := by decide +kernel
private theorem chkEChunk_2 : chkEChunk 2 = true := by decide +kernel
private theorem chkEChunk_3 : chkEChunk 3 = true := by decide +kernel
private theorem chkEChunk_4 : chkEChunk 4 = true := by decide +kernel
private theorem chkEChunk_5 : chkEChunk 5 = true := by decide +kernel
private theorem chkEChunk_6 : chkEChunk 6 = true := by decide +kernel
private theorem chkEChunk_7 : chkEChunk 7 = true := by decide +kernel
private theorem chkEChunk_8 : chkEChunk 8 = true := by decide +kernel
private theorem chkEChunk_9 : chkEChunk 9 = true := by decide +kernel
private theorem chkEChunk_10 : chkEChunk 10 = true := by decide +kernel
private theorem chkEChunk_11 : chkEChunk 11 = true := by decide +kernel
private theorem chkEChunk_12 : chkEChunk 12 = true := by decide +kernel
private theorem chkEChunk_13 : chkEChunk 13 = true := by decide +kernel
private theorem chkEChunk_14 : chkEChunk 14 = true := by decide +kernel
private theorem chkEChunk_15 : chkEChunk 15 = true := by decide +kernel
private theorem chkEChunk_16 : chkEChunk 16 = true := by decide +kernel
private theorem chkEChunk_17 : chkEChunk 17 = true := by decide +kernel
private theorem chkEChunk_18 : chkEChunk 18 = true := by decide +kernel
private theorem chkEChunk_19 : chkEChunk 19 = true := by decide +kernel
private theorem chkEChunk_20 : chkEChunk 20 = true := by decide +kernel
private theorem chkEChunk_21 : chkEChunk 21 = true := by decide +kernel
private theorem chkEChunk_22 : chkEChunk 22 = true := by decide +kernel
private theorem chkEChunk_23 : chkEChunk 23 = true := by decide +kernel
private theorem chkEChunk_24 : chkEChunk 24 = true := by decide +kernel
private theorem chkEChunk_25 : chkEChunk 25 = true := by decide +kernel
private theorem chkEChunk_26 : chkEChunk 26 = true := by decide +kernel
private theorem chkEChunk_27 : chkEChunk 27 = true := by decide +kernel
private theorem chkEChunk_28 : chkEChunk 28 = true := by decide +kernel
private theorem chkEChunk_29 : chkEChunk 29 = true := by decide +kernel
private theorem chkEChunk_30 : chkEChunk 30 = true := by decide +kernel
private theorem chkEChunk_31 : chkEChunk 31 = true := by decide +kernel
private theorem chkEChunk_32 : chkEChunk 32 = true := by decide +kernel
private theorem chkEChunk_33 : chkEChunk 33 = true := by decide +kernel
private theorem chkEChunk_34 : chkEChunk 34 = true := by decide +kernel
private theorem chkEChunk_35 : chkEChunk 35 = true := by decide +kernel
private theorem chkEChunk_36 : chkEChunk 36 = true := by decide +kernel
private theorem chkEChunk_37 : chkEChunk 37 = true := by decide +kernel
private theorem chkEChunk_38 : chkEChunk 38 = true := by decide +kernel
private theorem chkEChunk_39 : chkEChunk 39 = true := by decide +kernel
private theorem chkEChunk_40 : chkEChunk 40 = true := by decide +kernel
private theorem chkEChunk_41 : chkEChunk 41 = true := by decide +kernel
private theorem chkEChunk_42 : chkEChunk 42 = true := by decide +kernel
private theorem chkEChunk_43 : chkEChunk 43 = true := by decide +kernel
private theorem chkEChunk_44 : chkEChunk 44 = true := by decide +kernel
private theorem chkEChunk_45 : chkEChunk 45 = true := by decide +kernel
private theorem chkEChunk_46 : chkEChunk 46 = true := by decide +kernel
private theorem chkEChunk_47 : chkEChunk 47 = true := by decide +kernel
private theorem chkEChunk_48 : chkEChunk 48 = true := by decide +kernel
private theorem chkEChunk_49 : chkEChunk 49 = true := by decide +kernel
private theorem chkEChunk_50 : chkEChunk 50 = true := by decide +kernel
private theorem chkEChunk_51 : chkEChunk 51 = true := by decide +kernel
private theorem chkEChunk_52 : chkEChunk 52 = true := by decide +kernel
private theorem chkEChunk_53 : chkEChunk 53 = true := by decide +kernel
private theorem chkEChunk_54 : chkEChunk 54 = true := by decide +kernel
private theorem chkEChunk_55 : chkEChunk 55 = true := by decide +kernel
private theorem chkEChunk_56 : chkEChunk 56 = true := by decide +kernel
private theorem chkEChunk_57 : chkEChunk 57 = true := by decide +kernel
private theorem chkEChunk_58 : chkEChunk 58 = true := by decide +kernel
private theorem chkEChunk_59 : chkEChunk 59 = true := by decide +kernel
private theorem chkEChunk_60 : chkEChunk 60 = true := by decide +kernel
private theorem chkEChunk_61 : chkEChunk 61 = true := by decide +kernel
private theorem chkEChunk_62 : chkEChunk 62 = true := by decide +kernel
private theorem chkEChunk_63 : chkEChunk 63 = true := by decide +kernel

theorem chkE_all (m : ℕ) (hm : m < 65536) : chkE m = true := by
  have h : chkEChunk (m / 1024) = true := by
    have hk : m / 1024 < 64 := by omega
    interval_cases (m / 1024)
    · exact chkEChunk_0
    · exact chkEChunk_1
    · exact chkEChunk_2
    · exact chkEChunk_3
    · exact chkEChunk_4
    · exact chkEChunk_5
    · exact chkEChunk_6
    · exact chkEChunk_7
    · exact chkEChunk_8
    · exact chkEChunk_9
    · exact chkEChunk_10
    · exact chkEChunk_11
    · exact chkEChunk_12
    · exact chkEChunk_13
    · exact chkEChunk_14
    · exact chkEChunk_15
    · exact chkEChunk_16
    · exact chkEChunk_17
    · exact chkEChunk_18
    · exact chkEChunk_19
    · exact chkEChunk_20
    · exact chkEChunk_21
    · exact chkEChunk_22
    · exact chkEChunk_23
    · exact chkEChunk_24
    · exact chkEChunk_25
    · exact chkEChunk_26
    · exact chkEChunk_27
    · exact chkEChunk_28
    · exact chkEChunk_29
    · exact chkEChunk_30
    · exact chkEChunk_31
    · exact chkEChunk_32
    · exact chkEChunk_33
    · exact chkEChunk_34
    · exact chkEChunk_35
    · exact chkEChunk_36
    · exact chkEChunk_37
    · exact chkEChunk_38
    · exact chkEChunk_39
    · exact chkEChunk_40
    · exact chkEChunk_41
    · exact chkEChunk_42
    · exact chkEChunk_43
    · exact chkEChunk_44
    · exact chkEChunk_45
    · exact chkEChunk_46
    · exact chkEChunk_47
    · exact chkEChunk_48
    · exact chkEChunk_49
    · exact chkEChunk_50
    · exact chkEChunk_51
    · exact chkEChunk_52
    · exact chkEChunk_53
    · exact chkEChunk_54
    · exact chkEChunk_55
    · exact chkEChunk_56
    · exact chkEChunk_57
    · exact chkEChunk_58
    · exact chkEChunk_59
    · exact chkEChunk_60
    · exact chkEChunk_61
    · exact chkEChunk_62
    · exact chkEChunk_63
  unfold chkEChunk at h
  rw [List.all_eq_true] at h
  have := h (m % 1024) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rwa [Nat.div_add_mod' m 1024] at this

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.chkE_all
