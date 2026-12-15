import Binary73.F4Window88

namespace Binary73.F4Strip88B
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_8 : widths 8 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_8_0 : BlockClear (window 8 0) :=
  batch_sound (part := window 8 0) (by decide +kernel)

theorem clear_8_1 : BlockClear (window 8 1) :=
  batch_sound (part := window 8 1) (by decide +kernel)

theorem clear_8_3 : BlockClear (window 8 3) :=
  batch_sound (part := window 8 3) (by decide +kernel)

theorem clear_8_4 : BlockClear (window 8 4) :=
  batch_sound (part := window 8 4) (by decide +kernel)

theorem clear_8_5 : BlockClear (window 8 5) :=
  batch_sound (part := window 8 5) (by decide +kernel)

theorem clear_8_6 : BlockClear (window 8 6) :=
  batch_sound (part := window 8 6) (by decide +kernel)

theorem clear_8_7 : BlockClear (window 8 7) :=
  batch_sound (part := window 8 7) (by decide +kernel)

theorem row_8 : RowDone 8 :=
  row_of_eight (r := 8)
    clear_8_0 clear_8_1 F4Window88.light_clear clear_8_3
    clear_8_4 clear_8_5 clear_8_6 clear_8_7

theorem widths_9 : widths 9 = [128,124,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_9_0 : BlockClear (window 9 0) :=
  batch_sound (part := window 9 0) (by decide +kernel)

theorem clear_9_1 : BlockClear (window 9 1) :=
  batch_sound (part := window 9 1) (by decide +kernel)

theorem clear_9_2 : BlockClear (window 9 2) :=
  batch_sound (part := window 9 2) (by decide +kernel)

theorem clear_9_3 : BlockClear (window 9 3) :=
  batch_sound (part := window 9 3) (by decide +kernel)

theorem clear_9_4 : BlockClear (window 9 4) :=
  batch_sound (part := window 9 4) (by decide +kernel)

theorem clear_9_5 : BlockClear (window 9 5) :=
  batch_sound (part := window 9 5) (by decide +kernel)

theorem clear_9_6 : BlockClear (window 9 6) :=
  batch_sound (part := window 9 6) (by decide +kernel)

theorem clear_9_7 : BlockClear (window 9 7) :=
  batch_sound (part := window 9 7) (by decide +kernel)

theorem row_9 : RowDone 9 :=
  row_of_eight (r := 9)
    clear_9_0 clear_9_1 clear_9_2 clear_9_3
    clear_9_4 clear_9_5 clear_9_6 clear_9_7

theorem widths_10 : widths 10 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_10_0 : BlockClear (window 10 0) :=
  batch_sound (part := window 10 0) (by decide +kernel)

theorem clear_10_1 : BlockClear (window 10 1) :=
  batch_sound (part := window 10 1) (by decide +kernel)

theorem clear_10_2 : BlockClear (window 10 2) :=
  batch_sound (part := window 10 2) (by decide +kernel)

theorem clear_10_3 : BlockClear (window 10 3) :=
  batch_sound (part := window 10 3) (by decide +kernel)

theorem clear_10_4 : BlockClear (window 10 4) :=
  batch_sound (part := window 10 4) (by decide +kernel)

theorem clear_10_5 : BlockClear (window 10 5) :=
  batch_sound (part := window 10 5) (by decide +kernel)

theorem clear_10_6 : BlockClear (window 10 6) :=
  batch_sound (part := window 10 6) (by decide +kernel)

theorem clear_10_7 : BlockClear (window 10 7) :=
  batch_sound (part := window 10 7) (by decide +kernel)

theorem row_10 : RowDone 10 :=
  row_of_eight (r := 10)
    clear_10_0 clear_10_1 clear_10_2 clear_10_3
    clear_10_4 clear_10_5 clear_10_6 clear_10_7

theorem widths_11 : widths 11 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_11_0 : BlockClear (window 11 0) :=
  batch_sound (part := window 11 0) (by decide +kernel)

theorem clear_11_1 : BlockClear (window 11 1) :=
  batch_sound (part := window 11 1) (by decide +kernel)

theorem clear_11_2 : BlockClear (window 11 2) :=
  batch_sound (part := window 11 2) (by decide +kernel)

theorem clear_11_3 : BlockClear (window 11 3) :=
  batch_sound (part := window 11 3) (by decide +kernel)

theorem clear_11_4 : BlockClear (window 11 4) :=
  batch_sound (part := window 11 4) (by decide +kernel)

theorem clear_11_5 : BlockClear (window 11 5) :=
  batch_sound (part := window 11 5) (by decide +kernel)

theorem clear_11_6 : BlockClear (window 11 6) :=
  batch_sound (part := window 11 6) (by decide +kernel)

theorem clear_11_7 : BlockClear (window 11 7) :=
  batch_sound (part := window 11 7) (by decide +kernel)

theorem row_11 : RowDone 11 :=
  row_of_eight (r := 11)
    clear_11_0 clear_11_1 clear_11_2 clear_11_3
    clear_11_4 clear_11_5 clear_11_6 clear_11_7

#check widths_8
#check row_8
#check widths_9
#check row_9
#check widths_10
#check row_10
#check widths_11
#check row_11
#print axioms widths_8
#print axioms row_8
#print axioms widths_9
#print axioms row_9
#print axioms widths_10
#print axioms row_10
#print axioms widths_11
#print axioms row_11

end Binary73.F4Strip88B
