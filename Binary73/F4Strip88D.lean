import Binary73.F4Window88

namespace Binary73.F4Strip88D
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_24 : widths 24 = [128,128,128,128,128,128,124,128] := by
  decide +kernel

theorem clear_24_0 : BlockClear (window 24 0) :=
  batch_sound (part := window 24 0) (by decide +kernel)

theorem clear_24_1 : BlockClear (window 24 1) :=
  batch_sound (part := window 24 1) (by decide +kernel)

theorem clear_24_2 : BlockClear (window 24 2) :=
  batch_sound (part := window 24 2) (by decide +kernel)

theorem clear_24_3 : BlockClear (window 24 3) :=
  batch_sound (part := window 24 3) (by decide +kernel)

theorem clear_24_4 : BlockClear (window 24 4) :=
  batch_sound (part := window 24 4) (by decide +kernel)

theorem clear_24_5 : BlockClear (window 24 5) :=
  batch_sound (part := window 24 5) (by decide +kernel)

theorem clear_24_6 : BlockClear (window 24 6) :=
  batch_sound (part := window 24 6) (by decide +kernel)

theorem clear_24_7 : BlockClear (window 24 7) :=
  batch_sound (part := window 24 7) (by decide +kernel)

theorem row_24 : RowDone 24 :=
  row_of_eight (r := 24)
    clear_24_0 clear_24_1 clear_24_2 clear_24_3
    clear_24_4 clear_24_5 clear_24_6 clear_24_7

theorem widths_25 : widths 25 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_25_0 : BlockClear (window 25 0) :=
  batch_sound (part := window 25 0) (by decide +kernel)

theorem clear_25_1 : BlockClear (window 25 1) :=
  batch_sound (part := window 25 1) (by decide +kernel)

theorem clear_25_2 : BlockClear (window 25 2) :=
  batch_sound (part := window 25 2) (by decide +kernel)

theorem clear_25_3 : BlockClear (window 25 3) :=
  batch_sound (part := window 25 3) (by decide +kernel)

theorem clear_25_4 : BlockClear (window 25 4) :=
  batch_sound (part := window 25 4) (by decide +kernel)

theorem clear_25_5 : BlockClear (window 25 5) :=
  batch_sound (part := window 25 5) (by decide +kernel)

theorem clear_25_6 : BlockClear (window 25 6) :=
  batch_sound (part := window 25 6) (by decide +kernel)

theorem clear_25_7 : BlockClear (window 25 7) :=
  batch_sound (part := window 25 7) (by decide +kernel)

theorem row_25 : RowDone 25 :=
  row_of_eight (r := 25)
    clear_25_0 clear_25_1 clear_25_2 clear_25_3
    clear_25_4 clear_25_5 clear_25_6 clear_25_7

theorem widths_26 : widths 26 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_26_0 : BlockClear (window 26 0) :=
  batch_sound (part := window 26 0) (by decide +kernel)

theorem clear_26_1 : BlockClear (window 26 1) :=
  batch_sound (part := window 26 1) (by decide +kernel)

theorem clear_26_2 : BlockClear (window 26 2) :=
  batch_sound (part := window 26 2) (by decide +kernel)

theorem clear_26_3 : BlockClear (window 26 3) :=
  batch_sound (part := window 26 3) (by decide +kernel)

theorem clear_26_4 : BlockClear (window 26 4) :=
  batch_sound (part := window 26 4) (by decide +kernel)

theorem clear_26_5 : BlockClear (window 26 5) :=
  batch_sound (part := window 26 5) (by decide +kernel)

theorem clear_26_6 : BlockClear (window 26 6) :=
  batch_sound (part := window 26 6) (by decide +kernel)

theorem clear_26_7 : BlockClear (window 26 7) :=
  batch_sound (part := window 26 7) (by decide +kernel)

theorem row_26 : RowDone 26 :=
  row_of_eight (r := 26)
    clear_26_0 clear_26_1 clear_26_2 clear_26_3
    clear_26_4 clear_26_5 clear_26_6 clear_26_7

theorem widths_27 : widths 27 = [128,128,128,128,128,128,128,124] := by
  decide +kernel

theorem clear_27_0 : BlockClear (window 27 0) :=
  batch_sound (part := window 27 0) (by decide +kernel)

theorem clear_27_1 : BlockClear (window 27 1) :=
  batch_sound (part := window 27 1) (by decide +kernel)

theorem clear_27_2 : BlockClear (window 27 2) :=
  batch_sound (part := window 27 2) (by decide +kernel)

theorem clear_27_3 : BlockClear (window 27 3) :=
  batch_sound (part := window 27 3) (by decide +kernel)

theorem clear_27_4 : BlockClear (window 27 4) :=
  batch_sound (part := window 27 4) (by decide +kernel)

theorem clear_27_5 : BlockClear (window 27 5) :=
  batch_sound (part := window 27 5) (by decide +kernel)

theorem clear_27_6 : BlockClear (window 27 6) :=
  batch_sound (part := window 27 6) (by decide +kernel)

theorem clear_27_7 : BlockClear (window 27 7) :=
  batch_sound (part := window 27 7) (by decide +kernel)

theorem row_27 : RowDone 27 :=
  row_of_eight (r := 27)
    clear_27_0 clear_27_1 clear_27_2 clear_27_3
    clear_27_4 clear_27_5 clear_27_6 clear_27_7

#check widths_24
#check row_24
#check widths_25
#check row_25
#check widths_26
#check row_26
#check widths_27
#check row_27
#print axioms widths_24
#print axioms row_24
#print axioms widths_25
#print axioms row_25
#print axioms widths_26
#print axioms row_26
#print axioms widths_27
#print axioms row_27

end Binary73.F4Strip88D
