import Binary73.F4Window88

namespace Binary73.F4Strip88F
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_31 : widths 31 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_31_0 : BlockClear (window 31 0) :=
  batch_sound (part := window 31 0) (by decide +kernel)

theorem clear_31_1 : BlockClear (window 31 1) :=
  batch_sound (part := window 31 1) (by decide +kernel)

theorem clear_31_2 : BlockClear (window 31 2) :=
  batch_sound (part := window 31 2) (by decide +kernel)

theorem clear_31_3 : BlockClear (window 31 3) :=
  batch_sound (part := window 31 3) (by decide +kernel)

theorem clear_31_4 : BlockClear (window 31 4) :=
  batch_sound (part := window 31 4) (by decide +kernel)

theorem clear_31_5 : BlockClear (window 31 5) :=
  batch_sound (part := window 31 5) (by decide +kernel)

theorem clear_31_6 : BlockClear (window 31 6) :=
  batch_sound (part := window 31 6) (by decide +kernel)

theorem clear_31_7 : BlockClear (window 31 7) :=
  batch_sound (part := window 31 7) (by decide +kernel)

theorem row_31 : RowDone 31 :=
  row_of_eight (r := 31)
    clear_31_0 clear_31_1 clear_31_2 clear_31_3
    clear_31_4 clear_31_5 clear_31_6 clear_31_7

theorem widths_35 : widths 35 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_35_0 : BlockClear (window 35 0) :=
  batch_sound (part := window 35 0) (by decide +kernel)

theorem clear_35_1 : BlockClear (window 35 1) :=
  batch_sound (part := window 35 1) (by decide +kernel)

theorem clear_35_2 : BlockClear (window 35 2) :=
  batch_sound (part := window 35 2) (by decide +kernel)

theorem clear_35_3 : BlockClear (window 35 3) :=
  batch_sound (part := window 35 3) (by decide +kernel)

theorem clear_35_4 : BlockClear (window 35 4) :=
  batch_sound (part := window 35 4) (by decide +kernel)

theorem clear_35_5 : BlockClear (window 35 5) :=
  batch_sound (part := window 35 5) (by decide +kernel)

theorem clear_35_6 : BlockClear (window 35 6) :=
  batch_sound (part := window 35 6) (by decide +kernel)

theorem clear_35_7 : BlockClear (window 35 7) :=
  batch_sound (part := window 35 7) (by decide +kernel)

theorem row_35 : RowDone 35 :=
  row_of_eight (r := 35)
    clear_35_0 clear_35_1 clear_35_2 clear_35_3
    clear_35_4 clear_35_5 clear_35_6 clear_35_7

theorem widths_41 : widths 41 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_41_0 : BlockClear (window 41 0) :=
  batch_sound (part := window 41 0) (by decide +kernel)

theorem clear_41_1 : BlockClear (window 41 1) :=
  batch_sound (part := window 41 1) (by decide +kernel)

theorem clear_41_2 : BlockClear (window 41 2) :=
  batch_sound (part := window 41 2) (by decide +kernel)

theorem clear_41_3 : BlockClear (window 41 3) :=
  batch_sound (part := window 41 3) (by decide +kernel)

theorem clear_41_4 : BlockClear (window 41 4) :=
  batch_sound (part := window 41 4) (by decide +kernel)

theorem clear_41_5 : BlockClear (window 41 5) :=
  batch_sound (part := window 41 5) (by decide +kernel)

theorem clear_41_6 : BlockClear (window 41 6) :=
  batch_sound (part := window 41 6) (by decide +kernel)

theorem clear_41_7 : BlockClear (window 41 7) :=
  batch_sound (part := window 41 7) (by decide +kernel)

theorem row_41 : RowDone 41 :=
  row_of_eight (r := 41)
    clear_41_0 clear_41_1 clear_41_2 clear_41_3
    clear_41_4 clear_41_5 clear_41_6 clear_41_7

#check widths_31
#check row_31
#check widths_35
#check row_35
#check widths_41
#check row_41
#print axioms widths_31
#print axioms row_31
#print axioms widths_35
#print axioms row_35
#print axioms widths_41
#print axioms row_41

end Binary73.F4Strip88F
