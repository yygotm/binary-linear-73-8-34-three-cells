import Binary73.F4Window88

namespace Binary73.F4Strip88A
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_0 : widths 0 = [128,128,128,128,128,128,128,127] := by
  decide +kernel

theorem clear_0_0 : BlockClear (window 0 0) :=
  batch_sound (part := window 0 0) (by decide +kernel)

theorem clear_0_1 : BlockClear (window 0 1) :=
  batch_sound (part := window 0 1) (by decide +kernel)

theorem clear_0_2 : BlockClear (window 0 2) :=
  batch_sound (part := window 0 2) (by decide +kernel)

theorem clear_0_3 : BlockClear (window 0 3) :=
  batch_sound (part := window 0 3) (by decide +kernel)

theorem clear_0_4 : BlockClear (window 0 4) :=
  batch_sound (part := window 0 4) (by decide +kernel)

theorem clear_0_5 : BlockClear (window 0 5) :=
  batch_sound (part := window 0 5) (by decide +kernel)

theorem clear_0_6 : BlockClear (window 0 6) :=
  batch_sound (part := window 0 6) (by decide +kernel)

theorem clear_0_7 : BlockClear (window 0 7) :=
  batch_sound (part := window 0 7) (by decide +kernel)

theorem row_0 : RowDone 0 :=
  row_of_eight (r := 0)
    clear_0_0 clear_0_1 clear_0_2 clear_0_3
    clear_0_4 clear_0_5 clear_0_6 clear_0_7

theorem widths_1 : widths 1 = [127,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_1_0 : BlockClear (window 1 0) :=
  batch_sound (part := window 1 0) (by decide +kernel)

theorem clear_1_1 : BlockClear (window 1 1) :=
  batch_sound (part := window 1 1) (by decide +kernel)

theorem clear_1_2 : BlockClear (window 1 2) :=
  batch_sound (part := window 1 2) (by decide +kernel)

theorem clear_1_3 : BlockClear (window 1 3) :=
  batch_sound (part := window 1 3) (by decide +kernel)

theorem clear_1_4 : BlockClear (window 1 4) :=
  batch_sound (part := window 1 4) (by decide +kernel)

theorem clear_1_5 : BlockClear (window 1 5) :=
  batch_sound (part := window 1 5) (by decide +kernel)

theorem clear_1_6 : BlockClear (window 1 6) :=
  batch_sound (part := window 1 6) (by decide +kernel)

theorem clear_1_7 : BlockClear (window 1 7) :=
  batch_sound (part := window 1 7) (by decide +kernel)

theorem row_1 : RowDone 1 :=
  row_of_eight (r := 1)
    clear_1_0 clear_1_1 clear_1_2 clear_1_3
    clear_1_4 clear_1_5 clear_1_6 clear_1_7

theorem widths_2 : widths 2 = [127,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_2_0 : BlockClear (window 2 0) :=
  batch_sound (part := window 2 0) (by decide +kernel)

theorem clear_2_1 : BlockClear (window 2 1) :=
  batch_sound (part := window 2 1) (by decide +kernel)

theorem clear_2_2 : BlockClear (window 2 2) :=
  batch_sound (part := window 2 2) (by decide +kernel)

theorem clear_2_3 : BlockClear (window 2 3) :=
  batch_sound (part := window 2 3) (by decide +kernel)

theorem clear_2_4 : BlockClear (window 2 4) :=
  batch_sound (part := window 2 4) (by decide +kernel)

theorem clear_2_5 : BlockClear (window 2 5) :=
  batch_sound (part := window 2 5) (by decide +kernel)

theorem clear_2_6 : BlockClear (window 2 6) :=
  batch_sound (part := window 2 6) (by decide +kernel)

theorem clear_2_7 : BlockClear (window 2 7) :=
  batch_sound (part := window 2 7) (by decide +kernel)

theorem row_2 : RowDone 2 :=
  row_of_eight (r := 2)
    clear_2_0 clear_2_1 clear_2_2 clear_2_3
    clear_2_4 clear_2_5 clear_2_6 clear_2_7

theorem widths_3 : widths 3 = [128,128,128,128,128,128,124,128] := by
  decide +kernel

theorem clear_3_0 : BlockClear (window 3 0) :=
  batch_sound (part := window 3 0) (by decide +kernel)

theorem clear_3_1 : BlockClear (window 3 1) :=
  batch_sound (part := window 3 1) (by decide +kernel)

theorem clear_3_2 : BlockClear (window 3 2) :=
  batch_sound (part := window 3 2) (by decide +kernel)

theorem clear_3_3 : BlockClear (window 3 3) :=
  batch_sound (part := window 3 3) (by decide +kernel)

theorem clear_3_4 : BlockClear (window 3 4) :=
  batch_sound (part := window 3 4) (by decide +kernel)

theorem clear_3_5 : BlockClear (window 3 5) :=
  batch_sound (part := window 3 5) (by decide +kernel)

theorem clear_3_6 : BlockClear (window 3 6) :=
  batch_sound (part := window 3 6) (by decide +kernel)

theorem clear_3_7 : BlockClear (window 3 7) :=
  batch_sound (part := window 3 7) (by decide +kernel)

theorem row_3 : RowDone 3 :=
  row_of_eight (r := 3)
    clear_3_0 clear_3_1 clear_3_2 clear_3_3
    clear_3_4 clear_3_5 clear_3_6 clear_3_7

#check widths_0
#check row_0
#check widths_1
#check row_1
#check widths_2
#check row_2
#check widths_3
#check row_3
#print axioms widths_0
#print axioms row_0
#print axioms widths_1
#print axioms row_1
#print axioms widths_2
#print axioms row_2
#print axioms widths_3
#print axioms row_3

end Binary73.F4Strip88A
