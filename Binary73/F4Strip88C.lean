import Binary73.F4Window88

namespace Binary73.F4Strip88C
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_20 : widths 20 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_20_0 : BlockClear (window 20 0) :=
  batch_sound (part := window 20 0) (by decide +kernel)

theorem clear_20_1 : BlockClear (window 20 1) :=
  batch_sound (part := window 20 1) (by decide +kernel)

theorem clear_20_2 : BlockClear (window 20 2) :=
  batch_sound (part := window 20 2) (by decide +kernel)

theorem clear_20_3 : BlockClear (window 20 3) :=
  batch_sound (part := window 20 3) (by decide +kernel)

theorem clear_20_4 : BlockClear (window 20 4) :=
  batch_sound (part := window 20 4) (by decide +kernel)

theorem clear_20_5 : BlockClear (window 20 5) :=
  batch_sound (part := window 20 5) (by decide +kernel)

theorem clear_20_6 : BlockClear (window 20 6) :=
  batch_sound (part := window 20 6) (by decide +kernel)

theorem clear_20_7 : BlockClear (window 20 7) :=
  batch_sound (part := window 20 7) (by decide +kernel)

theorem row_20 : RowDone 20 :=
  row_of_eight (r := 20)
    clear_20_0 clear_20_1 clear_20_2 clear_20_3
    clear_20_4 clear_20_5 clear_20_6 clear_20_7

theorem widths_21 : widths 21 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_21_0 : BlockClear (window 21 0) :=
  batch_sound (part := window 21 0) (by decide +kernel)

theorem clear_21_1 : BlockClear (window 21 1) :=
  batch_sound (part := window 21 1) (by decide +kernel)

theorem clear_21_2 : BlockClear (window 21 2) :=
  batch_sound (part := window 21 2) (by decide +kernel)

theorem clear_21_3 : BlockClear (window 21 3) :=
  batch_sound (part := window 21 3) (by decide +kernel)

theorem clear_21_4 : BlockClear (window 21 4) :=
  batch_sound (part := window 21 4) (by decide +kernel)

theorem clear_21_5 : BlockClear (window 21 5) :=
  batch_sound (part := window 21 5) (by decide +kernel)

theorem clear_21_6 : BlockClear (window 21 6) :=
  batch_sound (part := window 21 6) (by decide +kernel)

theorem clear_21_7 : BlockClear (window 21 7) :=
  batch_sound (part := window 21 7) (by decide +kernel)

theorem row_21 : RowDone 21 :=
  row_of_eight (r := 21)
    clear_21_0 clear_21_1 clear_21_2 clear_21_3
    clear_21_4 clear_21_5 clear_21_6 clear_21_7

theorem widths_22 : widths 22 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_22_0 : BlockClear (window 22 0) :=
  batch_sound (part := window 22 0) (by decide +kernel)

theorem clear_22_1 : BlockClear (window 22 1) :=
  batch_sound (part := window 22 1) (by decide +kernel)

theorem clear_22_2 : BlockClear (window 22 2) :=
  batch_sound (part := window 22 2) (by decide +kernel)

theorem clear_22_3 : BlockClear (window 22 3) :=
  batch_sound (part := window 22 3) (by decide +kernel)

theorem clear_22_4 : BlockClear (window 22 4) :=
  batch_sound (part := window 22 4) (by decide +kernel)

theorem clear_22_5 : BlockClear (window 22 5) :=
  batch_sound (part := window 22 5) (by decide +kernel)

theorem clear_22_6 : BlockClear (window 22 6) :=
  batch_sound (part := window 22 6) (by decide +kernel)

theorem clear_22_7 : BlockClear (window 22 7) :=
  batch_sound (part := window 22 7) (by decide +kernel)

theorem row_22 : RowDone 22 :=
  row_of_eight (r := 22)
    clear_22_0 clear_22_1 clear_22_2 clear_22_3
    clear_22_4 clear_22_5 clear_22_6 clear_22_7

theorem widths_23 : widths 23 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_23_0 : BlockClear (window 23 0) :=
  batch_sound (part := window 23 0) (by decide +kernel)

theorem clear_23_1 : BlockClear (window 23 1) :=
  batch_sound (part := window 23 1) (by decide +kernel)

theorem clear_23_2 : BlockClear (window 23 2) :=
  batch_sound (part := window 23 2) (by decide +kernel)

theorem clear_23_3 : BlockClear (window 23 3) :=
  batch_sound (part := window 23 3) (by decide +kernel)

theorem clear_23_4 : BlockClear (window 23 4) :=
  batch_sound (part := window 23 4) (by decide +kernel)

theorem clear_23_5 : BlockClear (window 23 5) :=
  batch_sound (part := window 23 5) (by decide +kernel)

theorem clear_23_6 : BlockClear (window 23 6) :=
  batch_sound (part := window 23 6) (by decide +kernel)

theorem clear_23_7 : BlockClear (window 23 7) :=
  batch_sound (part := window 23 7) (by decide +kernel)

theorem row_23 : RowDone 23 :=
  row_of_eight (r := 23)
    clear_23_0 clear_23_1 clear_23_2 clear_23_3
    clear_23_4 clear_23_5 clear_23_6 clear_23_7

#check widths_20
#check row_20
#check widths_21
#check row_21
#check widths_22
#check row_22
#check widths_23
#check row_23
#print axioms widths_20
#print axioms row_20
#print axioms widths_21
#print axioms row_21
#print axioms widths_22
#print axioms row_22
#print axioms widths_23
#print axioms row_23

end Binary73.F4Strip88C
