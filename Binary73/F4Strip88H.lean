import Binary73.F4Window88
import Binary73.F4Dense88

namespace Binary73.F4Strip88H
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_43 : widths 43 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_43_0 : BlockClear (window 43 0) :=
  batch_sound (part := window 43 0) (by decide +kernel)

theorem clear_43_1 : BlockClear (window 43 1) :=
  batch_sound (part := window 43 1) (by decide +kernel)

theorem clear_43_2 : BlockClear (window 43 2) :=
  batch_sound (part := window 43 2) (by decide +kernel)

theorem clear_43_3 : BlockClear (window 43 3) :=
  batch_sound (part := window 43 3) (by decide +kernel)

theorem clear_43_4 : BlockClear (window 43 4) :=
  batch_sound (part := window 43 4) (by decide +kernel)

theorem clear_43_5 : BlockClear (window 43 5) :=
  batch_sound (part := window 43 5) (by decide +kernel)

theorem clear_43_6 : BlockClear (window 43 6) :=
  batch_sound (part := window 43 6) (by decide +kernel)

theorem clear_43_7 : BlockClear (window 43 7) :=
  batch_sound (part := window 43 7) (by decide +kernel)

theorem row_43 : RowDone 43 :=
  row_of_eight (r := 43)
    clear_43_0 clear_43_1 clear_43_2 clear_43_3
    clear_43_4 clear_43_5 clear_43_6 clear_43_7

theorem widths_59 : widths 59 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_59_0 : BlockClear (window 59 0) :=
  batch_sound (part := window 59 0) (by decide +kernel)

theorem clear_59_2 : BlockClear (window 59 2) :=
  batch_sound (part := window 59 2) (by decide +kernel)

theorem clear_59_3 : BlockClear (window 59 3) :=
  batch_sound (part := window 59 3) (by decide +kernel)

theorem clear_59_4 : BlockClear (window 59 4) :=
  batch_sound (part := window 59 4) (by decide +kernel)

theorem clear_59_5 : BlockClear (window 59 5) :=
  batch_sound (part := window 59 5) (by decide +kernel)

theorem clear_59_6 : BlockClear (window 59 6) :=
  batch_sound (part := window 59 6) (by decide +kernel)

theorem clear_59_7 : BlockClear (window 59 7) :=
  batch_sound (part := window 59 7) (by decide +kernel)

theorem row_59 : RowDone 59 :=
  row_of_eight (r := 59)
    clear_59_0 F4Dense88.dense_clear clear_59_2 clear_59_3
    clear_59_4 clear_59_5 clear_59_6 clear_59_7

theorem widths_91 : widths 91 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_91_0 : BlockClear (window 91 0) :=
  batch_sound (part := window 91 0) (by decide +kernel)

theorem clear_91_1 : BlockClear (window 91 1) :=
  batch_sound (part := window 91 1) (by decide +kernel)

theorem clear_91_2 : BlockClear (window 91 2) :=
  batch_sound (part := window 91 2) (by decide +kernel)

theorem clear_91_3 : BlockClear (window 91 3) :=
  batch_sound (part := window 91 3) (by decide +kernel)

theorem clear_91_4 : BlockClear (window 91 4) :=
  batch_sound (part := window 91 4) (by decide +kernel)

theorem clear_91_5 : BlockClear (window 91 5) :=
  batch_sound (part := window 91 5) (by decide +kernel)

theorem clear_91_6 : BlockClear (window 91 6) :=
  batch_sound (part := window 91 6) (by decide +kernel)

theorem clear_91_7 : BlockClear (window 91 7) :=
  batch_sound (part := window 91 7) (by decide +kernel)

theorem row_91 : RowDone 91 :=
  row_of_eight (r := 91)
    clear_91_0 clear_91_1 clear_91_2 clear_91_3
    clear_91_4 clear_91_5 clear_91_6 clear_91_7

#check widths_43
#check row_43
#check widths_59
#check row_59
#check widths_91
#check row_91
#print axioms widths_43
#print axioms row_43
#print axioms widths_59
#print axioms row_59
#print axioms widths_91
#print axioms row_91

end Binary73.F4Strip88H
