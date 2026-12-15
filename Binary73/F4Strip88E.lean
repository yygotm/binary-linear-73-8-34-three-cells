import Binary73.F4Window88

namespace Binary73.F4Strip88E
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_30 : widths 30 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_30_0 : BlockClear (window 30 0) :=
  batch_sound (part := window 30 0) (by decide +kernel)

theorem clear_30_1 : BlockClear (window 30 1) :=
  batch_sound (part := window 30 1) (by decide +kernel)

theorem clear_30_2 : BlockClear (window 30 2) :=
  batch_sound (part := window 30 2) (by decide +kernel)

theorem clear_30_3 : BlockClear (window 30 3) :=
  batch_sound (part := window 30 3) (by decide +kernel)

theorem clear_30_4 : BlockClear (window 30 4) :=
  batch_sound (part := window 30 4) (by decide +kernel)

theorem clear_30_5 : BlockClear (window 30 5) :=
  batch_sound (part := window 30 5) (by decide +kernel)

theorem clear_30_6 : BlockClear (window 30 6) :=
  batch_sound (part := window 30 6) (by decide +kernel)

theorem clear_30_7 : BlockClear (window 30 7) :=
  batch_sound (part := window 30 7) (by decide +kernel)

theorem row_30 : RowDone 30 :=
  row_of_eight (r := 30)
    clear_30_0 clear_30_1 clear_30_2 clear_30_3
    clear_30_4 clear_30_5 clear_30_6 clear_30_7

theorem widths_34 : widths 34 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_34_0 : BlockClear (window 34 0) :=
  batch_sound (part := window 34 0) (by decide +kernel)

theorem clear_34_1 : BlockClear (window 34 1) :=
  batch_sound (part := window 34 1) (by decide +kernel)

theorem clear_34_2 : BlockClear (window 34 2) :=
  batch_sound (part := window 34 2) (by decide +kernel)

theorem clear_34_3 : BlockClear (window 34 3) :=
  batch_sound (part := window 34 3) (by decide +kernel)

theorem clear_34_4 : BlockClear (window 34 4) :=
  batch_sound (part := window 34 4) (by decide +kernel)

theorem clear_34_5 : BlockClear (window 34 5) :=
  batch_sound (part := window 34 5) (by decide +kernel)

theorem clear_34_6 : BlockClear (window 34 6) :=
  batch_sound (part := window 34 6) (by decide +kernel)

theorem clear_34_7 : BlockClear (window 34 7) :=
  batch_sound (part := window 34 7) (by decide +kernel)

theorem row_34 : RowDone 34 :=
  row_of_eight (r := 34)
    clear_34_0 clear_34_1 clear_34_2 clear_34_3
    clear_34_4 clear_34_5 clear_34_6 clear_34_7

theorem widths_40 : widths 40 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_40_0 : BlockClear (window 40 0) :=
  batch_sound (part := window 40 0) (by decide +kernel)

theorem clear_40_1 : BlockClear (window 40 1) :=
  batch_sound (part := window 40 1) (by decide +kernel)

theorem clear_40_2 : BlockClear (window 40 2) :=
  batch_sound (part := window 40 2) (by decide +kernel)

theorem clear_40_3 : BlockClear (window 40 3) :=
  batch_sound (part := window 40 3) (by decide +kernel)

theorem clear_40_4 : BlockClear (window 40 4) :=
  batch_sound (part := window 40 4) (by decide +kernel)

theorem clear_40_5 : BlockClear (window 40 5) :=
  batch_sound (part := window 40 5) (by decide +kernel)

theorem clear_40_6 : BlockClear (window 40 6) :=
  batch_sound (part := window 40 6) (by decide +kernel)

theorem clear_40_7 : BlockClear (window 40 7) :=
  batch_sound (part := window 40 7) (by decide +kernel)

theorem row_40 : RowDone 40 :=
  row_of_eight (r := 40)
    clear_40_0 clear_40_1 clear_40_2 clear_40_3
    clear_40_4 clear_40_5 clear_40_6 clear_40_7

#check widths_30
#check row_30
#check widths_34
#check row_34
#check widths_40
#check row_40
#print axioms widths_30
#print axioms row_30
#print axioms widths_34
#print axioms row_34
#print axioms widths_40
#print axioms row_40

end Binary73.F4Strip88E
