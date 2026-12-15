import Binary73.F4Window88

namespace Binary73.F4Strip88L
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_69 : widths 69 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_69_0 : BlockClear (window 69 0) :=
  batch_sound (part := window 69 0) (by decide +kernel)

theorem clear_69_1 : BlockClear (window 69 1) :=
  batch_sound (part := window 69 1) (by decide +kernel)

theorem clear_69_2 : BlockClear (window 69 2) :=
  batch_sound (part := window 69 2) (by decide +kernel)

theorem clear_69_3 : BlockClear (window 69 3) :=
  batch_sound (part := window 69 3) (by decide +kernel)

theorem clear_69_4 : BlockClear (window 69 4) :=
  batch_sound (part := window 69 4) (by decide +kernel)

theorem clear_69_5 : BlockClear (window 69 5) :=
  batch_sound (part := window 69 5) (by decide +kernel)

theorem clear_69_6 : BlockClear (window 69 6) :=
  batch_sound (part := window 69 6) (by decide +kernel)

theorem clear_69_7 : BlockClear (window 69 7) :=
  batch_sound (part := window 69 7) (by decide +kernel)

theorem row_69 : RowDone 69 :=
  row_of_eight (r := 69)
    clear_69_0 clear_69_1 clear_69_2 clear_69_3
    clear_69_4 clear_69_5 clear_69_6 clear_69_7

theorem widths_71 : widths 71 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_71_0 : BlockClear (window 71 0) :=
  batch_sound (part := window 71 0) (by decide +kernel)

theorem clear_71_1 : BlockClear (window 71 1) :=
  batch_sound (part := window 71 1) (by decide +kernel)

theorem clear_71_2 : BlockClear (window 71 2) :=
  batch_sound (part := window 71 2) (by decide +kernel)

theorem clear_71_3 : BlockClear (window 71 3) :=
  batch_sound (part := window 71 3) (by decide +kernel)

theorem clear_71_4 : BlockClear (window 71 4) :=
  batch_sound (part := window 71 4) (by decide +kernel)

theorem clear_71_5 : BlockClear (window 71 5) :=
  batch_sound (part := window 71 5) (by decide +kernel)

theorem clear_71_6 : BlockClear (window 71 6) :=
  batch_sound (part := window 71 6) (by decide +kernel)

theorem clear_71_7 : BlockClear (window 71 7) :=
  batch_sound (part := window 71 7) (by decide +kernel)

theorem row_71 : RowDone 71 :=
  row_of_eight (r := 71)
    clear_71_0 clear_71_1 clear_71_2 clear_71_3
    clear_71_4 clear_71_5 clear_71_6 clear_71_7

#check widths_69
#check row_69
#check widths_71
#check row_71
#print axioms widths_69
#print axioms row_69
#print axioms widths_71
#print axioms row_71

end Binary73.F4Strip88L
