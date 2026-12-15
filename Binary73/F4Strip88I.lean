import Binary73.F4Window88

namespace Binary73.F4Strip88I
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_62 : widths 62 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_62_0 : BlockClear (window 62 0) :=
  batch_sound (part := window 62 0) (by decide +kernel)

theorem clear_62_1 : BlockClear (window 62 1) :=
  batch_sound (part := window 62 1) (by decide +kernel)

theorem clear_62_2 : BlockClear (window 62 2) :=
  batch_sound (part := window 62 2) (by decide +kernel)

theorem clear_62_3 : BlockClear (window 62 3) :=
  batch_sound (part := window 62 3) (by decide +kernel)

theorem clear_62_4 : BlockClear (window 62 4) :=
  batch_sound (part := window 62 4) (by decide +kernel)

theorem clear_62_5 : BlockClear (window 62 5) :=
  batch_sound (part := window 62 5) (by decide +kernel)

theorem clear_62_6 : BlockClear (window 62 6) :=
  batch_sound (part := window 62 6) (by decide +kernel)

theorem clear_62_7 : BlockClear (window 62 7) :=
  batch_sound (part := window 62 7) (by decide +kernel)

theorem row_62 : RowDone 62 :=
  row_of_eight (r := 62)
    clear_62_0 clear_62_1 clear_62_2 clear_62_3
    clear_62_4 clear_62_5 clear_62_6 clear_62_7

theorem widths_66 : widths 66 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_66_0 : BlockClear (window 66 0) :=
  batch_sound (part := window 66 0) (by decide +kernel)

theorem clear_66_1 : BlockClear (window 66 1) :=
  batch_sound (part := window 66 1) (by decide +kernel)

theorem clear_66_2 : BlockClear (window 66 2) :=
  batch_sound (part := window 66 2) (by decide +kernel)

theorem clear_66_3 : BlockClear (window 66 3) :=
  batch_sound (part := window 66 3) (by decide +kernel)

theorem clear_66_4 : BlockClear (window 66 4) :=
  batch_sound (part := window 66 4) (by decide +kernel)

theorem clear_66_5 : BlockClear (window 66 5) :=
  batch_sound (part := window 66 5) (by decide +kernel)

theorem clear_66_6 : BlockClear (window 66 6) :=
  batch_sound (part := window 66 6) (by decide +kernel)

theorem clear_66_7 : BlockClear (window 66 7) :=
  batch_sound (part := window 66 7) (by decide +kernel)

theorem row_66 : RowDone 66 :=
  row_of_eight (r := 66)
    clear_66_0 clear_66_1 clear_66_2 clear_66_3
    clear_66_4 clear_66_5 clear_66_6 clear_66_7

#check widths_62
#check row_62
#check widths_66
#check row_66
#print axioms widths_62
#print axioms row_62
#print axioms widths_66
#print axioms row_66

end Binary73.F4Strip88I
