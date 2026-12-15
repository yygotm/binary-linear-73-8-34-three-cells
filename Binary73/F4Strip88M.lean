import Binary73.F4Window88

namespace Binary73.F4Strip88M
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_134 : widths 134 = [127,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_134_0 : BlockClear (window 134 0) :=
  batch_sound (part := window 134 0) (by decide +kernel)

theorem clear_134_2 : BlockClear (window 134 2) :=
  batch_sound (part := window 134 2) (by decide +kernel)

theorem clear_134_3 : BlockClear (window 134 3) :=
  batch_sound (part := window 134 3) (by decide +kernel)

theorem clear_134_4 : BlockClear (window 134 4) :=
  batch_sound (part := window 134 4) (by decide +kernel)

theorem clear_134_5 : BlockClear (window 134 5) :=
  batch_sound (part := window 134 5) (by decide +kernel)

theorem clear_134_6 : BlockClear (window 134 6) :=
  batch_sound (part := window 134 6) (by decide +kernel)

theorem clear_134_7 : BlockClear (window 134 7) :=
  batch_sound (part := window 134 7) (by decide +kernel)

theorem row_134 : RowDone 134 :=
  row_of_eight (r := 134)
    clear_134_0 F4Heavy88.heavy_clear clear_134_2 clear_134_3
    clear_134_4 clear_134_5 clear_134_6 clear_134_7

#check widths_134
#check row_134
#print axioms widths_134
#print axioms row_134

end Binary73.F4Strip88M
