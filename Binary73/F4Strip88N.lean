import Binary73.F4Window88

namespace Binary73.F4Strip88N
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_139 : widths 139 = [128,128,128,128,128,128,128,127] := by
  decide +kernel

theorem clear_139_0 : BlockClear (window 139 0) :=
  batch_sound (part := window 139 0) (by decide +kernel)

theorem clear_139_1 : BlockClear (window 139 1) :=
  batch_sound (part := window 139 1) (by decide +kernel)

theorem clear_139_2 : BlockClear (window 139 2) :=
  batch_sound (part := window 139 2) (by decide +kernel)

theorem clear_139_3 : BlockClear (window 139 3) :=
  batch_sound (part := window 139 3) (by decide +kernel)

theorem clear_139_4 : BlockClear (window 139 4) :=
  batch_sound (part := window 139 4) (by decide +kernel)

theorem clear_139_5 : BlockClear (window 139 5) :=
  batch_sound (part := window 139 5) (by decide +kernel)

theorem clear_139_6 : BlockClear (window 139 6) :=
  batch_sound (part := window 139 6) (by decide +kernel)

theorem clear_139_7 : BlockClear (window 139 7) :=
  batch_sound (part := window 139 7) (by decide +kernel)

theorem row_139 : RowDone 139 :=
  row_of_eight (r := 139)
    clear_139_0 clear_139_1 clear_139_2 clear_139_3
    clear_139_4 clear_139_5 clear_139_6 clear_139_7

#check widths_139
#check row_139
#print axioms widths_139
#print axioms row_139

end Binary73.F4Strip88N
