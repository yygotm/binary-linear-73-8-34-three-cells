import Binary73.F4Window88

namespace Binary73.F4Strip88J
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_63 : widths 63 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_63_0 : BlockClear (window 63 0) :=
  batch_sound (part := window 63 0) (by decide +kernel)

theorem clear_63_1 : BlockClear (window 63 1) :=
  batch_sound (part := window 63 1) (by decide +kernel)

theorem clear_63_2 : BlockClear (window 63 2) :=
  batch_sound (part := window 63 2) (by decide +kernel)

theorem clear_63_3 : BlockClear (window 63 3) :=
  batch_sound (part := window 63 3) (by decide +kernel)

theorem clear_63_4 : BlockClear (window 63 4) :=
  batch_sound (part := window 63 4) (by decide +kernel)

theorem clear_63_5 : BlockClear (window 63 5) :=
  batch_sound (part := window 63 5) (by decide +kernel)

theorem clear_63_6 : BlockClear (window 63 6) :=
  batch_sound (part := window 63 6) (by decide +kernel)

theorem clear_63_7 : BlockClear (window 63 7) :=
  batch_sound (part := window 63 7) (by decide +kernel)

theorem row_63 : RowDone 63 :=
  row_of_eight (r := 63)
    clear_63_0 clear_63_1 clear_63_2 clear_63_3
    clear_63_4 clear_63_5 clear_63_6 clear_63_7

theorem widths_67 : widths 67 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_67_0 : BlockClear (window 67 0) :=
  batch_sound (part := window 67 0) (by decide +kernel)

theorem clear_67_1 : BlockClear (window 67 1) :=
  batch_sound (part := window 67 1) (by decide +kernel)

theorem clear_67_2 : BlockClear (window 67 2) :=
  batch_sound (part := window 67 2) (by decide +kernel)

theorem clear_67_3 : BlockClear (window 67 3) :=
  batch_sound (part := window 67 3) (by decide +kernel)

theorem clear_67_4 : BlockClear (window 67 4) :=
  batch_sound (part := window 67 4) (by decide +kernel)

theorem clear_67_5 : BlockClear (window 67 5) :=
  batch_sound (part := window 67 5) (by decide +kernel)

theorem clear_67_6 : BlockClear (window 67 6) :=
  batch_sound (part := window 67 6) (by decide +kernel)

theorem clear_67_7 : BlockClear (window 67 7) :=
  batch_sound (part := window 67 7) (by decide +kernel)

theorem row_67 : RowDone 67 :=
  row_of_eight (r := 67)
    clear_67_0 clear_67_1 clear_67_2 clear_67_3
    clear_67_4 clear_67_5 clear_67_6 clear_67_7

#check widths_63
#check row_63
#check widths_67
#check row_67
#print axioms widths_63
#print axioms row_63
#print axioms widths_67
#print axioms row_67

end Binary73.F4Strip88J
