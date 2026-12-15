import Binary73.F4Window88

namespace Binary73.F4Strip88K
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_68 : widths 68 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_68_0 : BlockClear (window 68 0) :=
  batch_sound (part := window 68 0) (by decide +kernel)

theorem clear_68_1 : BlockClear (window 68 1) :=
  batch_sound (part := window 68 1) (by decide +kernel)

theorem clear_68_2 : BlockClear (window 68 2) :=
  batch_sound (part := window 68 2) (by decide +kernel)

theorem clear_68_3 : BlockClear (window 68 3) :=
  batch_sound (part := window 68 3) (by decide +kernel)

theorem clear_68_4 : BlockClear (window 68 4) :=
  batch_sound (part := window 68 4) (by decide +kernel)

theorem clear_68_5 : BlockClear (window 68 5) :=
  batch_sound (part := window 68 5) (by decide +kernel)

theorem clear_68_6 : BlockClear (window 68 6) :=
  batch_sound (part := window 68 6) (by decide +kernel)

theorem clear_68_7 : BlockClear (window 68 7) :=
  batch_sound (part := window 68 7) (by decide +kernel)

theorem row_68 : RowDone 68 :=
  row_of_eight (r := 68)
    clear_68_0 clear_68_1 clear_68_2 clear_68_3
    clear_68_4 clear_68_5 clear_68_6 clear_68_7

theorem widths_70 : widths 70 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_70_0 : BlockClear (window 70 0) :=
  batch_sound (part := window 70 0) (by decide +kernel)

theorem clear_70_1 : BlockClear (window 70 1) :=
  batch_sound (part := window 70 1) (by decide +kernel)

theorem clear_70_2 : BlockClear (window 70 2) :=
  batch_sound (part := window 70 2) (by decide +kernel)

theorem clear_70_3 : BlockClear (window 70 3) :=
  batch_sound (part := window 70 3) (by decide +kernel)

theorem clear_70_4 : BlockClear (window 70 4) :=
  batch_sound (part := window 70 4) (by decide +kernel)

theorem clear_70_5 : BlockClear (window 70 5) :=
  batch_sound (part := window 70 5) (by decide +kernel)

theorem clear_70_6 : BlockClear (window 70 6) :=
  batch_sound (part := window 70 6) (by decide +kernel)

theorem clear_70_7 : BlockClear (window 70 7) :=
  batch_sound (part := window 70 7) (by decide +kernel)

theorem row_70 : RowDone 70 :=
  row_of_eight (r := 70)
    clear_70_0 clear_70_1 clear_70_2 clear_70_3
    clear_70_4 clear_70_5 clear_70_6 clear_70_7

#check widths_68
#check row_68
#check widths_70
#check row_70
#print axioms widths_68
#print axioms row_68
#print axioms widths_70
#print axioms row_70

end Binary73.F4Strip88K
