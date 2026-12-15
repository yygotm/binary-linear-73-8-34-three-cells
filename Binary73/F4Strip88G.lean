import Binary73.F4Window88

namespace Binary73.F4Strip88G
open F4Blocks84 F4Reps87 F4Heavy88 F4Window88

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem widths_42 : widths 42 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_42_0 : BlockClear (window 42 0) :=
  batch_sound (part := window 42 0) (by decide +kernel)

theorem clear_42_1 : BlockClear (window 42 1) :=
  batch_sound (part := window 42 1) (by decide +kernel)

theorem clear_42_2 : BlockClear (window 42 2) :=
  batch_sound (part := window 42 2) (by decide +kernel)

theorem clear_42_3 : BlockClear (window 42 3) :=
  batch_sound (part := window 42 3) (by decide +kernel)

theorem clear_42_4 : BlockClear (window 42 4) :=
  batch_sound (part := window 42 4) (by decide +kernel)

theorem clear_42_5 : BlockClear (window 42 5) :=
  batch_sound (part := window 42 5) (by decide +kernel)

theorem clear_42_6 : BlockClear (window 42 6) :=
  batch_sound (part := window 42 6) (by decide +kernel)

theorem clear_42_7 : BlockClear (window 42 7) :=
  batch_sound (part := window 42 7) (by decide +kernel)

theorem row_42 : RowDone 42 :=
  row_of_eight (r := 42)
    clear_42_0 clear_42_1 clear_42_2 clear_42_3
    clear_42_4 clear_42_5 clear_42_6 clear_42_7

theorem widths_58 : widths 58 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_58_0 : BlockClear (window 58 0) :=
  batch_sound (part := window 58 0) (by decide +kernel)

theorem clear_58_1 : BlockClear (window 58 1) :=
  batch_sound (part := window 58 1) (by decide +kernel)

theorem clear_58_2 : BlockClear (window 58 2) :=
  batch_sound (part := window 58 2) (by decide +kernel)

theorem clear_58_3 : BlockClear (window 58 3) :=
  batch_sound (part := window 58 3) (by decide +kernel)

theorem clear_58_4 : BlockClear (window 58 4) :=
  batch_sound (part := window 58 4) (by decide +kernel)

theorem clear_58_5 : BlockClear (window 58 5) :=
  batch_sound (part := window 58 5) (by decide +kernel)

theorem clear_58_6 : BlockClear (window 58 6) :=
  batch_sound (part := window 58 6) (by decide +kernel)

theorem clear_58_7 : BlockClear (window 58 7) :=
  batch_sound (part := window 58 7) (by decide +kernel)

theorem row_58 : RowDone 58 :=
  row_of_eight (r := 58)
    clear_58_0 clear_58_1 clear_58_2 clear_58_3
    clear_58_4 clear_58_5 clear_58_6 clear_58_7

theorem widths_90 : widths 90 = [128,128,128,128,128,128,128,128] := by
  decide +kernel

theorem clear_90_0 : BlockClear (window 90 0) :=
  batch_sound (part := window 90 0) (by decide +kernel)

theorem clear_90_1 : BlockClear (window 90 1) :=
  batch_sound (part := window 90 1) (by decide +kernel)

theorem clear_90_2 : BlockClear (window 90 2) :=
  batch_sound (part := window 90 2) (by decide +kernel)

theorem clear_90_3 : BlockClear (window 90 3) :=
  batch_sound (part := window 90 3) (by decide +kernel)

theorem clear_90_4 : BlockClear (window 90 4) :=
  batch_sound (part := window 90 4) (by decide +kernel)

theorem clear_90_5 : BlockClear (window 90 5) :=
  batch_sound (part := window 90 5) (by decide +kernel)

theorem clear_90_6 : BlockClear (window 90 6) :=
  batch_sound (part := window 90 6) (by decide +kernel)

theorem clear_90_7 : BlockClear (window 90 7) :=
  batch_sound (part := window 90 7) (by decide +kernel)

theorem row_90 : RowDone 90 :=
  row_of_eight (r := 90)
    clear_90_0 clear_90_1 clear_90_2 clear_90_3
    clear_90_4 clear_90_5 clear_90_6 clear_90_7

#check widths_42
#check row_42
#check widths_58
#check row_58
#check widths_90
#check row_90
#print axioms widths_42
#print axioms row_42
#print axioms widths_58
#print axioms row_58
#print axioms widths_90
#print axioms row_90

end Binary73.F4Strip88G
