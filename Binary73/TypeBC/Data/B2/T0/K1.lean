import Binary73.TypeBC.Data.B2.T0.Common

namespace Binary73.TypeBC.Data.B2.T0
open Model Refine Vec RowTab

theorem c10 : enumF p T ms 15 1 2 0 = true := by decide +kernel
theorem c11 : enumF p T ms 15 1 1 0 = true := by decide +kernel
theorem c12 : enumF p T ms 15 1 0 0 = true := by decide +kernel

end Binary73.TypeBC.Data.B2.T0
