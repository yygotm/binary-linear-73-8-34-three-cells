import Binary73.F4Initial91

namespace Binary73.F4T2

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem pass_34_0 : bandOK 34 0 = true := by decide +kernel

theorem pass_34_1 : bandOK 34 1 = true := by decide +kernel

theorem pass_34_2 : bandOK 34 2 = true := by decide +kernel

theorem pass_34_3 : bandOK 34 3 = true := by decide +kernel

theorem pass_34_4 : bandOK 34 4 = true := by decide +kernel

theorem pass_34_5 : bandOK 34 5 = true := by decide +kernel

theorem pass_34_6 : bandOK 34 6 = true := by decide +kernel

theorem pass_34_7 : bandOK 34 7 = true := by decide +kernel

theorem row_34 : ByRow 34 :=
  combine pass_34_0 pass_34_1 pass_34_2 pass_34_3 pass_34_4 pass_34_5 pass_34_6 pass_34_7

theorem pass_35_0 : bandOK 35 0 = true := by decide +kernel

theorem pass_35_1 : bandOK 35 1 = true := by decide +kernel

theorem pass_35_2 : bandOK 35 2 = true := by decide +kernel

theorem pass_35_3 : bandOK 35 3 = true := by decide +kernel

theorem pass_35_4 : bandOK 35 4 = true := by decide +kernel

theorem pass_35_5 : bandOK 35 5 = true := by decide +kernel

theorem pass_35_6 : bandOK 35 6 = true := by decide +kernel

theorem pass_35_7 : bandOK 35 7 = true := by decide +kernel

theorem row_35 : ByRow 35 :=
  combine pass_35_0 pass_35_1 pass_35_2 pass_35_3 pass_35_4 pass_35_5 pass_35_6 pass_35_7

theorem pass_40_0 : bandOK 40 0 = true := by decide +kernel

theorem pass_40_1 : bandOK 40 1 = true := by decide +kernel

theorem pass_40_2 : bandOK 40 2 = true := by decide +kernel

theorem pass_40_3 : bandOK 40 3 = true := by decide +kernel

theorem pass_40_4 : bandOK 40 4 = true := by decide +kernel

theorem pass_40_5 : bandOK 40 5 = true := by decide +kernel

theorem pass_40_6 : bandOK 40 6 = true := by decide +kernel

theorem pass_40_7 : bandOK 40 7 = true := by decide +kernel

theorem row_40 : ByRow 40 :=
  combine pass_40_0 pass_40_1 pass_40_2 pass_40_3 pass_40_4 pass_40_5 pass_40_6 pass_40_7

theorem pass_41_0 : bandOK 41 0 = true := by decide +kernel

theorem pass_41_1 : bandOK 41 1 = true := by decide +kernel

theorem pass_41_2 : bandOK 41 2 = true := by decide +kernel

theorem pass_41_3 : bandOK 41 3 = true := by decide +kernel

theorem pass_41_4 : bandOK 41 4 = true := by decide +kernel

theorem pass_41_5 : bandOK 41 5 = true := by decide +kernel

theorem pass_41_6 : bandOK 41 6 = true := by decide +kernel

theorem pass_41_7 : bandOK 41 7 = true := by decide +kernel

theorem row_41 : ByRow 41 :=
  combine pass_41_0 pass_41_1 pass_41_2 pass_41_3 pass_41_4 pass_41_5 pass_41_6 pass_41_7

theorem pass_42_0 : bandOK 42 0 = true := by decide +kernel

theorem pass_42_1 : bandOK 42 1 = true := by decide +kernel

theorem pass_42_2 : bandOK 42 2 = true := by decide +kernel

theorem pass_42_3 : bandOK 42 3 = true := by decide +kernel

theorem pass_42_4 : bandOK 42 4 = true := by decide +kernel

theorem pass_42_5 : bandOK 42 5 = true := by decide +kernel

theorem pass_42_6 : bandOK 42 6 = true := by decide +kernel

theorem pass_42_7 : bandOK 42 7 = true := by decide +kernel

theorem row_42 : ByRow 42 :=
  combine pass_42_0 pass_42_1 pass_42_2 pass_42_3 pass_42_4 pass_42_5 pass_42_6 pass_42_7

theorem pass_43_0 : bandOK 43 0 = true := by decide +kernel

theorem pass_43_1 : bandOK 43 1 = true := by decide +kernel

theorem pass_43_2 : bandOK 43 2 = true := by decide +kernel

theorem pass_43_3 : bandOK 43 3 = true := by decide +kernel

theorem pass_43_4 : bandOK 43 4 = true := by decide +kernel

theorem pass_43_5 : bandOK 43 5 = true := by decide +kernel

theorem pass_43_6 : bandOK 43 6 = true := by decide +kernel

theorem pass_43_7 : bandOK 43 7 = true := by decide +kernel

theorem row_43 : ByRow 43 :=
  combine pass_43_0 pass_43_1 pass_43_2 pass_43_3 pass_43_4 pass_43_5 pass_43_6 pass_43_7


#check row_34
#check row_35
#check row_40
#check row_41
#check row_42
#check row_43
#print axioms row_34
#print axioms row_35
#print axioms row_40
#print axioms row_41
#print axioms row_42
#print axioms row_43

end Binary73.F4T2
