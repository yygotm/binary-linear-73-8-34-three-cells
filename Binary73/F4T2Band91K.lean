import Binary73.F4Initial91

namespace Binary73.F4T2

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem pass_90_0 : bandOK 90 0 = true := by decide +kernel

theorem pass_90_1 : bandOK 90 1 = true := by decide +kernel

theorem pass_90_2 : bandOK 90 2 = true := by decide +kernel

theorem pass_90_3 : bandOK 90 3 = true := by decide +kernel

theorem pass_90_4 : bandOK 90 4 = true := by decide +kernel

theorem pass_90_5 : bandOK 90 5 = true := by decide +kernel

theorem pass_90_6 : bandOK 90 6 = true := by decide +kernel

theorem pass_90_7 : bandOK 90 7 = true := by decide +kernel

theorem row_90 : ByRow 90 :=
  combine pass_90_0 pass_90_1 pass_90_2 pass_90_3 pass_90_4 pass_90_5 pass_90_6 pass_90_7

theorem pass_91_0 : bandOK 91 0 = true := by decide +kernel

theorem pass_91_1 : bandOK 91 1 = true := by decide +kernel

theorem pass_91_2 : bandOK 91 2 = true := by decide +kernel

theorem pass_91_3 : bandOK 91 3 = true := by decide +kernel

theorem pass_91_4 : bandOK 91 4 = true := by decide +kernel

theorem pass_91_5 : bandOK 91 5 = true := by decide +kernel

theorem pass_91_6 : bandOK 91 6 = true := by decide +kernel

theorem pass_91_7 : bandOK 91 7 = true := by decide +kernel

theorem row_91 : ByRow 91 :=
  combine pass_91_0 pass_91_1 pass_91_2 pass_91_3 pass_91_4 pass_91_5 pass_91_6 pass_91_7

theorem pass_134_0 : bandOK 134 0 = true := by decide +kernel

theorem pass_134_1 : bandOK 134 1 = true := by decide +kernel

theorem pass_134_2 : bandOK 134 2 = true := by decide +kernel

theorem pass_134_3 : bandOK 134 3 = true := by decide +kernel

theorem pass_134_4 : bandOK 134 4 = true := by decide +kernel

theorem pass_134_5 : bandOK 134 5 = true := by decide +kernel

theorem pass_134_6 : bandOK 134 6 = true := by decide +kernel

theorem pass_134_7 : bandOK 134 7 = true := by decide +kernel

theorem row_134 : ByRow 134 :=
  combine pass_134_0 pass_134_1 pass_134_2 pass_134_3 pass_134_4 pass_134_5 pass_134_6 pass_134_7

theorem pass_139_0 : bandOK 139 0 = true := by decide +kernel

theorem pass_139_1 : bandOK 139 1 = true := by decide +kernel

theorem pass_139_2 : bandOK 139 2 = true := by decide +kernel

theorem pass_139_3 : bandOK 139 3 = true := by decide +kernel

theorem pass_139_4 : bandOK 139 4 = true := by decide +kernel

theorem pass_139_5 : bandOK 139 5 = true := by decide +kernel

theorem pass_139_6 : bandOK 139 6 = true := by decide +kernel

theorem pass_139_7 : bandOK 139 7 = true := by decide +kernel

theorem row_139 : ByRow 139 :=
  combine pass_139_0 pass_139_1 pass_139_2 pass_139_3 pass_139_4 pass_139_5 pass_139_6 pass_139_7


#check row_90
#check row_91
#check row_134
#check row_139
#print axioms row_90
#print axioms row_91
#print axioms row_134
#print axioms row_139

end Binary73.F4T2
