import Binary73.F1Check117
import Binary73.F1ETable117
import Binary73.F1Tables113
import Binary73.F1TableA117
import Binary73.F1TableB117
import Binary73.F1TableC117
import Binary73.F1TableD117
import Binary73.F1TableE117
import Binary73.F1TableF117
import Binary73.F1TableG117
import Binary73.F1TableH117

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan42_1a : groupOK es1a Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_1b : groupOK es1b Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_1c : groupOK es1c Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_1d : groupOK es1d Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_2a : groupOK es2a Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_2b : groupOK es2b Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_2c : groupOK es2c Binary73.F1E7.fs42 = true := by decide +kernel
theorem scan42_2d : groupOK es2d Binary73.F1E7.fs42 = true := by decide +kernel

theorem group42 : groupOK blocks.flatten Binary73.F1E7.fs42 = true :=
  join_blocks Binary73.F1E7.fs42 scan42_1a scan42_1b scan42_1c scan42_1d scan42_2a scan42_2b scan42_2c scan42_2d

theorem scan43_1a : groupOK es1a Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_1b : groupOK es1b Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_1c : groupOK es1c Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_1d : groupOK es1d Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_2a : groupOK es2a Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_2b : groupOK es2b Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_2c : groupOK es2c Binary73.F1E7.fs43 = true := by decide +kernel
theorem scan43_2d : groupOK es2d Binary73.F1E7.fs43 = true := by decide +kernel

theorem group43 : groupOK blocks.flatten Binary73.F1E7.fs43 = true :=
  join_blocks Binary73.F1E7.fs43 scan43_1a scan43_1b scan43_1c scan43_1d scan43_2a scan43_2b scan43_2c scan43_2d

theorem scan44_1a : groupOK es1a Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_1b : groupOK es1b Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_1c : groupOK es1c Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_1d : groupOK es1d Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_2a : groupOK es2a Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_2b : groupOK es2b Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_2c : groupOK es2c Binary73.F1E7.fs44 = true := by decide +kernel
theorem scan44_2d : groupOK es2d Binary73.F1E7.fs44 = true := by decide +kernel

theorem group44 : groupOK blocks.flatten Binary73.F1E7.fs44 = true :=
  join_blocks Binary73.F1E7.fs44 scan44_1a scan44_1b scan44_1c scan44_1d scan44_2a scan44_2b scan44_2c scan44_2d

theorem scan45_1a : groupOK es1a Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_1b : groupOK es1b Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_1c : groupOK es1c Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_1d : groupOK es1d Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_2a : groupOK es2a Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_2b : groupOK es2b Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_2c : groupOK es2c Binary73.F1E7.fs45 = true := by decide +kernel
theorem scan45_2d : groupOK es2d Binary73.F1E7.fs45 = true := by decide +kernel

theorem group45 : groupOK blocks.flatten Binary73.F1E7.fs45 = true :=
  join_blocks Binary73.F1E7.fs45 scan45_1a scan45_1b scan45_1c scan45_1d scan45_2a scan45_2b scan45_2c scan45_2d

#check Binary73.F1E6.scan42_1a
#check Binary73.F1E6.scan42_1b
#check Binary73.F1E6.scan42_1c
#check Binary73.F1E6.scan42_1d
#check Binary73.F1E6.scan42_2a
#check Binary73.F1E6.scan42_2b
#check Binary73.F1E6.scan42_2c
#check Binary73.F1E6.scan42_2d
#check Binary73.F1E6.group42
#check Binary73.F1E6.scan43_1a
#check Binary73.F1E6.scan43_1b
#check Binary73.F1E6.scan43_1c
#check Binary73.F1E6.scan43_1d
#check Binary73.F1E6.scan43_2a
#check Binary73.F1E6.scan43_2b
#check Binary73.F1E6.scan43_2c
#check Binary73.F1E6.scan43_2d
#check Binary73.F1E6.group43
#check Binary73.F1E6.scan44_1a
#check Binary73.F1E6.scan44_1b
#check Binary73.F1E6.scan44_1c
#check Binary73.F1E6.scan44_1d
#check Binary73.F1E6.scan44_2a
#check Binary73.F1E6.scan44_2b
#check Binary73.F1E6.scan44_2c
#check Binary73.F1E6.scan44_2d
#check Binary73.F1E6.group44
#check Binary73.F1E6.scan45_1a
#check Binary73.F1E6.scan45_1b
#check Binary73.F1E6.scan45_1c
#check Binary73.F1E6.scan45_1d
#check Binary73.F1E6.scan45_2a
#check Binary73.F1E6.scan45_2b
#check Binary73.F1E6.scan45_2c
#check Binary73.F1E6.scan45_2d
#check Binary73.F1E6.group45

#print axioms Binary73.F1E6.scan42_1a
#print axioms Binary73.F1E6.scan42_1b
#print axioms Binary73.F1E6.scan42_1c
#print axioms Binary73.F1E6.scan42_1d
#print axioms Binary73.F1E6.scan42_2a
#print axioms Binary73.F1E6.scan42_2b
#print axioms Binary73.F1E6.scan42_2c
#print axioms Binary73.F1E6.scan42_2d
#print axioms Binary73.F1E6.group42
#print axioms Binary73.F1E6.scan43_1a
#print axioms Binary73.F1E6.scan43_1b
#print axioms Binary73.F1E6.scan43_1c
#print axioms Binary73.F1E6.scan43_1d
#print axioms Binary73.F1E6.scan43_2a
#print axioms Binary73.F1E6.scan43_2b
#print axioms Binary73.F1E6.scan43_2c
#print axioms Binary73.F1E6.scan43_2d
#print axioms Binary73.F1E6.group43
#print axioms Binary73.F1E6.scan44_1a
#print axioms Binary73.F1E6.scan44_1b
#print axioms Binary73.F1E6.scan44_1c
#print axioms Binary73.F1E6.scan44_1d
#print axioms Binary73.F1E6.scan44_2a
#print axioms Binary73.F1E6.scan44_2b
#print axioms Binary73.F1E6.scan44_2c
#print axioms Binary73.F1E6.scan44_2d
#print axioms Binary73.F1E6.group44
#print axioms Binary73.F1E6.scan45_1a
#print axioms Binary73.F1E6.scan45_1b
#print axioms Binary73.F1E6.scan45_1c
#print axioms Binary73.F1E6.scan45_1d
#print axioms Binary73.F1E6.scan45_2a
#print axioms Binary73.F1E6.scan45_2b
#print axioms Binary73.F1E6.scan45_2c
#print axioms Binary73.F1E6.scan45_2d
#print axioms Binary73.F1E6.group45

end Binary73.F1E6
