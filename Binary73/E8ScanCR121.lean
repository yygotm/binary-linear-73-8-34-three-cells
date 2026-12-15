import Binary73.E8Check121
import Binary73.E8ETable121
import Binary73.E5TableC118
import Binary73.E8TableA121
import Binary73.E8TableB121
import Binary73.E8TableC121
import Binary73.E8TableD121
import Binary73.E8TableE121
import Binary73.E8TableF121
import Binary73.E8TableG121
import Binary73.E8TableH121

namespace Binary73.E8T0
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan2_4_0L : groupOK es0L Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_0R : groupOK es0R Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_1L : groupOK es1L Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_1R : groupOK es1R Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_2L : groupOK es2L Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_2R : groupOK es2R Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_3L : groupOK es3L Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_3R : groupOK es3R Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_4L : groupOK es4L Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_4R : groupOK es4R Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_5L : groupOK es5L Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_5R : groupOK es5R Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_6L : groupOK es6L Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_6R : groupOK es6R Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_7L : groupOK es7L Binary73.E5T3.fs2_4 = true := by decide +kernel
theorem scan2_4_7R : groupOK es7R Binary73.E5T3.fs2_4 = true := by decide +kernel

theorem group2_4 : groupOK blocks.flatten Binary73.E5T3.fs2_4 = true :=
  join_blocks Binary73.E5T3.fs2_4
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs2_4) scan2_4_0L scan2_4_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs2_4) scan2_4_1L scan2_4_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs2_4) scan2_4_2L scan2_4_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs2_4) scan2_4_3L scan2_4_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs2_4) scan2_4_4L scan2_4_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs2_4) scan2_4_5L scan2_4_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs2_4) scan2_4_6L scan2_4_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs2_4) scan2_4_7L scan2_4_7R)

theorem scan2_5_0L : groupOK es0L Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_0R : groupOK es0R Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_1L : groupOK es1L Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_1R : groupOK es1R Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_2L : groupOK es2L Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_2R : groupOK es2R Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_3L : groupOK es3L Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_3R : groupOK es3R Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_4L : groupOK es4L Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_4R : groupOK es4R Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_5L : groupOK es5L Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_5R : groupOK es5R Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_6L : groupOK es6L Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_6R : groupOK es6R Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_7L : groupOK es7L Binary73.E5T3.fs2_5 = true := by decide +kernel
theorem scan2_5_7R : groupOK es7R Binary73.E5T3.fs2_5 = true := by decide +kernel

theorem group2_5 : groupOK blocks.flatten Binary73.E5T3.fs2_5 = true :=
  join_blocks Binary73.E5T3.fs2_5
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs2_5) scan2_5_0L scan2_5_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs2_5) scan2_5_1L scan2_5_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs2_5) scan2_5_2L scan2_5_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs2_5) scan2_5_3L scan2_5_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs2_5) scan2_5_4L scan2_5_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs2_5) scan2_5_5L scan2_5_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs2_5) scan2_5_6L scan2_5_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs2_5) scan2_5_7L scan2_5_7R)

theorem scan2_6_0L : groupOK es0L Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_0R : groupOK es0R Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_1L : groupOK es1L Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_1R : groupOK es1R Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_2L : groupOK es2L Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_2R : groupOK es2R Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_3L : groupOK es3L Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_3R : groupOK es3R Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_4L : groupOK es4L Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_4R : groupOK es4R Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_5L : groupOK es5L Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_5R : groupOK es5R Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_6L : groupOK es6L Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_6R : groupOK es6R Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_7L : groupOK es7L Binary73.E5T3.fs2_6 = true := by decide +kernel
theorem scan2_6_7R : groupOK es7R Binary73.E5T3.fs2_6 = true := by decide +kernel

theorem group2_6 : groupOK blocks.flatten Binary73.E5T3.fs2_6 = true :=
  join_blocks Binary73.E5T3.fs2_6
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs2_6) scan2_6_0L scan2_6_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs2_6) scan2_6_1L scan2_6_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs2_6) scan2_6_2L scan2_6_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs2_6) scan2_6_3L scan2_6_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs2_6) scan2_6_4L scan2_6_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs2_6) scan2_6_5L scan2_6_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs2_6) scan2_6_6L scan2_6_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs2_6) scan2_6_7L scan2_6_7R)

theorem scan2_7_0L : groupOK es0L Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_0R : groupOK es0R Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_1L : groupOK es1L Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_1R : groupOK es1R Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_2L : groupOK es2L Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_2R : groupOK es2R Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_3L : groupOK es3L Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_3R : groupOK es3R Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_4L : groupOK es4L Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_4R : groupOK es4R Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_5L : groupOK es5L Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_5R : groupOK es5R Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_6L : groupOK es6L Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_6R : groupOK es6R Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_7L : groupOK es7L Binary73.E5T3.fs2_7 = true := by decide +kernel
theorem scan2_7_7R : groupOK es7R Binary73.E5T3.fs2_7 = true := by decide +kernel

theorem group2_7 : groupOK blocks.flatten Binary73.E5T3.fs2_7 = true :=
  join_blocks Binary73.E5T3.fs2_7
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs2_7) scan2_7_0L scan2_7_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs2_7) scan2_7_1L scan2_7_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs2_7) scan2_7_2L scan2_7_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs2_7) scan2_7_3L scan2_7_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs2_7) scan2_7_4L scan2_7_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs2_7) scan2_7_5L scan2_7_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs2_7) scan2_7_6L scan2_7_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs2_7) scan2_7_7L scan2_7_7R)

#check Binary73.E8T0.scan2_4_0L
#check Binary73.E8T0.scan2_4_0R
#check Binary73.E8T0.scan2_4_1L
#check Binary73.E8T0.scan2_4_1R
#check Binary73.E8T0.scan2_4_2L
#check Binary73.E8T0.scan2_4_2R
#check Binary73.E8T0.scan2_4_3L
#check Binary73.E8T0.scan2_4_3R
#check Binary73.E8T0.scan2_4_4L
#check Binary73.E8T0.scan2_4_4R
#check Binary73.E8T0.scan2_4_5L
#check Binary73.E8T0.scan2_4_5R
#check Binary73.E8T0.scan2_4_6L
#check Binary73.E8T0.scan2_4_6R
#check Binary73.E8T0.scan2_4_7L
#check Binary73.E8T0.scan2_4_7R
#check Binary73.E8T0.group2_4
#check Binary73.E8T0.scan2_5_0L
#check Binary73.E8T0.scan2_5_0R
#check Binary73.E8T0.scan2_5_1L
#check Binary73.E8T0.scan2_5_1R
#check Binary73.E8T0.scan2_5_2L
#check Binary73.E8T0.scan2_5_2R
#check Binary73.E8T0.scan2_5_3L
#check Binary73.E8T0.scan2_5_3R
#check Binary73.E8T0.scan2_5_4L
#check Binary73.E8T0.scan2_5_4R
#check Binary73.E8T0.scan2_5_5L
#check Binary73.E8T0.scan2_5_5R
#check Binary73.E8T0.scan2_5_6L
#check Binary73.E8T0.scan2_5_6R
#check Binary73.E8T0.scan2_5_7L
#check Binary73.E8T0.scan2_5_7R
#check Binary73.E8T0.group2_5
#check Binary73.E8T0.scan2_6_0L
#check Binary73.E8T0.scan2_6_0R
#check Binary73.E8T0.scan2_6_1L
#check Binary73.E8T0.scan2_6_1R
#check Binary73.E8T0.scan2_6_2L
#check Binary73.E8T0.scan2_6_2R
#check Binary73.E8T0.scan2_6_3L
#check Binary73.E8T0.scan2_6_3R
#check Binary73.E8T0.scan2_6_4L
#check Binary73.E8T0.scan2_6_4R
#check Binary73.E8T0.scan2_6_5L
#check Binary73.E8T0.scan2_6_5R
#check Binary73.E8T0.scan2_6_6L
#check Binary73.E8T0.scan2_6_6R
#check Binary73.E8T0.scan2_6_7L
#check Binary73.E8T0.scan2_6_7R
#check Binary73.E8T0.group2_6
#check Binary73.E8T0.scan2_7_0L
#check Binary73.E8T0.scan2_7_0R
#check Binary73.E8T0.scan2_7_1L
#check Binary73.E8T0.scan2_7_1R
#check Binary73.E8T0.scan2_7_2L
#check Binary73.E8T0.scan2_7_2R
#check Binary73.E8T0.scan2_7_3L
#check Binary73.E8T0.scan2_7_3R
#check Binary73.E8T0.scan2_7_4L
#check Binary73.E8T0.scan2_7_4R
#check Binary73.E8T0.scan2_7_5L
#check Binary73.E8T0.scan2_7_5R
#check Binary73.E8T0.scan2_7_6L
#check Binary73.E8T0.scan2_7_6R
#check Binary73.E8T0.scan2_7_7L
#check Binary73.E8T0.scan2_7_7R
#check Binary73.E8T0.group2_7

#print axioms Binary73.E8T0.scan2_4_0L
#print axioms Binary73.E8T0.scan2_4_0R
#print axioms Binary73.E8T0.scan2_4_1L
#print axioms Binary73.E8T0.scan2_4_1R
#print axioms Binary73.E8T0.scan2_4_2L
#print axioms Binary73.E8T0.scan2_4_2R
#print axioms Binary73.E8T0.scan2_4_3L
#print axioms Binary73.E8T0.scan2_4_3R
#print axioms Binary73.E8T0.scan2_4_4L
#print axioms Binary73.E8T0.scan2_4_4R
#print axioms Binary73.E8T0.scan2_4_5L
#print axioms Binary73.E8T0.scan2_4_5R
#print axioms Binary73.E8T0.scan2_4_6L
#print axioms Binary73.E8T0.scan2_4_6R
#print axioms Binary73.E8T0.scan2_4_7L
#print axioms Binary73.E8T0.scan2_4_7R
#print axioms Binary73.E8T0.group2_4
#print axioms Binary73.E8T0.scan2_5_0L
#print axioms Binary73.E8T0.scan2_5_0R
#print axioms Binary73.E8T0.scan2_5_1L
#print axioms Binary73.E8T0.scan2_5_1R
#print axioms Binary73.E8T0.scan2_5_2L
#print axioms Binary73.E8T0.scan2_5_2R
#print axioms Binary73.E8T0.scan2_5_3L
#print axioms Binary73.E8T0.scan2_5_3R
#print axioms Binary73.E8T0.scan2_5_4L
#print axioms Binary73.E8T0.scan2_5_4R
#print axioms Binary73.E8T0.scan2_5_5L
#print axioms Binary73.E8T0.scan2_5_5R
#print axioms Binary73.E8T0.scan2_5_6L
#print axioms Binary73.E8T0.scan2_5_6R
#print axioms Binary73.E8T0.scan2_5_7L
#print axioms Binary73.E8T0.scan2_5_7R
#print axioms Binary73.E8T0.group2_5
#print axioms Binary73.E8T0.scan2_6_0L
#print axioms Binary73.E8T0.scan2_6_0R
#print axioms Binary73.E8T0.scan2_6_1L
#print axioms Binary73.E8T0.scan2_6_1R
#print axioms Binary73.E8T0.scan2_6_2L
#print axioms Binary73.E8T0.scan2_6_2R
#print axioms Binary73.E8T0.scan2_6_3L
#print axioms Binary73.E8T0.scan2_6_3R
#print axioms Binary73.E8T0.scan2_6_4L
#print axioms Binary73.E8T0.scan2_6_4R
#print axioms Binary73.E8T0.scan2_6_5L
#print axioms Binary73.E8T0.scan2_6_5R
#print axioms Binary73.E8T0.scan2_6_6L
#print axioms Binary73.E8T0.scan2_6_6R
#print axioms Binary73.E8T0.scan2_6_7L
#print axioms Binary73.E8T0.scan2_6_7R
#print axioms Binary73.E8T0.group2_6
#print axioms Binary73.E8T0.scan2_7_0L
#print axioms Binary73.E8T0.scan2_7_0R
#print axioms Binary73.E8T0.scan2_7_1L
#print axioms Binary73.E8T0.scan2_7_1R
#print axioms Binary73.E8T0.scan2_7_2L
#print axioms Binary73.E8T0.scan2_7_2R
#print axioms Binary73.E8T0.scan2_7_3L
#print axioms Binary73.E8T0.scan2_7_3R
#print axioms Binary73.E8T0.scan2_7_4L
#print axioms Binary73.E8T0.scan2_7_4R
#print axioms Binary73.E8T0.scan2_7_5L
#print axioms Binary73.E8T0.scan2_7_5R
#print axioms Binary73.E8T0.scan2_7_6L
#print axioms Binary73.E8T0.scan2_7_6R
#print axioms Binary73.E8T0.scan2_7_7L
#print axioms Binary73.E8T0.scan2_7_7R
#print axioms Binary73.E8T0.group2_7

end Binary73.E8T0
