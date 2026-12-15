import Binary73.E7Check120
import Binary73.E7ETable120
import Binary73.E5TableE118
import Binary73.E7TableA120
import Binary73.E7TableB120
import Binary73.E7TableC120
import Binary73.E7TableD120
import Binary73.E7TableE120
import Binary73.E7TableF120
import Binary73.E7TableG120
import Binary73.E7TableH120

namespace Binary73.E7T1
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem scan4_5_0L : groupOK es0L Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_0R : groupOK es0R Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_1L : groupOK es1L Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_1R : groupOK es1R Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_2L : groupOK es2L Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_2R : groupOK es2R Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_3L : groupOK es3L Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_3R : groupOK es3R Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_4L : groupOK es4L Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_4R : groupOK es4R Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_5L : groupOK es5L Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_5R : groupOK es5R Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_6L : groupOK es6L Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_6R : groupOK es6R Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_7L : groupOK es7L Binary73.E5T3.fs4_5 = true := by decide +kernel
theorem scan4_5_7R : groupOK es7R Binary73.E5T3.fs4_5 = true := by decide +kernel

theorem group4_5 : groupOK blocks.flatten Binary73.E5T3.fs4_5 = true :=
  join_blocks Binary73.E5T3.fs4_5
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs4_5) scan4_5_0L scan4_5_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs4_5) scan4_5_1L scan4_5_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs4_5) scan4_5_2L scan4_5_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs4_5) scan4_5_3L scan4_5_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs4_5) scan4_5_4L scan4_5_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs4_5) scan4_5_5L scan4_5_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs4_5) scan4_5_6L scan4_5_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs4_5) scan4_5_7L scan4_5_7R)

theorem scan4_6_0L : groupOK es0L Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_0R : groupOK es0R Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_1L : groupOK es1L Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_1R : groupOK es1R Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_2L : groupOK es2L Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_2R : groupOK es2R Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_3L : groupOK es3L Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_3R : groupOK es3R Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_4L : groupOK es4L Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_4R : groupOK es4R Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_5L : groupOK es5L Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_5R : groupOK es5R Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_6L : groupOK es6L Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_6R : groupOK es6R Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_7L : groupOK es7L Binary73.E5T3.fs4_6 = true := by decide +kernel
theorem scan4_6_7R : groupOK es7R Binary73.E5T3.fs4_6 = true := by decide +kernel

theorem group4_6 : groupOK blocks.flatten Binary73.E5T3.fs4_6 = true :=
  join_blocks Binary73.E5T3.fs4_6
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs4_6) scan4_6_0L scan4_6_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs4_6) scan4_6_1L scan4_6_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs4_6) scan4_6_2L scan4_6_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs4_6) scan4_6_3L scan4_6_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs4_6) scan4_6_4L scan4_6_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs4_6) scan4_6_5L scan4_6_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs4_6) scan4_6_6L scan4_6_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs4_6) scan4_6_7L scan4_6_7R)

theorem scan4_7_0L : groupOK es0L Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_0R : groupOK es0R Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_1L : groupOK es1L Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_1R : groupOK es1R Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_2L : groupOK es2L Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_2R : groupOK es2R Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_3L : groupOK es3L Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_3R : groupOK es3R Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_4L : groupOK es4L Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_4R : groupOK es4R Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_5L : groupOK es5L Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_5R : groupOK es5R Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_6L : groupOK es6L Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_6R : groupOK es6R Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_7L : groupOK es7L Binary73.E5T3.fs4_7 = true := by decide +kernel
theorem scan4_7_7R : groupOK es7R Binary73.E5T3.fs4_7 = true := by decide +kernel

theorem group4_7 : groupOK blocks.flatten Binary73.E5T3.fs4_7 = true :=
  join_blocks Binary73.E5T3.fs4_7
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs4_7) scan4_7_0L scan4_7_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs4_7) scan4_7_1L scan4_7_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs4_7) scan4_7_2L scan4_7_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs4_7) scan4_7_3L scan4_7_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs4_7) scan4_7_4L scan4_7_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs4_7) scan4_7_5L scan4_7_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs4_7) scan4_7_6L scan4_7_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs4_7) scan4_7_7L scan4_7_7R)

theorem scan4_8_0L : groupOK es0L Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_0R : groupOK es0R Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_1L : groupOK es1L Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_1R : groupOK es1R Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_2L : groupOK es2L Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_2R : groupOK es2R Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_3L : groupOK es3L Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_3R : groupOK es3R Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_4L : groupOK es4L Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_4R : groupOK es4R Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_5L : groupOK es5L Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_5R : groupOK es5R Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_6L : groupOK es6L Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_6R : groupOK es6R Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_7L : groupOK es7L Binary73.E5T3.fs4_8 = true := by decide +kernel
theorem scan4_8_7R : groupOK es7R Binary73.E5T3.fs4_8 = true := by decide +kernel

theorem group4_8 : groupOK blocks.flatten Binary73.E5T3.fs4_8 = true :=
  join_blocks Binary73.E5T3.fs4_8
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs4_8) scan4_8_0L scan4_8_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs4_8) scan4_8_1L scan4_8_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs4_8) scan4_8_2L scan4_8_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs4_8) scan4_8_3L scan4_8_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs4_8) scan4_8_4L scan4_8_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs4_8) scan4_8_5L scan4_8_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs4_8) scan4_8_6L scan4_8_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs4_8) scan4_8_7L scan4_8_7R)

#check Binary73.E7T1.scan4_5_0L
#check Binary73.E7T1.scan4_5_0R
#check Binary73.E7T1.scan4_5_1L
#check Binary73.E7T1.scan4_5_1R
#check Binary73.E7T1.scan4_5_2L
#check Binary73.E7T1.scan4_5_2R
#check Binary73.E7T1.scan4_5_3L
#check Binary73.E7T1.scan4_5_3R
#check Binary73.E7T1.scan4_5_4L
#check Binary73.E7T1.scan4_5_4R
#check Binary73.E7T1.scan4_5_5L
#check Binary73.E7T1.scan4_5_5R
#check Binary73.E7T1.scan4_5_6L
#check Binary73.E7T1.scan4_5_6R
#check Binary73.E7T1.scan4_5_7L
#check Binary73.E7T1.scan4_5_7R
#check Binary73.E7T1.group4_5
#check Binary73.E7T1.scan4_6_0L
#check Binary73.E7T1.scan4_6_0R
#check Binary73.E7T1.scan4_6_1L
#check Binary73.E7T1.scan4_6_1R
#check Binary73.E7T1.scan4_6_2L
#check Binary73.E7T1.scan4_6_2R
#check Binary73.E7T1.scan4_6_3L
#check Binary73.E7T1.scan4_6_3R
#check Binary73.E7T1.scan4_6_4L
#check Binary73.E7T1.scan4_6_4R
#check Binary73.E7T1.scan4_6_5L
#check Binary73.E7T1.scan4_6_5R
#check Binary73.E7T1.scan4_6_6L
#check Binary73.E7T1.scan4_6_6R
#check Binary73.E7T1.scan4_6_7L
#check Binary73.E7T1.scan4_6_7R
#check Binary73.E7T1.group4_6
#check Binary73.E7T1.scan4_7_0L
#check Binary73.E7T1.scan4_7_0R
#check Binary73.E7T1.scan4_7_1L
#check Binary73.E7T1.scan4_7_1R
#check Binary73.E7T1.scan4_7_2L
#check Binary73.E7T1.scan4_7_2R
#check Binary73.E7T1.scan4_7_3L
#check Binary73.E7T1.scan4_7_3R
#check Binary73.E7T1.scan4_7_4L
#check Binary73.E7T1.scan4_7_4R
#check Binary73.E7T1.scan4_7_5L
#check Binary73.E7T1.scan4_7_5R
#check Binary73.E7T1.scan4_7_6L
#check Binary73.E7T1.scan4_7_6R
#check Binary73.E7T1.scan4_7_7L
#check Binary73.E7T1.scan4_7_7R
#check Binary73.E7T1.group4_7
#check Binary73.E7T1.scan4_8_0L
#check Binary73.E7T1.scan4_8_0R
#check Binary73.E7T1.scan4_8_1L
#check Binary73.E7T1.scan4_8_1R
#check Binary73.E7T1.scan4_8_2L
#check Binary73.E7T1.scan4_8_2R
#check Binary73.E7T1.scan4_8_3L
#check Binary73.E7T1.scan4_8_3R
#check Binary73.E7T1.scan4_8_4L
#check Binary73.E7T1.scan4_8_4R
#check Binary73.E7T1.scan4_8_5L
#check Binary73.E7T1.scan4_8_5R
#check Binary73.E7T1.scan4_8_6L
#check Binary73.E7T1.scan4_8_6R
#check Binary73.E7T1.scan4_8_7L
#check Binary73.E7T1.scan4_8_7R
#check Binary73.E7T1.group4_8

#print axioms Binary73.E7T1.scan4_5_0L
#print axioms Binary73.E7T1.scan4_5_0R
#print axioms Binary73.E7T1.scan4_5_1L
#print axioms Binary73.E7T1.scan4_5_1R
#print axioms Binary73.E7T1.scan4_5_2L
#print axioms Binary73.E7T1.scan4_5_2R
#print axioms Binary73.E7T1.scan4_5_3L
#print axioms Binary73.E7T1.scan4_5_3R
#print axioms Binary73.E7T1.scan4_5_4L
#print axioms Binary73.E7T1.scan4_5_4R
#print axioms Binary73.E7T1.scan4_5_5L
#print axioms Binary73.E7T1.scan4_5_5R
#print axioms Binary73.E7T1.scan4_5_6L
#print axioms Binary73.E7T1.scan4_5_6R
#print axioms Binary73.E7T1.scan4_5_7L
#print axioms Binary73.E7T1.scan4_5_7R
#print axioms Binary73.E7T1.group4_5
#print axioms Binary73.E7T1.scan4_6_0L
#print axioms Binary73.E7T1.scan4_6_0R
#print axioms Binary73.E7T1.scan4_6_1L
#print axioms Binary73.E7T1.scan4_6_1R
#print axioms Binary73.E7T1.scan4_6_2L
#print axioms Binary73.E7T1.scan4_6_2R
#print axioms Binary73.E7T1.scan4_6_3L
#print axioms Binary73.E7T1.scan4_6_3R
#print axioms Binary73.E7T1.scan4_6_4L
#print axioms Binary73.E7T1.scan4_6_4R
#print axioms Binary73.E7T1.scan4_6_5L
#print axioms Binary73.E7T1.scan4_6_5R
#print axioms Binary73.E7T1.scan4_6_6L
#print axioms Binary73.E7T1.scan4_6_6R
#print axioms Binary73.E7T1.scan4_6_7L
#print axioms Binary73.E7T1.scan4_6_7R
#print axioms Binary73.E7T1.group4_6
#print axioms Binary73.E7T1.scan4_7_0L
#print axioms Binary73.E7T1.scan4_7_0R
#print axioms Binary73.E7T1.scan4_7_1L
#print axioms Binary73.E7T1.scan4_7_1R
#print axioms Binary73.E7T1.scan4_7_2L
#print axioms Binary73.E7T1.scan4_7_2R
#print axioms Binary73.E7T1.scan4_7_3L
#print axioms Binary73.E7T1.scan4_7_3R
#print axioms Binary73.E7T1.scan4_7_4L
#print axioms Binary73.E7T1.scan4_7_4R
#print axioms Binary73.E7T1.scan4_7_5L
#print axioms Binary73.E7T1.scan4_7_5R
#print axioms Binary73.E7T1.scan4_7_6L
#print axioms Binary73.E7T1.scan4_7_6R
#print axioms Binary73.E7T1.scan4_7_7L
#print axioms Binary73.E7T1.scan4_7_7R
#print axioms Binary73.E7T1.group4_7
#print axioms Binary73.E7T1.scan4_8_0L
#print axioms Binary73.E7T1.scan4_8_0R
#print axioms Binary73.E7T1.scan4_8_1L
#print axioms Binary73.E7T1.scan4_8_1R
#print axioms Binary73.E7T1.scan4_8_2L
#print axioms Binary73.E7T1.scan4_8_2R
#print axioms Binary73.E7T1.scan4_8_3L
#print axioms Binary73.E7T1.scan4_8_3R
#print axioms Binary73.E7T1.scan4_8_4L
#print axioms Binary73.E7T1.scan4_8_4R
#print axioms Binary73.E7T1.scan4_8_5L
#print axioms Binary73.E7T1.scan4_8_5R
#print axioms Binary73.E7T1.scan4_8_6L
#print axioms Binary73.E7T1.scan4_8_6R
#print axioms Binary73.E7T1.scan4_8_7L
#print axioms Binary73.E7T1.scan4_8_7R
#print axioms Binary73.E7T1.group4_8

end Binary73.E7T1
