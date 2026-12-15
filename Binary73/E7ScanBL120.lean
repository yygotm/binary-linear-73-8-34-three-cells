import Binary73.E7Check120
import Binary73.E7ETable120
import Binary73.E5TableB118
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

theorem scan1_0_0L : groupOK es0L Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_0R : groupOK es0R Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_1L : groupOK es1L Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_1R : groupOK es1R Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_2L : groupOK es2L Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_2R : groupOK es2R Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_3L : groupOK es3L Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_3R : groupOK es3R Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_4L : groupOK es4L Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_4R : groupOK es4R Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_5L : groupOK es5L Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_5R : groupOK es5R Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_6L : groupOK es6L Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_6R : groupOK es6R Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_7L : groupOK es7L Binary73.E5T3.fs1_0 = true := by decide +kernel
theorem scan1_0_7R : groupOK es7R Binary73.E5T3.fs1_0 = true := by decide +kernel

theorem group1_0 : groupOK blocks.flatten Binary73.E5T3.fs1_0 = true :=
  join_blocks Binary73.E5T3.fs1_0
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs1_0) scan1_0_0L scan1_0_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs1_0) scan1_0_1L scan1_0_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs1_0) scan1_0_2L scan1_0_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs1_0) scan1_0_3L scan1_0_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs1_0) scan1_0_4L scan1_0_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs1_0) scan1_0_5L scan1_0_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs1_0) scan1_0_6L scan1_0_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs1_0) scan1_0_7L scan1_0_7R)

theorem scan1_1_0L : groupOK es0L Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_0R : groupOK es0R Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_1L : groupOK es1L Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_1R : groupOK es1R Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_2L : groupOK es2L Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_2R : groupOK es2R Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_3L : groupOK es3L Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_3R : groupOK es3R Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_4L : groupOK es4L Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_4R : groupOK es4R Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_5L : groupOK es5L Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_5R : groupOK es5R Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_6L : groupOK es6L Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_6R : groupOK es6R Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_7L : groupOK es7L Binary73.E5T3.fs1_1 = true := by decide +kernel
theorem scan1_1_7R : groupOK es7R Binary73.E5T3.fs1_1 = true := by decide +kernel

theorem group1_1 : groupOK blocks.flatten Binary73.E5T3.fs1_1 = true :=
  join_blocks Binary73.E5T3.fs1_1
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs1_1) scan1_1_0L scan1_1_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs1_1) scan1_1_1L scan1_1_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs1_1) scan1_1_2L scan1_1_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs1_1) scan1_1_3L scan1_1_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs1_1) scan1_1_4L scan1_1_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs1_1) scan1_1_5L scan1_1_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs1_1) scan1_1_6L scan1_1_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs1_1) scan1_1_7L scan1_1_7R)

theorem scan1_2_0L : groupOK es0L Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_0R : groupOK es0R Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_1L : groupOK es1L Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_1R : groupOK es1R Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_2L : groupOK es2L Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_2R : groupOK es2R Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_3L : groupOK es3L Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_3R : groupOK es3R Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_4L : groupOK es4L Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_4R : groupOK es4R Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_5L : groupOK es5L Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_5R : groupOK es5R Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_6L : groupOK es6L Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_6R : groupOK es6R Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_7L : groupOK es7L Binary73.E5T3.fs1_2 = true := by decide +kernel
theorem scan1_2_7R : groupOK es7R Binary73.E5T3.fs1_2 = true := by decide +kernel

theorem group1_2 : groupOK blocks.flatten Binary73.E5T3.fs1_2 = true :=
  join_blocks Binary73.E5T3.fs1_2
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs1_2) scan1_2_0L scan1_2_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs1_2) scan1_2_1L scan1_2_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs1_2) scan1_2_2L scan1_2_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs1_2) scan1_2_3L scan1_2_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs1_2) scan1_2_4L scan1_2_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs1_2) scan1_2_5L scan1_2_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs1_2) scan1_2_6L scan1_2_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs1_2) scan1_2_7L scan1_2_7R)

theorem scan1_3_0L : groupOK es0L Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_0R : groupOK es0R Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_1L : groupOK es1L Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_1R : groupOK es1R Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_2L : groupOK es2L Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_2R : groupOK es2R Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_3L : groupOK es3L Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_3R : groupOK es3R Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_4L : groupOK es4L Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_4R : groupOK es4R Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_5L : groupOK es5L Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_5R : groupOK es5R Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_6L : groupOK es6L Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_6R : groupOK es6R Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_7L : groupOK es7L Binary73.E5T3.fs1_3 = true := by decide +kernel
theorem scan1_3_7R : groupOK es7R Binary73.E5T3.fs1_3 = true := by decide +kernel

theorem group1_3 : groupOK blocks.flatten Binary73.E5T3.fs1_3 = true :=
  join_blocks Binary73.E5T3.fs1_3
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs1_3) scan1_3_0L scan1_3_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs1_3) scan1_3_1L scan1_3_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs1_3) scan1_3_2L scan1_3_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs1_3) scan1_3_3L scan1_3_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs1_3) scan1_3_4L scan1_3_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs1_3) scan1_3_5L scan1_3_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs1_3) scan1_3_6L scan1_3_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs1_3) scan1_3_7L scan1_3_7R)

theorem scan1_4_0L : groupOK es0L Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_0R : groupOK es0R Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_1L : groupOK es1L Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_1R : groupOK es1R Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_2L : groupOK es2L Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_2R : groupOK es2R Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_3L : groupOK es3L Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_3R : groupOK es3R Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_4L : groupOK es4L Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_4R : groupOK es4R Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_5L : groupOK es5L Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_5R : groupOK es5R Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_6L : groupOK es6L Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_6R : groupOK es6R Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_7L : groupOK es7L Binary73.E5T3.fs1_4 = true := by decide +kernel
theorem scan1_4_7R : groupOK es7R Binary73.E5T3.fs1_4 = true := by decide +kernel

theorem group1_4 : groupOK blocks.flatten Binary73.E5T3.fs1_4 = true :=
  join_blocks Binary73.E5T3.fs1_4
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs1_4) scan1_4_0L scan1_4_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs1_4) scan1_4_1L scan1_4_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs1_4) scan1_4_2L scan1_4_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs1_4) scan1_4_3L scan1_4_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs1_4) scan1_4_4L scan1_4_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs1_4) scan1_4_5L scan1_4_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs1_4) scan1_4_6L scan1_4_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs1_4) scan1_4_7L scan1_4_7R)

theorem scan1_5_0L : groupOK es0L Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_0R : groupOK es0R Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_1L : groupOK es1L Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_1R : groupOK es1R Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_2L : groupOK es2L Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_2R : groupOK es2R Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_3L : groupOK es3L Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_3R : groupOK es3R Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_4L : groupOK es4L Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_4R : groupOK es4R Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_5L : groupOK es5L Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_5R : groupOK es5R Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_6L : groupOK es6L Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_6R : groupOK es6R Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_7L : groupOK es7L Binary73.E5T3.fs1_5 = true := by decide +kernel
theorem scan1_5_7R : groupOK es7R Binary73.E5T3.fs1_5 = true := by decide +kernel

theorem group1_5 : groupOK blocks.flatten Binary73.E5T3.fs1_5 = true :=
  join_blocks Binary73.E5T3.fs1_5
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs1_5) scan1_5_0L scan1_5_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs1_5) scan1_5_1L scan1_5_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs1_5) scan1_5_2L scan1_5_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs1_5) scan1_5_3L scan1_5_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs1_5) scan1_5_4L scan1_5_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs1_5) scan1_5_5L scan1_5_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs1_5) scan1_5_6L scan1_5_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs1_5) scan1_5_7L scan1_5_7R)

theorem scan1_6_0L : groupOK es0L Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_0R : groupOK es0R Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_1L : groupOK es1L Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_1R : groupOK es1R Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_2L : groupOK es2L Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_2R : groupOK es2R Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_3L : groupOK es3L Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_3R : groupOK es3R Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_4L : groupOK es4L Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_4R : groupOK es4R Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_5L : groupOK es5L Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_5R : groupOK es5R Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_6L : groupOK es6L Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_6R : groupOK es6R Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_7L : groupOK es7L Binary73.E5T3.fs1_6 = true := by decide +kernel
theorem scan1_6_7R : groupOK es7R Binary73.E5T3.fs1_6 = true := by decide +kernel

theorem group1_6 : groupOK blocks.flatten Binary73.E5T3.fs1_6 = true :=
  join_blocks Binary73.E5T3.fs1_6
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs1_6) scan1_6_0L scan1_6_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs1_6) scan1_6_1L scan1_6_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs1_6) scan1_6_2L scan1_6_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs1_6) scan1_6_3L scan1_6_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs1_6) scan1_6_4L scan1_6_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs1_6) scan1_6_5L scan1_6_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs1_6) scan1_6_6L scan1_6_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs1_6) scan1_6_7L scan1_6_7R)

#check Binary73.E7T1.scan1_0_0L
#check Binary73.E7T1.scan1_0_0R
#check Binary73.E7T1.scan1_0_1L
#check Binary73.E7T1.scan1_0_1R
#check Binary73.E7T1.scan1_0_2L
#check Binary73.E7T1.scan1_0_2R
#check Binary73.E7T1.scan1_0_3L
#check Binary73.E7T1.scan1_0_3R
#check Binary73.E7T1.scan1_0_4L
#check Binary73.E7T1.scan1_0_4R
#check Binary73.E7T1.scan1_0_5L
#check Binary73.E7T1.scan1_0_5R
#check Binary73.E7T1.scan1_0_6L
#check Binary73.E7T1.scan1_0_6R
#check Binary73.E7T1.scan1_0_7L
#check Binary73.E7T1.scan1_0_7R
#check Binary73.E7T1.group1_0
#check Binary73.E7T1.scan1_1_0L
#check Binary73.E7T1.scan1_1_0R
#check Binary73.E7T1.scan1_1_1L
#check Binary73.E7T1.scan1_1_1R
#check Binary73.E7T1.scan1_1_2L
#check Binary73.E7T1.scan1_1_2R
#check Binary73.E7T1.scan1_1_3L
#check Binary73.E7T1.scan1_1_3R
#check Binary73.E7T1.scan1_1_4L
#check Binary73.E7T1.scan1_1_4R
#check Binary73.E7T1.scan1_1_5L
#check Binary73.E7T1.scan1_1_5R
#check Binary73.E7T1.scan1_1_6L
#check Binary73.E7T1.scan1_1_6R
#check Binary73.E7T1.scan1_1_7L
#check Binary73.E7T1.scan1_1_7R
#check Binary73.E7T1.group1_1
#check Binary73.E7T1.scan1_2_0L
#check Binary73.E7T1.scan1_2_0R
#check Binary73.E7T1.scan1_2_1L
#check Binary73.E7T1.scan1_2_1R
#check Binary73.E7T1.scan1_2_2L
#check Binary73.E7T1.scan1_2_2R
#check Binary73.E7T1.scan1_2_3L
#check Binary73.E7T1.scan1_2_3R
#check Binary73.E7T1.scan1_2_4L
#check Binary73.E7T1.scan1_2_4R
#check Binary73.E7T1.scan1_2_5L
#check Binary73.E7T1.scan1_2_5R
#check Binary73.E7T1.scan1_2_6L
#check Binary73.E7T1.scan1_2_6R
#check Binary73.E7T1.scan1_2_7L
#check Binary73.E7T1.scan1_2_7R
#check Binary73.E7T1.group1_2
#check Binary73.E7T1.scan1_3_0L
#check Binary73.E7T1.scan1_3_0R
#check Binary73.E7T1.scan1_3_1L
#check Binary73.E7T1.scan1_3_1R
#check Binary73.E7T1.scan1_3_2L
#check Binary73.E7T1.scan1_3_2R
#check Binary73.E7T1.scan1_3_3L
#check Binary73.E7T1.scan1_3_3R
#check Binary73.E7T1.scan1_3_4L
#check Binary73.E7T1.scan1_3_4R
#check Binary73.E7T1.scan1_3_5L
#check Binary73.E7T1.scan1_3_5R
#check Binary73.E7T1.scan1_3_6L
#check Binary73.E7T1.scan1_3_6R
#check Binary73.E7T1.scan1_3_7L
#check Binary73.E7T1.scan1_3_7R
#check Binary73.E7T1.group1_3
#check Binary73.E7T1.scan1_4_0L
#check Binary73.E7T1.scan1_4_0R
#check Binary73.E7T1.scan1_4_1L
#check Binary73.E7T1.scan1_4_1R
#check Binary73.E7T1.scan1_4_2L
#check Binary73.E7T1.scan1_4_2R
#check Binary73.E7T1.scan1_4_3L
#check Binary73.E7T1.scan1_4_3R
#check Binary73.E7T1.scan1_4_4L
#check Binary73.E7T1.scan1_4_4R
#check Binary73.E7T1.scan1_4_5L
#check Binary73.E7T1.scan1_4_5R
#check Binary73.E7T1.scan1_4_6L
#check Binary73.E7T1.scan1_4_6R
#check Binary73.E7T1.scan1_4_7L
#check Binary73.E7T1.scan1_4_7R
#check Binary73.E7T1.group1_4
#check Binary73.E7T1.scan1_5_0L
#check Binary73.E7T1.scan1_5_0R
#check Binary73.E7T1.scan1_5_1L
#check Binary73.E7T1.scan1_5_1R
#check Binary73.E7T1.scan1_5_2L
#check Binary73.E7T1.scan1_5_2R
#check Binary73.E7T1.scan1_5_3L
#check Binary73.E7T1.scan1_5_3R
#check Binary73.E7T1.scan1_5_4L
#check Binary73.E7T1.scan1_5_4R
#check Binary73.E7T1.scan1_5_5L
#check Binary73.E7T1.scan1_5_5R
#check Binary73.E7T1.scan1_5_6L
#check Binary73.E7T1.scan1_5_6R
#check Binary73.E7T1.scan1_5_7L
#check Binary73.E7T1.scan1_5_7R
#check Binary73.E7T1.group1_5
#check Binary73.E7T1.scan1_6_0L
#check Binary73.E7T1.scan1_6_0R
#check Binary73.E7T1.scan1_6_1L
#check Binary73.E7T1.scan1_6_1R
#check Binary73.E7T1.scan1_6_2L
#check Binary73.E7T1.scan1_6_2R
#check Binary73.E7T1.scan1_6_3L
#check Binary73.E7T1.scan1_6_3R
#check Binary73.E7T1.scan1_6_4L
#check Binary73.E7T1.scan1_6_4R
#check Binary73.E7T1.scan1_6_5L
#check Binary73.E7T1.scan1_6_5R
#check Binary73.E7T1.scan1_6_6L
#check Binary73.E7T1.scan1_6_6R
#check Binary73.E7T1.scan1_6_7L
#check Binary73.E7T1.scan1_6_7R
#check Binary73.E7T1.group1_6

#print axioms Binary73.E7T1.scan1_0_0L
#print axioms Binary73.E7T1.scan1_0_0R
#print axioms Binary73.E7T1.scan1_0_1L
#print axioms Binary73.E7T1.scan1_0_1R
#print axioms Binary73.E7T1.scan1_0_2L
#print axioms Binary73.E7T1.scan1_0_2R
#print axioms Binary73.E7T1.scan1_0_3L
#print axioms Binary73.E7T1.scan1_0_3R
#print axioms Binary73.E7T1.scan1_0_4L
#print axioms Binary73.E7T1.scan1_0_4R
#print axioms Binary73.E7T1.scan1_0_5L
#print axioms Binary73.E7T1.scan1_0_5R
#print axioms Binary73.E7T1.scan1_0_6L
#print axioms Binary73.E7T1.scan1_0_6R
#print axioms Binary73.E7T1.scan1_0_7L
#print axioms Binary73.E7T1.scan1_0_7R
#print axioms Binary73.E7T1.group1_0
#print axioms Binary73.E7T1.scan1_1_0L
#print axioms Binary73.E7T1.scan1_1_0R
#print axioms Binary73.E7T1.scan1_1_1L
#print axioms Binary73.E7T1.scan1_1_1R
#print axioms Binary73.E7T1.scan1_1_2L
#print axioms Binary73.E7T1.scan1_1_2R
#print axioms Binary73.E7T1.scan1_1_3L
#print axioms Binary73.E7T1.scan1_1_3R
#print axioms Binary73.E7T1.scan1_1_4L
#print axioms Binary73.E7T1.scan1_1_4R
#print axioms Binary73.E7T1.scan1_1_5L
#print axioms Binary73.E7T1.scan1_1_5R
#print axioms Binary73.E7T1.scan1_1_6L
#print axioms Binary73.E7T1.scan1_1_6R
#print axioms Binary73.E7T1.scan1_1_7L
#print axioms Binary73.E7T1.scan1_1_7R
#print axioms Binary73.E7T1.group1_1
#print axioms Binary73.E7T1.scan1_2_0L
#print axioms Binary73.E7T1.scan1_2_0R
#print axioms Binary73.E7T1.scan1_2_1L
#print axioms Binary73.E7T1.scan1_2_1R
#print axioms Binary73.E7T1.scan1_2_2L
#print axioms Binary73.E7T1.scan1_2_2R
#print axioms Binary73.E7T1.scan1_2_3L
#print axioms Binary73.E7T1.scan1_2_3R
#print axioms Binary73.E7T1.scan1_2_4L
#print axioms Binary73.E7T1.scan1_2_4R
#print axioms Binary73.E7T1.scan1_2_5L
#print axioms Binary73.E7T1.scan1_2_5R
#print axioms Binary73.E7T1.scan1_2_6L
#print axioms Binary73.E7T1.scan1_2_6R
#print axioms Binary73.E7T1.scan1_2_7L
#print axioms Binary73.E7T1.scan1_2_7R
#print axioms Binary73.E7T1.group1_2
#print axioms Binary73.E7T1.scan1_3_0L
#print axioms Binary73.E7T1.scan1_3_0R
#print axioms Binary73.E7T1.scan1_3_1L
#print axioms Binary73.E7T1.scan1_3_1R
#print axioms Binary73.E7T1.scan1_3_2L
#print axioms Binary73.E7T1.scan1_3_2R
#print axioms Binary73.E7T1.scan1_3_3L
#print axioms Binary73.E7T1.scan1_3_3R
#print axioms Binary73.E7T1.scan1_3_4L
#print axioms Binary73.E7T1.scan1_3_4R
#print axioms Binary73.E7T1.scan1_3_5L
#print axioms Binary73.E7T1.scan1_3_5R
#print axioms Binary73.E7T1.scan1_3_6L
#print axioms Binary73.E7T1.scan1_3_6R
#print axioms Binary73.E7T1.scan1_3_7L
#print axioms Binary73.E7T1.scan1_3_7R
#print axioms Binary73.E7T1.group1_3
#print axioms Binary73.E7T1.scan1_4_0L
#print axioms Binary73.E7T1.scan1_4_0R
#print axioms Binary73.E7T1.scan1_4_1L
#print axioms Binary73.E7T1.scan1_4_1R
#print axioms Binary73.E7T1.scan1_4_2L
#print axioms Binary73.E7T1.scan1_4_2R
#print axioms Binary73.E7T1.scan1_4_3L
#print axioms Binary73.E7T1.scan1_4_3R
#print axioms Binary73.E7T1.scan1_4_4L
#print axioms Binary73.E7T1.scan1_4_4R
#print axioms Binary73.E7T1.scan1_4_5L
#print axioms Binary73.E7T1.scan1_4_5R
#print axioms Binary73.E7T1.scan1_4_6L
#print axioms Binary73.E7T1.scan1_4_6R
#print axioms Binary73.E7T1.scan1_4_7L
#print axioms Binary73.E7T1.scan1_4_7R
#print axioms Binary73.E7T1.group1_4
#print axioms Binary73.E7T1.scan1_5_0L
#print axioms Binary73.E7T1.scan1_5_0R
#print axioms Binary73.E7T1.scan1_5_1L
#print axioms Binary73.E7T1.scan1_5_1R
#print axioms Binary73.E7T1.scan1_5_2L
#print axioms Binary73.E7T1.scan1_5_2R
#print axioms Binary73.E7T1.scan1_5_3L
#print axioms Binary73.E7T1.scan1_5_3R
#print axioms Binary73.E7T1.scan1_5_4L
#print axioms Binary73.E7T1.scan1_5_4R
#print axioms Binary73.E7T1.scan1_5_5L
#print axioms Binary73.E7T1.scan1_5_5R
#print axioms Binary73.E7T1.scan1_5_6L
#print axioms Binary73.E7T1.scan1_5_6R
#print axioms Binary73.E7T1.scan1_5_7L
#print axioms Binary73.E7T1.scan1_5_7R
#print axioms Binary73.E7T1.group1_5
#print axioms Binary73.E7T1.scan1_6_0L
#print axioms Binary73.E7T1.scan1_6_0R
#print axioms Binary73.E7T1.scan1_6_1L
#print axioms Binary73.E7T1.scan1_6_1R
#print axioms Binary73.E7T1.scan1_6_2L
#print axioms Binary73.E7T1.scan1_6_2R
#print axioms Binary73.E7T1.scan1_6_3L
#print axioms Binary73.E7T1.scan1_6_3R
#print axioms Binary73.E7T1.scan1_6_4L
#print axioms Binary73.E7T1.scan1_6_4R
#print axioms Binary73.E7T1.scan1_6_5L
#print axioms Binary73.E7T1.scan1_6_5R
#print axioms Binary73.E7T1.scan1_6_6L
#print axioms Binary73.E7T1.scan1_6_6R
#print axioms Binary73.E7T1.scan1_6_7L
#print axioms Binary73.E7T1.scan1_6_7R
#print axioms Binary73.E7T1.group1_6

end Binary73.E7T1
