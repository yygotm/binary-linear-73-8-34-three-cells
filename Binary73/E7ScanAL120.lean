import Binary73.E7Check120
import Binary73.E7ETable120
import Binary73.E5TableA118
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

theorem scan0_0_0L : groupOK es0L Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_0R : groupOK es0R Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_1L : groupOK es1L Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_1R : groupOK es1R Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_2L : groupOK es2L Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_2R : groupOK es2R Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_3L : groupOK es3L Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_3R : groupOK es3R Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_4L : groupOK es4L Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_4R : groupOK es4R Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_5L : groupOK es5L Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_5R : groupOK es5R Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_6L : groupOK es6L Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_6R : groupOK es6R Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_7L : groupOK es7L Binary73.E5T3.fs0_0 = true := by decide +kernel
theorem scan0_0_7R : groupOK es7R Binary73.E5T3.fs0_0 = true := by decide +kernel

theorem group0_0 : groupOK blocks.flatten Binary73.E5T3.fs0_0 = true :=
  join_blocks Binary73.E5T3.fs0_0
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs0_0) scan0_0_0L scan0_0_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs0_0) scan0_0_1L scan0_0_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs0_0) scan0_0_2L scan0_0_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs0_0) scan0_0_3L scan0_0_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs0_0) scan0_0_4L scan0_0_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs0_0) scan0_0_5L scan0_0_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs0_0) scan0_0_6L scan0_0_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs0_0) scan0_0_7L scan0_0_7R)

theorem scan0_1_0L : groupOK es0L Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_0R : groupOK es0R Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_1L : groupOK es1L Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_1R : groupOK es1R Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_2L : groupOK es2L Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_2R : groupOK es2R Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_3L : groupOK es3L Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_3R : groupOK es3R Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_4L : groupOK es4L Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_4R : groupOK es4R Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_5L : groupOK es5L Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_5R : groupOK es5R Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_6L : groupOK es6L Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_6R : groupOK es6R Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_7L : groupOK es7L Binary73.E5T3.fs0_1 = true := by decide +kernel
theorem scan0_1_7R : groupOK es7R Binary73.E5T3.fs0_1 = true := by decide +kernel

theorem group0_1 : groupOK blocks.flatten Binary73.E5T3.fs0_1 = true :=
  join_blocks Binary73.E5T3.fs0_1
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs0_1) scan0_1_0L scan0_1_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs0_1) scan0_1_1L scan0_1_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs0_1) scan0_1_2L scan0_1_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs0_1) scan0_1_3L scan0_1_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs0_1) scan0_1_4L scan0_1_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs0_1) scan0_1_5L scan0_1_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs0_1) scan0_1_6L scan0_1_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs0_1) scan0_1_7L scan0_1_7R)

theorem scan0_2_0L : groupOK es0L Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_0R : groupOK es0R Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_1L : groupOK es1L Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_1R : groupOK es1R Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_2L : groupOK es2L Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_2R : groupOK es2R Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_3L : groupOK es3L Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_3R : groupOK es3R Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_4L : groupOK es4L Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_4R : groupOK es4R Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_5L : groupOK es5L Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_5R : groupOK es5R Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_6L : groupOK es6L Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_6R : groupOK es6R Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_7L : groupOK es7L Binary73.E5T3.fs0_2 = true := by decide +kernel
theorem scan0_2_7R : groupOK es7R Binary73.E5T3.fs0_2 = true := by decide +kernel

theorem group0_2 : groupOK blocks.flatten Binary73.E5T3.fs0_2 = true :=
  join_blocks Binary73.E5T3.fs0_2
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs0_2) scan0_2_0L scan0_2_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs0_2) scan0_2_1L scan0_2_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs0_2) scan0_2_2L scan0_2_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs0_2) scan0_2_3L scan0_2_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs0_2) scan0_2_4L scan0_2_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs0_2) scan0_2_5L scan0_2_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs0_2) scan0_2_6L scan0_2_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs0_2) scan0_2_7L scan0_2_7R)

theorem scan0_3_0L : groupOK es0L Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_0R : groupOK es0R Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_1L : groupOK es1L Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_1R : groupOK es1R Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_2L : groupOK es2L Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_2R : groupOK es2R Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_3L : groupOK es3L Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_3R : groupOK es3R Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_4L : groupOK es4L Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_4R : groupOK es4R Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_5L : groupOK es5L Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_5R : groupOK es5R Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_6L : groupOK es6L Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_6R : groupOK es6R Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_7L : groupOK es7L Binary73.E5T3.fs0_3 = true := by decide +kernel
theorem scan0_3_7R : groupOK es7R Binary73.E5T3.fs0_3 = true := by decide +kernel

theorem group0_3 : groupOK blocks.flatten Binary73.E5T3.fs0_3 = true :=
  join_blocks Binary73.E5T3.fs0_3
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs0_3) scan0_3_0L scan0_3_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs0_3) scan0_3_1L scan0_3_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs0_3) scan0_3_2L scan0_3_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs0_3) scan0_3_3L scan0_3_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs0_3) scan0_3_4L scan0_3_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs0_3) scan0_3_5L scan0_3_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs0_3) scan0_3_6L scan0_3_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs0_3) scan0_3_7L scan0_3_7R)

theorem scan0_4_0L : groupOK es0L Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_0R : groupOK es0R Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_1L : groupOK es1L Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_1R : groupOK es1R Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_2L : groupOK es2L Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_2R : groupOK es2R Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_3L : groupOK es3L Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_3R : groupOK es3R Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_4L : groupOK es4L Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_4R : groupOK es4R Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_5L : groupOK es5L Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_5R : groupOK es5R Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_6L : groupOK es6L Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_6R : groupOK es6R Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_7L : groupOK es7L Binary73.E5T3.fs0_4 = true := by decide +kernel
theorem scan0_4_7R : groupOK es7R Binary73.E5T3.fs0_4 = true := by decide +kernel

theorem group0_4 : groupOK blocks.flatten Binary73.E5T3.fs0_4 = true :=
  join_blocks Binary73.E5T3.fs0_4
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs0_4) scan0_4_0L scan0_4_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs0_4) scan0_4_1L scan0_4_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs0_4) scan0_4_2L scan0_4_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs0_4) scan0_4_3L scan0_4_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs0_4) scan0_4_4L scan0_4_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs0_4) scan0_4_5L scan0_4_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs0_4) scan0_4_6L scan0_4_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs0_4) scan0_4_7L scan0_4_7R)

theorem scan0_5_0L : groupOK es0L Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_0R : groupOK es0R Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_1L : groupOK es1L Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_1R : groupOK es1R Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_2L : groupOK es2L Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_2R : groupOK es2R Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_3L : groupOK es3L Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_3R : groupOK es3R Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_4L : groupOK es4L Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_4R : groupOK es4R Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_5L : groupOK es5L Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_5R : groupOK es5R Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_6L : groupOK es6L Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_6R : groupOK es6R Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_7L : groupOK es7L Binary73.E5T3.fs0_5 = true := by decide +kernel
theorem scan0_5_7R : groupOK es7R Binary73.E5T3.fs0_5 = true := by decide +kernel

theorem group0_5 : groupOK blocks.flatten Binary73.E5T3.fs0_5 = true :=
  join_blocks Binary73.E5T3.fs0_5
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs0_5) scan0_5_0L scan0_5_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs0_5) scan0_5_1L scan0_5_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs0_5) scan0_5_2L scan0_5_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs0_5) scan0_5_3L scan0_5_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs0_5) scan0_5_4L scan0_5_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs0_5) scan0_5_5L scan0_5_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs0_5) scan0_5_6L scan0_5_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs0_5) scan0_5_7L scan0_5_7R)

#check Binary73.E7T1.scan0_0_0L
#check Binary73.E7T1.scan0_0_0R
#check Binary73.E7T1.scan0_0_1L
#check Binary73.E7T1.scan0_0_1R
#check Binary73.E7T1.scan0_0_2L
#check Binary73.E7T1.scan0_0_2R
#check Binary73.E7T1.scan0_0_3L
#check Binary73.E7T1.scan0_0_3R
#check Binary73.E7T1.scan0_0_4L
#check Binary73.E7T1.scan0_0_4R
#check Binary73.E7T1.scan0_0_5L
#check Binary73.E7T1.scan0_0_5R
#check Binary73.E7T1.scan0_0_6L
#check Binary73.E7T1.scan0_0_6R
#check Binary73.E7T1.scan0_0_7L
#check Binary73.E7T1.scan0_0_7R
#check Binary73.E7T1.group0_0
#check Binary73.E7T1.scan0_1_0L
#check Binary73.E7T1.scan0_1_0R
#check Binary73.E7T1.scan0_1_1L
#check Binary73.E7T1.scan0_1_1R
#check Binary73.E7T1.scan0_1_2L
#check Binary73.E7T1.scan0_1_2R
#check Binary73.E7T1.scan0_1_3L
#check Binary73.E7T1.scan0_1_3R
#check Binary73.E7T1.scan0_1_4L
#check Binary73.E7T1.scan0_1_4R
#check Binary73.E7T1.scan0_1_5L
#check Binary73.E7T1.scan0_1_5R
#check Binary73.E7T1.scan0_1_6L
#check Binary73.E7T1.scan0_1_6R
#check Binary73.E7T1.scan0_1_7L
#check Binary73.E7T1.scan0_1_7R
#check Binary73.E7T1.group0_1
#check Binary73.E7T1.scan0_2_0L
#check Binary73.E7T1.scan0_2_0R
#check Binary73.E7T1.scan0_2_1L
#check Binary73.E7T1.scan0_2_1R
#check Binary73.E7T1.scan0_2_2L
#check Binary73.E7T1.scan0_2_2R
#check Binary73.E7T1.scan0_2_3L
#check Binary73.E7T1.scan0_2_3R
#check Binary73.E7T1.scan0_2_4L
#check Binary73.E7T1.scan0_2_4R
#check Binary73.E7T1.scan0_2_5L
#check Binary73.E7T1.scan0_2_5R
#check Binary73.E7T1.scan0_2_6L
#check Binary73.E7T1.scan0_2_6R
#check Binary73.E7T1.scan0_2_7L
#check Binary73.E7T1.scan0_2_7R
#check Binary73.E7T1.group0_2
#check Binary73.E7T1.scan0_3_0L
#check Binary73.E7T1.scan0_3_0R
#check Binary73.E7T1.scan0_3_1L
#check Binary73.E7T1.scan0_3_1R
#check Binary73.E7T1.scan0_3_2L
#check Binary73.E7T1.scan0_3_2R
#check Binary73.E7T1.scan0_3_3L
#check Binary73.E7T1.scan0_3_3R
#check Binary73.E7T1.scan0_3_4L
#check Binary73.E7T1.scan0_3_4R
#check Binary73.E7T1.scan0_3_5L
#check Binary73.E7T1.scan0_3_5R
#check Binary73.E7T1.scan0_3_6L
#check Binary73.E7T1.scan0_3_6R
#check Binary73.E7T1.scan0_3_7L
#check Binary73.E7T1.scan0_3_7R
#check Binary73.E7T1.group0_3
#check Binary73.E7T1.scan0_4_0L
#check Binary73.E7T1.scan0_4_0R
#check Binary73.E7T1.scan0_4_1L
#check Binary73.E7T1.scan0_4_1R
#check Binary73.E7T1.scan0_4_2L
#check Binary73.E7T1.scan0_4_2R
#check Binary73.E7T1.scan0_4_3L
#check Binary73.E7T1.scan0_4_3R
#check Binary73.E7T1.scan0_4_4L
#check Binary73.E7T1.scan0_4_4R
#check Binary73.E7T1.scan0_4_5L
#check Binary73.E7T1.scan0_4_5R
#check Binary73.E7T1.scan0_4_6L
#check Binary73.E7T1.scan0_4_6R
#check Binary73.E7T1.scan0_4_7L
#check Binary73.E7T1.scan0_4_7R
#check Binary73.E7T1.group0_4
#check Binary73.E7T1.scan0_5_0L
#check Binary73.E7T1.scan0_5_0R
#check Binary73.E7T1.scan0_5_1L
#check Binary73.E7T1.scan0_5_1R
#check Binary73.E7T1.scan0_5_2L
#check Binary73.E7T1.scan0_5_2R
#check Binary73.E7T1.scan0_5_3L
#check Binary73.E7T1.scan0_5_3R
#check Binary73.E7T1.scan0_5_4L
#check Binary73.E7T1.scan0_5_4R
#check Binary73.E7T1.scan0_5_5L
#check Binary73.E7T1.scan0_5_5R
#check Binary73.E7T1.scan0_5_6L
#check Binary73.E7T1.scan0_5_6R
#check Binary73.E7T1.scan0_5_7L
#check Binary73.E7T1.scan0_5_7R
#check Binary73.E7T1.group0_5

#print axioms Binary73.E7T1.scan0_0_0L
#print axioms Binary73.E7T1.scan0_0_0R
#print axioms Binary73.E7T1.scan0_0_1L
#print axioms Binary73.E7T1.scan0_0_1R
#print axioms Binary73.E7T1.scan0_0_2L
#print axioms Binary73.E7T1.scan0_0_2R
#print axioms Binary73.E7T1.scan0_0_3L
#print axioms Binary73.E7T1.scan0_0_3R
#print axioms Binary73.E7T1.scan0_0_4L
#print axioms Binary73.E7T1.scan0_0_4R
#print axioms Binary73.E7T1.scan0_0_5L
#print axioms Binary73.E7T1.scan0_0_5R
#print axioms Binary73.E7T1.scan0_0_6L
#print axioms Binary73.E7T1.scan0_0_6R
#print axioms Binary73.E7T1.scan0_0_7L
#print axioms Binary73.E7T1.scan0_0_7R
#print axioms Binary73.E7T1.group0_0
#print axioms Binary73.E7T1.scan0_1_0L
#print axioms Binary73.E7T1.scan0_1_0R
#print axioms Binary73.E7T1.scan0_1_1L
#print axioms Binary73.E7T1.scan0_1_1R
#print axioms Binary73.E7T1.scan0_1_2L
#print axioms Binary73.E7T1.scan0_1_2R
#print axioms Binary73.E7T1.scan0_1_3L
#print axioms Binary73.E7T1.scan0_1_3R
#print axioms Binary73.E7T1.scan0_1_4L
#print axioms Binary73.E7T1.scan0_1_4R
#print axioms Binary73.E7T1.scan0_1_5L
#print axioms Binary73.E7T1.scan0_1_5R
#print axioms Binary73.E7T1.scan0_1_6L
#print axioms Binary73.E7T1.scan0_1_6R
#print axioms Binary73.E7T1.scan0_1_7L
#print axioms Binary73.E7T1.scan0_1_7R
#print axioms Binary73.E7T1.group0_1
#print axioms Binary73.E7T1.scan0_2_0L
#print axioms Binary73.E7T1.scan0_2_0R
#print axioms Binary73.E7T1.scan0_2_1L
#print axioms Binary73.E7T1.scan0_2_1R
#print axioms Binary73.E7T1.scan0_2_2L
#print axioms Binary73.E7T1.scan0_2_2R
#print axioms Binary73.E7T1.scan0_2_3L
#print axioms Binary73.E7T1.scan0_2_3R
#print axioms Binary73.E7T1.scan0_2_4L
#print axioms Binary73.E7T1.scan0_2_4R
#print axioms Binary73.E7T1.scan0_2_5L
#print axioms Binary73.E7T1.scan0_2_5R
#print axioms Binary73.E7T1.scan0_2_6L
#print axioms Binary73.E7T1.scan0_2_6R
#print axioms Binary73.E7T1.scan0_2_7L
#print axioms Binary73.E7T1.scan0_2_7R
#print axioms Binary73.E7T1.group0_2
#print axioms Binary73.E7T1.scan0_3_0L
#print axioms Binary73.E7T1.scan0_3_0R
#print axioms Binary73.E7T1.scan0_3_1L
#print axioms Binary73.E7T1.scan0_3_1R
#print axioms Binary73.E7T1.scan0_3_2L
#print axioms Binary73.E7T1.scan0_3_2R
#print axioms Binary73.E7T1.scan0_3_3L
#print axioms Binary73.E7T1.scan0_3_3R
#print axioms Binary73.E7T1.scan0_3_4L
#print axioms Binary73.E7T1.scan0_3_4R
#print axioms Binary73.E7T1.scan0_3_5L
#print axioms Binary73.E7T1.scan0_3_5R
#print axioms Binary73.E7T1.scan0_3_6L
#print axioms Binary73.E7T1.scan0_3_6R
#print axioms Binary73.E7T1.scan0_3_7L
#print axioms Binary73.E7T1.scan0_3_7R
#print axioms Binary73.E7T1.group0_3
#print axioms Binary73.E7T1.scan0_4_0L
#print axioms Binary73.E7T1.scan0_4_0R
#print axioms Binary73.E7T1.scan0_4_1L
#print axioms Binary73.E7T1.scan0_4_1R
#print axioms Binary73.E7T1.scan0_4_2L
#print axioms Binary73.E7T1.scan0_4_2R
#print axioms Binary73.E7T1.scan0_4_3L
#print axioms Binary73.E7T1.scan0_4_3R
#print axioms Binary73.E7T1.scan0_4_4L
#print axioms Binary73.E7T1.scan0_4_4R
#print axioms Binary73.E7T1.scan0_4_5L
#print axioms Binary73.E7T1.scan0_4_5R
#print axioms Binary73.E7T1.scan0_4_6L
#print axioms Binary73.E7T1.scan0_4_6R
#print axioms Binary73.E7T1.scan0_4_7L
#print axioms Binary73.E7T1.scan0_4_7R
#print axioms Binary73.E7T1.group0_4
#print axioms Binary73.E7T1.scan0_5_0L
#print axioms Binary73.E7T1.scan0_5_0R
#print axioms Binary73.E7T1.scan0_5_1L
#print axioms Binary73.E7T1.scan0_5_1R
#print axioms Binary73.E7T1.scan0_5_2L
#print axioms Binary73.E7T1.scan0_5_2R
#print axioms Binary73.E7T1.scan0_5_3L
#print axioms Binary73.E7T1.scan0_5_3R
#print axioms Binary73.E7T1.scan0_5_4L
#print axioms Binary73.E7T1.scan0_5_4R
#print axioms Binary73.E7T1.scan0_5_5L
#print axioms Binary73.E7T1.scan0_5_5R
#print axioms Binary73.E7T1.scan0_5_6L
#print axioms Binary73.E7T1.scan0_5_6R
#print axioms Binary73.E7T1.scan0_5_7L
#print axioms Binary73.E7T1.scan0_5_7R
#print axioms Binary73.E7T1.group0_5

end Binary73.E7T1
