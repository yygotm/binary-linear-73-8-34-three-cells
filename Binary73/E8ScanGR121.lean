import Binary73.E8Check121
import Binary73.E8ETable121
import Binary73.E5TableG118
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

theorem scan6_7_0L : groupOK es0L Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_0R : groupOK es0R Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_1L : groupOK es1L Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_1R : groupOK es1R Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_2L : groupOK es2L Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_2R : groupOK es2R Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_3L : groupOK es3L Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_3R : groupOK es3R Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_4L : groupOK es4L Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_4R : groupOK es4R Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_5L : groupOK es5L Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_5R : groupOK es5R Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_6L : groupOK es6L Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_6R : groupOK es6R Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_7L : groupOK es7L Binary73.E5T3.fs6_7 = true := by decide +kernel
theorem scan6_7_7R : groupOK es7R Binary73.E5T3.fs6_7 = true := by decide +kernel

theorem group6_7 : groupOK blocks.flatten Binary73.E5T3.fs6_7 = true :=
  join_blocks Binary73.E5T3.fs6_7
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs6_7) scan6_7_0L scan6_7_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs6_7) scan6_7_1L scan6_7_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs6_7) scan6_7_2L scan6_7_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs6_7) scan6_7_3L scan6_7_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs6_7) scan6_7_4L scan6_7_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs6_7) scan6_7_5L scan6_7_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs6_7) scan6_7_6L scan6_7_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs6_7) scan6_7_7L scan6_7_7R)

theorem scan6_8_0L : groupOK es0L Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_0R : groupOK es0R Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_1L : groupOK es1L Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_1R : groupOK es1R Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_2L : groupOK es2L Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_2R : groupOK es2R Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_3L : groupOK es3L Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_3R : groupOK es3R Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_4L : groupOK es4L Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_4R : groupOK es4R Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_5L : groupOK es5L Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_5R : groupOK es5R Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_6L : groupOK es6L Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_6R : groupOK es6R Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_7L : groupOK es7L Binary73.E5T3.fs6_8 = true := by decide +kernel
theorem scan6_8_7R : groupOK es7R Binary73.E5T3.fs6_8 = true := by decide +kernel

theorem group6_8 : groupOK blocks.flatten Binary73.E5T3.fs6_8 = true :=
  join_blocks Binary73.E5T3.fs6_8
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs6_8) scan6_8_0L scan6_8_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs6_8) scan6_8_1L scan6_8_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs6_8) scan6_8_2L scan6_8_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs6_8) scan6_8_3L scan6_8_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs6_8) scan6_8_4L scan6_8_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs6_8) scan6_8_5L scan6_8_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs6_8) scan6_8_6L scan6_8_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs6_8) scan6_8_7L scan6_8_7R)

theorem scan6_9_0L : groupOK es0L Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_0R : groupOK es0R Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_1L : groupOK es1L Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_1R : groupOK es1R Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_2L : groupOK es2L Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_2R : groupOK es2R Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_3L : groupOK es3L Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_3R : groupOK es3R Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_4L : groupOK es4L Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_4R : groupOK es4R Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_5L : groupOK es5L Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_5R : groupOK es5R Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_6L : groupOK es6L Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_6R : groupOK es6R Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_7L : groupOK es7L Binary73.E5T3.fs6_9 = true := by decide +kernel
theorem scan6_9_7R : groupOK es7R Binary73.E5T3.fs6_9 = true := by decide +kernel

theorem group6_9 : groupOK blocks.flatten Binary73.E5T3.fs6_9 = true :=
  join_blocks Binary73.E5T3.fs6_9
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs6_9) scan6_9_0L scan6_9_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs6_9) scan6_9_1L scan6_9_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs6_9) scan6_9_2L scan6_9_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs6_9) scan6_9_3L scan6_9_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs6_9) scan6_9_4L scan6_9_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs6_9) scan6_9_5L scan6_9_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs6_9) scan6_9_6L scan6_9_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs6_9) scan6_9_7L scan6_9_7R)

theorem scan6_10_0L : groupOK es0L Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_0R : groupOK es0R Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_1L : groupOK es1L Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_1R : groupOK es1R Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_2L : groupOK es2L Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_2R : groupOK es2R Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_3L : groupOK es3L Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_3R : groupOK es3R Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_4L : groupOK es4L Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_4R : groupOK es4R Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_5L : groupOK es5L Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_5R : groupOK es5R Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_6L : groupOK es6L Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_6R : groupOK es6R Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_7L : groupOK es7L Binary73.E5T3.fs6_10 = true := by decide +kernel
theorem scan6_10_7R : groupOK es7R Binary73.E5T3.fs6_10 = true := by decide +kernel

theorem group6_10 : groupOK blocks.flatten Binary73.E5T3.fs6_10 = true :=
  join_blocks Binary73.E5T3.fs6_10
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs6_10) scan6_10_0L scan6_10_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs6_10) scan6_10_1L scan6_10_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs6_10) scan6_10_2L scan6_10_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs6_10) scan6_10_3L scan6_10_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs6_10) scan6_10_4L scan6_10_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs6_10) scan6_10_5L scan6_10_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs6_10) scan6_10_6L scan6_10_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs6_10) scan6_10_7L scan6_10_7R)

theorem scan6_11_0L : groupOK es0L Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_0R : groupOK es0R Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_1L : groupOK es1L Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_1R : groupOK es1R Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_2L : groupOK es2L Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_2R : groupOK es2R Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_3L : groupOK es3L Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_3R : groupOK es3R Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_4L : groupOK es4L Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_4R : groupOK es4R Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_5L : groupOK es5L Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_5R : groupOK es5R Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_6L : groupOK es6L Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_6R : groupOK es6R Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_7L : groupOK es7L Binary73.E5T3.fs6_11 = true := by decide +kernel
theorem scan6_11_7R : groupOK es7R Binary73.E5T3.fs6_11 = true := by decide +kernel

theorem group6_11 : groupOK blocks.flatten Binary73.E5T3.fs6_11 = true :=
  join_blocks Binary73.E5T3.fs6_11
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs6_11) scan6_11_0L scan6_11_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs6_11) scan6_11_1L scan6_11_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs6_11) scan6_11_2L scan6_11_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs6_11) scan6_11_3L scan6_11_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs6_11) scan6_11_4L scan6_11_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs6_11) scan6_11_5L scan6_11_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs6_11) scan6_11_6L scan6_11_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs6_11) scan6_11_7L scan6_11_7R)

theorem scan6_12_0L : groupOK es0L Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_0R : groupOK es0R Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_1L : groupOK es1L Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_1R : groupOK es1R Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_2L : groupOK es2L Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_2R : groupOK es2R Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_3L : groupOK es3L Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_3R : groupOK es3R Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_4L : groupOK es4L Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_4R : groupOK es4R Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_5L : groupOK es5L Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_5R : groupOK es5R Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_6L : groupOK es6L Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_6R : groupOK es6R Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_7L : groupOK es7L Binary73.E5T3.fs6_12 = true := by decide +kernel
theorem scan6_12_7R : groupOK es7R Binary73.E5T3.fs6_12 = true := by decide +kernel

theorem group6_12 : groupOK blocks.flatten Binary73.E5T3.fs6_12 = true :=
  join_blocks Binary73.E5T3.fs6_12
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs6_12) scan6_12_0L scan6_12_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs6_12) scan6_12_1L scan6_12_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs6_12) scan6_12_2L scan6_12_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs6_12) scan6_12_3L scan6_12_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs6_12) scan6_12_4L scan6_12_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs6_12) scan6_12_5L scan6_12_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs6_12) scan6_12_6L scan6_12_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs6_12) scan6_12_7L scan6_12_7R)

#check Binary73.E8T0.scan6_7_0L
#check Binary73.E8T0.scan6_7_0R
#check Binary73.E8T0.scan6_7_1L
#check Binary73.E8T0.scan6_7_1R
#check Binary73.E8T0.scan6_7_2L
#check Binary73.E8T0.scan6_7_2R
#check Binary73.E8T0.scan6_7_3L
#check Binary73.E8T0.scan6_7_3R
#check Binary73.E8T0.scan6_7_4L
#check Binary73.E8T0.scan6_7_4R
#check Binary73.E8T0.scan6_7_5L
#check Binary73.E8T0.scan6_7_5R
#check Binary73.E8T0.scan6_7_6L
#check Binary73.E8T0.scan6_7_6R
#check Binary73.E8T0.scan6_7_7L
#check Binary73.E8T0.scan6_7_7R
#check Binary73.E8T0.group6_7
#check Binary73.E8T0.scan6_8_0L
#check Binary73.E8T0.scan6_8_0R
#check Binary73.E8T0.scan6_8_1L
#check Binary73.E8T0.scan6_8_1R
#check Binary73.E8T0.scan6_8_2L
#check Binary73.E8T0.scan6_8_2R
#check Binary73.E8T0.scan6_8_3L
#check Binary73.E8T0.scan6_8_3R
#check Binary73.E8T0.scan6_8_4L
#check Binary73.E8T0.scan6_8_4R
#check Binary73.E8T0.scan6_8_5L
#check Binary73.E8T0.scan6_8_5R
#check Binary73.E8T0.scan6_8_6L
#check Binary73.E8T0.scan6_8_6R
#check Binary73.E8T0.scan6_8_7L
#check Binary73.E8T0.scan6_8_7R
#check Binary73.E8T0.group6_8
#check Binary73.E8T0.scan6_9_0L
#check Binary73.E8T0.scan6_9_0R
#check Binary73.E8T0.scan6_9_1L
#check Binary73.E8T0.scan6_9_1R
#check Binary73.E8T0.scan6_9_2L
#check Binary73.E8T0.scan6_9_2R
#check Binary73.E8T0.scan6_9_3L
#check Binary73.E8T0.scan6_9_3R
#check Binary73.E8T0.scan6_9_4L
#check Binary73.E8T0.scan6_9_4R
#check Binary73.E8T0.scan6_9_5L
#check Binary73.E8T0.scan6_9_5R
#check Binary73.E8T0.scan6_9_6L
#check Binary73.E8T0.scan6_9_6R
#check Binary73.E8T0.scan6_9_7L
#check Binary73.E8T0.scan6_9_7R
#check Binary73.E8T0.group6_9
#check Binary73.E8T0.scan6_10_0L
#check Binary73.E8T0.scan6_10_0R
#check Binary73.E8T0.scan6_10_1L
#check Binary73.E8T0.scan6_10_1R
#check Binary73.E8T0.scan6_10_2L
#check Binary73.E8T0.scan6_10_2R
#check Binary73.E8T0.scan6_10_3L
#check Binary73.E8T0.scan6_10_3R
#check Binary73.E8T0.scan6_10_4L
#check Binary73.E8T0.scan6_10_4R
#check Binary73.E8T0.scan6_10_5L
#check Binary73.E8T0.scan6_10_5R
#check Binary73.E8T0.scan6_10_6L
#check Binary73.E8T0.scan6_10_6R
#check Binary73.E8T0.scan6_10_7L
#check Binary73.E8T0.scan6_10_7R
#check Binary73.E8T0.group6_10
#check Binary73.E8T0.scan6_11_0L
#check Binary73.E8T0.scan6_11_0R
#check Binary73.E8T0.scan6_11_1L
#check Binary73.E8T0.scan6_11_1R
#check Binary73.E8T0.scan6_11_2L
#check Binary73.E8T0.scan6_11_2R
#check Binary73.E8T0.scan6_11_3L
#check Binary73.E8T0.scan6_11_3R
#check Binary73.E8T0.scan6_11_4L
#check Binary73.E8T0.scan6_11_4R
#check Binary73.E8T0.scan6_11_5L
#check Binary73.E8T0.scan6_11_5R
#check Binary73.E8T0.scan6_11_6L
#check Binary73.E8T0.scan6_11_6R
#check Binary73.E8T0.scan6_11_7L
#check Binary73.E8T0.scan6_11_7R
#check Binary73.E8T0.group6_11
#check Binary73.E8T0.scan6_12_0L
#check Binary73.E8T0.scan6_12_0R
#check Binary73.E8T0.scan6_12_1L
#check Binary73.E8T0.scan6_12_1R
#check Binary73.E8T0.scan6_12_2L
#check Binary73.E8T0.scan6_12_2R
#check Binary73.E8T0.scan6_12_3L
#check Binary73.E8T0.scan6_12_3R
#check Binary73.E8T0.scan6_12_4L
#check Binary73.E8T0.scan6_12_4R
#check Binary73.E8T0.scan6_12_5L
#check Binary73.E8T0.scan6_12_5R
#check Binary73.E8T0.scan6_12_6L
#check Binary73.E8T0.scan6_12_6R
#check Binary73.E8T0.scan6_12_7L
#check Binary73.E8T0.scan6_12_7R
#check Binary73.E8T0.group6_12

#print axioms Binary73.E8T0.scan6_7_0L
#print axioms Binary73.E8T0.scan6_7_0R
#print axioms Binary73.E8T0.scan6_7_1L
#print axioms Binary73.E8T0.scan6_7_1R
#print axioms Binary73.E8T0.scan6_7_2L
#print axioms Binary73.E8T0.scan6_7_2R
#print axioms Binary73.E8T0.scan6_7_3L
#print axioms Binary73.E8T0.scan6_7_3R
#print axioms Binary73.E8T0.scan6_7_4L
#print axioms Binary73.E8T0.scan6_7_4R
#print axioms Binary73.E8T0.scan6_7_5L
#print axioms Binary73.E8T0.scan6_7_5R
#print axioms Binary73.E8T0.scan6_7_6L
#print axioms Binary73.E8T0.scan6_7_6R
#print axioms Binary73.E8T0.scan6_7_7L
#print axioms Binary73.E8T0.scan6_7_7R
#print axioms Binary73.E8T0.group6_7
#print axioms Binary73.E8T0.scan6_8_0L
#print axioms Binary73.E8T0.scan6_8_0R
#print axioms Binary73.E8T0.scan6_8_1L
#print axioms Binary73.E8T0.scan6_8_1R
#print axioms Binary73.E8T0.scan6_8_2L
#print axioms Binary73.E8T0.scan6_8_2R
#print axioms Binary73.E8T0.scan6_8_3L
#print axioms Binary73.E8T0.scan6_8_3R
#print axioms Binary73.E8T0.scan6_8_4L
#print axioms Binary73.E8T0.scan6_8_4R
#print axioms Binary73.E8T0.scan6_8_5L
#print axioms Binary73.E8T0.scan6_8_5R
#print axioms Binary73.E8T0.scan6_8_6L
#print axioms Binary73.E8T0.scan6_8_6R
#print axioms Binary73.E8T0.scan6_8_7L
#print axioms Binary73.E8T0.scan6_8_7R
#print axioms Binary73.E8T0.group6_8
#print axioms Binary73.E8T0.scan6_9_0L
#print axioms Binary73.E8T0.scan6_9_0R
#print axioms Binary73.E8T0.scan6_9_1L
#print axioms Binary73.E8T0.scan6_9_1R
#print axioms Binary73.E8T0.scan6_9_2L
#print axioms Binary73.E8T0.scan6_9_2R
#print axioms Binary73.E8T0.scan6_9_3L
#print axioms Binary73.E8T0.scan6_9_3R
#print axioms Binary73.E8T0.scan6_9_4L
#print axioms Binary73.E8T0.scan6_9_4R
#print axioms Binary73.E8T0.scan6_9_5L
#print axioms Binary73.E8T0.scan6_9_5R
#print axioms Binary73.E8T0.scan6_9_6L
#print axioms Binary73.E8T0.scan6_9_6R
#print axioms Binary73.E8T0.scan6_9_7L
#print axioms Binary73.E8T0.scan6_9_7R
#print axioms Binary73.E8T0.group6_9
#print axioms Binary73.E8T0.scan6_10_0L
#print axioms Binary73.E8T0.scan6_10_0R
#print axioms Binary73.E8T0.scan6_10_1L
#print axioms Binary73.E8T0.scan6_10_1R
#print axioms Binary73.E8T0.scan6_10_2L
#print axioms Binary73.E8T0.scan6_10_2R
#print axioms Binary73.E8T0.scan6_10_3L
#print axioms Binary73.E8T0.scan6_10_3R
#print axioms Binary73.E8T0.scan6_10_4L
#print axioms Binary73.E8T0.scan6_10_4R
#print axioms Binary73.E8T0.scan6_10_5L
#print axioms Binary73.E8T0.scan6_10_5R
#print axioms Binary73.E8T0.scan6_10_6L
#print axioms Binary73.E8T0.scan6_10_6R
#print axioms Binary73.E8T0.scan6_10_7L
#print axioms Binary73.E8T0.scan6_10_7R
#print axioms Binary73.E8T0.group6_10
#print axioms Binary73.E8T0.scan6_11_0L
#print axioms Binary73.E8T0.scan6_11_0R
#print axioms Binary73.E8T0.scan6_11_1L
#print axioms Binary73.E8T0.scan6_11_1R
#print axioms Binary73.E8T0.scan6_11_2L
#print axioms Binary73.E8T0.scan6_11_2R
#print axioms Binary73.E8T0.scan6_11_3L
#print axioms Binary73.E8T0.scan6_11_3R
#print axioms Binary73.E8T0.scan6_11_4L
#print axioms Binary73.E8T0.scan6_11_4R
#print axioms Binary73.E8T0.scan6_11_5L
#print axioms Binary73.E8T0.scan6_11_5R
#print axioms Binary73.E8T0.scan6_11_6L
#print axioms Binary73.E8T0.scan6_11_6R
#print axioms Binary73.E8T0.scan6_11_7L
#print axioms Binary73.E8T0.scan6_11_7R
#print axioms Binary73.E8T0.group6_11
#print axioms Binary73.E8T0.scan6_12_0L
#print axioms Binary73.E8T0.scan6_12_0R
#print axioms Binary73.E8T0.scan6_12_1L
#print axioms Binary73.E8T0.scan6_12_1R
#print axioms Binary73.E8T0.scan6_12_2L
#print axioms Binary73.E8T0.scan6_12_2R
#print axioms Binary73.E8T0.scan6_12_3L
#print axioms Binary73.E8T0.scan6_12_3R
#print axioms Binary73.E8T0.scan6_12_4L
#print axioms Binary73.E8T0.scan6_12_4R
#print axioms Binary73.E8T0.scan6_12_5L
#print axioms Binary73.E8T0.scan6_12_5R
#print axioms Binary73.E8T0.scan6_12_6L
#print axioms Binary73.E8T0.scan6_12_6R
#print axioms Binary73.E8T0.scan6_12_7L
#print axioms Binary73.E8T0.scan6_12_7R
#print axioms Binary73.E8T0.group6_12

end Binary73.E8T0
