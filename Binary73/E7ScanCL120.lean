import Binary73.E7Check120
import Binary73.E7ETable120
import Binary73.E5TableC118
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

theorem scan2_0_0L : groupOK es0L Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_0R : groupOK es0R Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_1L : groupOK es1L Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_1R : groupOK es1R Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_2L : groupOK es2L Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_2R : groupOK es2R Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_3L : groupOK es3L Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_3R : groupOK es3R Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_4L : groupOK es4L Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_4R : groupOK es4R Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_5L : groupOK es5L Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_5R : groupOK es5R Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_6L : groupOK es6L Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_6R : groupOK es6R Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_7L : groupOK es7L Binary73.E5T3.fs2_0 = true := by decide +kernel
theorem scan2_0_7R : groupOK es7R Binary73.E5T3.fs2_0 = true := by decide +kernel

theorem group2_0 : groupOK blocks.flatten Binary73.E5T3.fs2_0 = true :=
  join_blocks Binary73.E5T3.fs2_0
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs2_0) scan2_0_0L scan2_0_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs2_0) scan2_0_1L scan2_0_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs2_0) scan2_0_2L scan2_0_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs2_0) scan2_0_3L scan2_0_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs2_0) scan2_0_4L scan2_0_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs2_0) scan2_0_5L scan2_0_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs2_0) scan2_0_6L scan2_0_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs2_0) scan2_0_7L scan2_0_7R)

theorem scan2_1_0L : groupOK es0L Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_0R : groupOK es0R Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_1L : groupOK es1L Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_1R : groupOK es1R Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_2L : groupOK es2L Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_2R : groupOK es2R Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_3L : groupOK es3L Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_3R : groupOK es3R Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_4L : groupOK es4L Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_4R : groupOK es4R Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_5L : groupOK es5L Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_5R : groupOK es5R Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_6L : groupOK es6L Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_6R : groupOK es6R Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_7L : groupOK es7L Binary73.E5T3.fs2_1 = true := by decide +kernel
theorem scan2_1_7R : groupOK es7R Binary73.E5T3.fs2_1 = true := by decide +kernel

theorem group2_1 : groupOK blocks.flatten Binary73.E5T3.fs2_1 = true :=
  join_blocks Binary73.E5T3.fs2_1
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs2_1) scan2_1_0L scan2_1_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs2_1) scan2_1_1L scan2_1_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs2_1) scan2_1_2L scan2_1_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs2_1) scan2_1_3L scan2_1_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs2_1) scan2_1_4L scan2_1_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs2_1) scan2_1_5L scan2_1_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs2_1) scan2_1_6L scan2_1_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs2_1) scan2_1_7L scan2_1_7R)

theorem scan2_2_0L : groupOK es0L Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_0R : groupOK es0R Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_1L : groupOK es1L Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_1R : groupOK es1R Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_2L : groupOK es2L Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_2R : groupOK es2R Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_3L : groupOK es3L Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_3R : groupOK es3R Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_4L : groupOK es4L Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_4R : groupOK es4R Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_5L : groupOK es5L Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_5R : groupOK es5R Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_6L : groupOK es6L Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_6R : groupOK es6R Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_7L : groupOK es7L Binary73.E5T3.fs2_2 = true := by decide +kernel
theorem scan2_2_7R : groupOK es7R Binary73.E5T3.fs2_2 = true := by decide +kernel

theorem group2_2 : groupOK blocks.flatten Binary73.E5T3.fs2_2 = true :=
  join_blocks Binary73.E5T3.fs2_2
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs2_2) scan2_2_0L scan2_2_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs2_2) scan2_2_1L scan2_2_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs2_2) scan2_2_2L scan2_2_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs2_2) scan2_2_3L scan2_2_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs2_2) scan2_2_4L scan2_2_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs2_2) scan2_2_5L scan2_2_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs2_2) scan2_2_6L scan2_2_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs2_2) scan2_2_7L scan2_2_7R)

theorem scan2_3_0L : groupOK es0L Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_0R : groupOK es0R Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_1L : groupOK es1L Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_1R : groupOK es1R Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_2L : groupOK es2L Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_2R : groupOK es2R Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_3L : groupOK es3L Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_3R : groupOK es3R Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_4L : groupOK es4L Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_4R : groupOK es4R Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_5L : groupOK es5L Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_5R : groupOK es5R Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_6L : groupOK es6L Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_6R : groupOK es6R Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_7L : groupOK es7L Binary73.E5T3.fs2_3 = true := by decide +kernel
theorem scan2_3_7R : groupOK es7R Binary73.E5T3.fs2_3 = true := by decide +kernel

theorem group2_3 : groupOK blocks.flatten Binary73.E5T3.fs2_3 = true :=
  join_blocks Binary73.E5T3.fs2_3
    (join_halves (xs := es0L) (ys := es0R) (fs := Binary73.E5T3.fs2_3) scan2_3_0L scan2_3_0R)
    (join_halves (xs := es1L) (ys := es1R) (fs := Binary73.E5T3.fs2_3) scan2_3_1L scan2_3_1R)
    (join_halves (xs := es2L) (ys := es2R) (fs := Binary73.E5T3.fs2_3) scan2_3_2L scan2_3_2R)
    (join_halves (xs := es3L) (ys := es3R) (fs := Binary73.E5T3.fs2_3) scan2_3_3L scan2_3_3R)
    (join_halves (xs := es4L) (ys := es4R) (fs := Binary73.E5T3.fs2_3) scan2_3_4L scan2_3_4R)
    (join_halves (xs := es5L) (ys := es5R) (fs := Binary73.E5T3.fs2_3) scan2_3_5L scan2_3_5R)
    (join_halves (xs := es6L) (ys := es6R) (fs := Binary73.E5T3.fs2_3) scan2_3_6L scan2_3_6R)
    (join_halves (xs := es7L) (ys := es7R) (fs := Binary73.E5T3.fs2_3) scan2_3_7L scan2_3_7R)

#check Binary73.E7T1.scan2_0_0L
#check Binary73.E7T1.scan2_0_0R
#check Binary73.E7T1.scan2_0_1L
#check Binary73.E7T1.scan2_0_1R
#check Binary73.E7T1.scan2_0_2L
#check Binary73.E7T1.scan2_0_2R
#check Binary73.E7T1.scan2_0_3L
#check Binary73.E7T1.scan2_0_3R
#check Binary73.E7T1.scan2_0_4L
#check Binary73.E7T1.scan2_0_4R
#check Binary73.E7T1.scan2_0_5L
#check Binary73.E7T1.scan2_0_5R
#check Binary73.E7T1.scan2_0_6L
#check Binary73.E7T1.scan2_0_6R
#check Binary73.E7T1.scan2_0_7L
#check Binary73.E7T1.scan2_0_7R
#check Binary73.E7T1.group2_0
#check Binary73.E7T1.scan2_1_0L
#check Binary73.E7T1.scan2_1_0R
#check Binary73.E7T1.scan2_1_1L
#check Binary73.E7T1.scan2_1_1R
#check Binary73.E7T1.scan2_1_2L
#check Binary73.E7T1.scan2_1_2R
#check Binary73.E7T1.scan2_1_3L
#check Binary73.E7T1.scan2_1_3R
#check Binary73.E7T1.scan2_1_4L
#check Binary73.E7T1.scan2_1_4R
#check Binary73.E7T1.scan2_1_5L
#check Binary73.E7T1.scan2_1_5R
#check Binary73.E7T1.scan2_1_6L
#check Binary73.E7T1.scan2_1_6R
#check Binary73.E7T1.scan2_1_7L
#check Binary73.E7T1.scan2_1_7R
#check Binary73.E7T1.group2_1
#check Binary73.E7T1.scan2_2_0L
#check Binary73.E7T1.scan2_2_0R
#check Binary73.E7T1.scan2_2_1L
#check Binary73.E7T1.scan2_2_1R
#check Binary73.E7T1.scan2_2_2L
#check Binary73.E7T1.scan2_2_2R
#check Binary73.E7T1.scan2_2_3L
#check Binary73.E7T1.scan2_2_3R
#check Binary73.E7T1.scan2_2_4L
#check Binary73.E7T1.scan2_2_4R
#check Binary73.E7T1.scan2_2_5L
#check Binary73.E7T1.scan2_2_5R
#check Binary73.E7T1.scan2_2_6L
#check Binary73.E7T1.scan2_2_6R
#check Binary73.E7T1.scan2_2_7L
#check Binary73.E7T1.scan2_2_7R
#check Binary73.E7T1.group2_2
#check Binary73.E7T1.scan2_3_0L
#check Binary73.E7T1.scan2_3_0R
#check Binary73.E7T1.scan2_3_1L
#check Binary73.E7T1.scan2_3_1R
#check Binary73.E7T1.scan2_3_2L
#check Binary73.E7T1.scan2_3_2R
#check Binary73.E7T1.scan2_3_3L
#check Binary73.E7T1.scan2_3_3R
#check Binary73.E7T1.scan2_3_4L
#check Binary73.E7T1.scan2_3_4R
#check Binary73.E7T1.scan2_3_5L
#check Binary73.E7T1.scan2_3_5R
#check Binary73.E7T1.scan2_3_6L
#check Binary73.E7T1.scan2_3_6R
#check Binary73.E7T1.scan2_3_7L
#check Binary73.E7T1.scan2_3_7R
#check Binary73.E7T1.group2_3

#print axioms Binary73.E7T1.scan2_0_0L
#print axioms Binary73.E7T1.scan2_0_0R
#print axioms Binary73.E7T1.scan2_0_1L
#print axioms Binary73.E7T1.scan2_0_1R
#print axioms Binary73.E7T1.scan2_0_2L
#print axioms Binary73.E7T1.scan2_0_2R
#print axioms Binary73.E7T1.scan2_0_3L
#print axioms Binary73.E7T1.scan2_0_3R
#print axioms Binary73.E7T1.scan2_0_4L
#print axioms Binary73.E7T1.scan2_0_4R
#print axioms Binary73.E7T1.scan2_0_5L
#print axioms Binary73.E7T1.scan2_0_5R
#print axioms Binary73.E7T1.scan2_0_6L
#print axioms Binary73.E7T1.scan2_0_6R
#print axioms Binary73.E7T1.scan2_0_7L
#print axioms Binary73.E7T1.scan2_0_7R
#print axioms Binary73.E7T1.group2_0
#print axioms Binary73.E7T1.scan2_1_0L
#print axioms Binary73.E7T1.scan2_1_0R
#print axioms Binary73.E7T1.scan2_1_1L
#print axioms Binary73.E7T1.scan2_1_1R
#print axioms Binary73.E7T1.scan2_1_2L
#print axioms Binary73.E7T1.scan2_1_2R
#print axioms Binary73.E7T1.scan2_1_3L
#print axioms Binary73.E7T1.scan2_1_3R
#print axioms Binary73.E7T1.scan2_1_4L
#print axioms Binary73.E7T1.scan2_1_4R
#print axioms Binary73.E7T1.scan2_1_5L
#print axioms Binary73.E7T1.scan2_1_5R
#print axioms Binary73.E7T1.scan2_1_6L
#print axioms Binary73.E7T1.scan2_1_6R
#print axioms Binary73.E7T1.scan2_1_7L
#print axioms Binary73.E7T1.scan2_1_7R
#print axioms Binary73.E7T1.group2_1
#print axioms Binary73.E7T1.scan2_2_0L
#print axioms Binary73.E7T1.scan2_2_0R
#print axioms Binary73.E7T1.scan2_2_1L
#print axioms Binary73.E7T1.scan2_2_1R
#print axioms Binary73.E7T1.scan2_2_2L
#print axioms Binary73.E7T1.scan2_2_2R
#print axioms Binary73.E7T1.scan2_2_3L
#print axioms Binary73.E7T1.scan2_2_3R
#print axioms Binary73.E7T1.scan2_2_4L
#print axioms Binary73.E7T1.scan2_2_4R
#print axioms Binary73.E7T1.scan2_2_5L
#print axioms Binary73.E7T1.scan2_2_5R
#print axioms Binary73.E7T1.scan2_2_6L
#print axioms Binary73.E7T1.scan2_2_6R
#print axioms Binary73.E7T1.scan2_2_7L
#print axioms Binary73.E7T1.scan2_2_7R
#print axioms Binary73.E7T1.group2_2
#print axioms Binary73.E7T1.scan2_3_0L
#print axioms Binary73.E7T1.scan2_3_0R
#print axioms Binary73.E7T1.scan2_3_1L
#print axioms Binary73.E7T1.scan2_3_1R
#print axioms Binary73.E7T1.scan2_3_2L
#print axioms Binary73.E7T1.scan2_3_2R
#print axioms Binary73.E7T1.scan2_3_3L
#print axioms Binary73.E7T1.scan2_3_3R
#print axioms Binary73.E7T1.scan2_3_4L
#print axioms Binary73.E7T1.scan2_3_4R
#print axioms Binary73.E7T1.scan2_3_5L
#print axioms Binary73.E7T1.scan2_3_5R
#print axioms Binary73.E7T1.scan2_3_6L
#print axioms Binary73.E7T1.scan2_3_6R
#print axioms Binary73.E7T1.scan2_3_7L
#print axioms Binary73.E7T1.scan2_3_7R
#print axioms Binary73.E7T1.group2_3

end Binary73.E7T1
