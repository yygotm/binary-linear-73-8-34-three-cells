import Lake
open Lake DSL

package binary73ThreeCells where
  weakLeanArgs := #["-j1"]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib BinaryBasics
lean_lib CodeArithmetic
lean_lib Binary58
lean_lib Binary60
lean_lib BinaryD26
lean_lib Binary73 where
  roots := #[`Binary73.ThreeCells, `Binary73.TypeBC.BridgeAxioms]
  globs := #[.submodules `Binary73]
