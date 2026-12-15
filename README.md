# Three cases of a binary linear [73,8,34] code, checked in Lean

Lean proves that no even binary linear code of length 73, dimension 8 and minimum distance at least 34 has a certain substructure in three cases described below. These are three of the cases of an alternative proof of the known nonexistence of a binary linear $[73,8,34]$ code; the remaining cases are not treated here. **No human expert has yet reviewed this proof.**

## What is proved

Let $C$ be a binary linear code of length 73, dimension 8, with every weight even and minimum distance at least 34. Write $\delta(C)$ for the number of codewords whose weight is divisible by 4 (the zero word included).

A *flag* is a chain of subcodes $V_1 \subset V_2 \subset V_3 \subset V_4 = U$ of $C$ with $\dim V_i = i$ whose supports have sizes 34, 51, 60 and 65. The *outer* coordinates are the 8 coordinates outside the support of $U$. We say $U$ has *no outer weight 3* if no codeword of $C$ has exactly 3 nonzero outer coordinates.

The three cases (called *cells* in the Lean names and in the name of this repository) are distinguished by the weight distribution of the nonzero words of $U$:

| Case | weights of the 15 nonzero words of $U$ |
|---|---|
| A | 34 (12 words), 36 (2 words), 40 (1 word) |
| B | 34 (11 words), 36 (3 words), 38 (1 word) |
| C | 34 (10 words), 36 (5 words) |

**Theorem.** There is no such code $C$ with $\delta(C) = 144$ that has a flag whose last term $U$ has no outer weight 3.

The proof first shows that $U$ is of type A, B or C, and then excludes each type.

In Lean (`Binary73/ThreeCells.lean`):

```lean
theorem Binary73.ThreeCells.excludes_flag_cell
    {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    (p : Binary73.TypeBC.ParentCore C U) : False
```

`ParentCore C U` collects the hypotheses: dimension 8, all weights even, the flag ending at $U$ (`Intrinsic.FlagEnd01`), no outer weight 3 (`Intrinsic.NoOuterThree`), $\delta(C)=144$ (`Intrinsic.delta`), and minimum distance at least 34. The same file proves `types_of_flag` (the last term is of type A, B or C) and `excludes_ABC_cells` (each type is impossible).

### What is not proved here
- That every code in question has such a flag, and the division of the problem by $\delta(C)$ and by outer weight 3. These follow S. Kurz's unpublished notes and are not formalized here. (Given the flag, the split of its last term into types A, B and C is formalized, as `types_of_flag`.)
- The cases with $\delta(C) \ne 144$, or with an outer word of weight 3.
- The nonexistence of a $[73,8,34]$ code as a whole.

## How to check

Install the toolchain in `lean-toolchain` (Lean 4.34.1), then run `lake exe cache get` and `lake build Binary73`. The Mathlib revision is pinned in `lake-manifest.json` (commit `d13f23b7…`). Building `Binary73.ThreeCells` prints `#print axioms` for the three theorems; each should list only `propext`, `Classical.choice` and `Quot.sound`. The build output also contains about 19,000 other `#print axioms` lines and about 1,000 warnings from other modules; the three lines to look at are those printed for `Binary73/ThreeCells.lean` (its lines 244–246).

## Build

The repository contains the Lean source of all 4,459 local modules (the libraries `BinaryBasics`, `CodeArithmetic`, `Binary58`, `Binary60`, `BinaryD26` and `Binary73`). All 4,459 local modules were built from source; the pinned Mathlib dependency and its transitive dependencies used matching prebuilt artifacts.

Measured on 2026-12-14 on a 64 GB Linux machine (6 cores, 12 threads), following exactly the steps above in a fresh copy of an earlier version of this repository (`lake exe cache get`, then `lake build Binary73` with `LEAN_NUM_THREADS=6` and a memory limit of 56 GiB): the build completed all 7,554 Lake jobs (Mathlib and the 4,459 local modules) in 5 h 31 min of wall time, and the largest memory use of a single process was 15.7 GiB. The output printed the three `#print axioms` lines given above. The Lean sources here differ from that version in the names of some modules and identifiers, in two removed `set_option profiler` lines and one removed unused definition, and in comments; the build configuration (`lakefile.lean`, `lake-manifest.json`, `lean-toolchain`) is the same. This version itself was not built with `lake build`.

This version was built on 2026-12-15 on the same machine from an empty output directory with our own job scheduler, which runs `lean` on each module with the same toolchain and the same prebuilt dependencies (at most 12 modules at a time within 56 GiB): all 4,459 local modules eventually compiled successfully, including modules that had to be resubmitted after a failed attempt; the largest memory use of a single module was 15.6 GiB, and the three `#print axioms` lines were as given above. The run was stopped and resumed three times: once to change the order in which modules were submitted, once after two jobs were terminated close to the memory limit that our scheduler had set for them (the scheduler did not record the cause), and once after an error in our scheduler. Its wall time is therefore not a clean measurement. On an earlier version, an uninterrupted run of the same kind took 4 h 44 min of wall time, with a largest memory use of about 15.5 GiB for a single module.

## How the proof works

- First, `types_of_flag` shows that $U$ is of type A, B or C. The weights of the 15 nonzero words of $U$ sum to $8 \cdot 65 = 520$, and a parity argument with the Walsh transform on the columns of $U$ leaves only these three weight distributions.
- Type A (`Binary73.Heavy71C.first_cell_unconditional`): a case analysis on the columns of $C$ over $U$, with finite checks done in the kernel (`decide +kernel`). About 1,100 modules are used only by this part.
- Types B and C: each case is reduced to a 0/1 model in which the 73 columns of $C$ are described by 256 binary column labels, and the model is shown to have no solution. Lean replays certificates for this search in the kernel (`decide +kernel`), and a separate bridge proves that any code in the case yields a solution of the model.
- Both parts use the following fact, proved in `Binary73/Heavy71C` (`heavy71_proved`) without using a classification of codes: every projective even binary linear $[71,7]$ code with minimum distance at least 34 that has a word of weight 34 also has a word of weight at least 62. `projective_of_parentCore` shows that $C$ is projective: there is no zero column, by counting the outer weights of the words outside $U$, and no two equal columns, by the fact above.

The numbers at the end of most module names (for example `F4Diff74` or `E8TableC121`) are internal labels with no mathematical meaning. A few names contain a parameter instead, such as `Heavy71C` for the $[71,7]$ codes above.

A longer written account of the argument, with links to the Lean statements it relies on, is in [PROOF.md](PROOF.md).

## Acknowledgement and role of AI

I thank S. Kurz for sharing his unpublished notes (personal communication). The division of the problem into cases, and the setting of the three cases treated here, follow those notes.

I am not a specialist in coding theory. GPT and Claude developed the proofs and wrote the Lean formalization, and each checked the other's work. Claude coordinated the work. No human expert has yet reviewed this proof.

Hirotaka Shimizu
