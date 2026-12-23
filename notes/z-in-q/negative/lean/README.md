# Theorem 1 in Lean

[`UnitRegisters.lean`](UnitRegisters.lean) checks the combinatorial core of Theorem 1 of
[`../negative_v23_registers_and_poles.tex`](../negative_v23_registers_and_poles.tex): none of the
unit registers `x155 = c`, `x156 = 1/c`, `x157 = 1/c²` of Version 23 can be deleted by a
diagonal rescaling by integer powers of `c`.

- **Checked with** Lean `v4.36.0` (the repository's toolchain), Lean core only, no Mathlib:
  `lean UnitRegisters.lean`. It compiles in about 2 seconds.
- **Axioms:** each of the three theorems depends only on `propext` and `Quot.sound`. There is no
  `sorry` and no added axiom.

## What exactly is proved

For each deleted register, the theorem takes as hypotheses the admissibility condition of
**every** term of the cited Version 23 rows (68, 68 and 38 terms). It proves that these conditions
have no common integer solution. A rescaling of the whole 116-row system would have to satisfy
them, so none exists. The proof first discards the hypotheses the hand proof doesn't use, then
calls `omega`.

## What is not formalized

- **The link to the data.** The hypotheses are generated from
  `research/version23/construction/inputs/quadrics.json` (Glazer repository, commit `2bbbec36`)
  by [`gen_lean_unit_registers.py`](../../../../scripts/z-in-q/gen_lean_unit_registers.py).
  Lean does not read that file. To re-derive the statement, rerun the generator and compare:

  ```sh
  python3 -I scripts/z-in-q/gen_lean_unit_registers.py PATH/quadrics.json /tmp/U.lean
  diff /tmp/U.lean notes/z-in-q/negative/lean/UnitRegisters.lean
  ```
- **The model.** The step from "a rescaling turning the rows into quadratic rows" to these
  integer conditions is the definition in §2 of the paper, stated in the file's header. It is
  not itself formalized.

## Installing Lean here

`release.lean-lang.org` is blocked in this cloud session, so the toolchain was taken from GitHub:
the release asset `lean-4.36.0-linux.tar.zst` of `leanprover/lean4`, linked with
`elan toolchain link v4.36.0 <dir>`.
