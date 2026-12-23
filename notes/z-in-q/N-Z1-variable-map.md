# N-Z1: Where the 138 variables go, and which savings fail

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-Z1` |
| Title | Variable map of the Version 23 quartic and first compression tests |
| Kind | source analysis / computation / conjecture |
| Addresses | new goal: an explicit quartic defining ℤ in ℚ with fewer than 138 variables |
| Depends on | `elliotglazer/diophantine-z-q` at `2bbbec36` (2026-12-23), file `research/version23/construction/inputs/quadrics.json`; `JoseBrox/diophantine-z-q_improvements` at `d3defb6` (2026-12-14) |
| Produces | `scripts/z-in-q/*.py` (analysis scripts); conjectures `Z-C1`, `Z-C2` below |
| Status | exploratory; nothing here is Lean-checked yet |
| Last updated | 2026-12-23 |

## Where the record stands (read from the repositories, 23 December 2026)

| Construction | Variables | Status |
| --- | ---: | --- |
| Version 23, specified quartic (Glazer's main repo) | 138 | current unconditional explicit record; 116 quadratic rows |
| Brox, specified quartic (319-bit member) | 138 | same width, smaller coefficients |
| Brox, one-conic quartic **family** | 128 | threshold ineffective: no specific member is certified |
| Brox, partial circuits | 102–107 | not proved to define ℤ |

So "fewer than 175" is already achieved by others. A new result must go **below 138**.

What Lean covers today: Glazer's repo has a hypothesis-free Lean proof that *some* polynomial
defines ℤ in ℚ, but with about 2.9·10¹¹ variables. Its README states that the Lean proof does
**not** certify the 138-variable quartic. The quartics rest on published arithmetic (Tian–Yuan–
Zhang, Châtelet surfaces, Rédei matrices) that is not in Mathlib.

## The 138 variables by block

Pairs `(a, b)` stand for one element `a + b√2` of ℚ(√2). For example `nd1` is the product
`F·(h+s+t)` in ℚ(√2), and the norm is `a² − 2b²`. The final polynomial is the sum of squares of
116 quadratic rows, so every row must stay **quadratic**.

| Block | Variables | Role (from row shapes) |
| --- | ---: | --- |
| input `x1`, `x37 = x1²` | 2 | the rational input and its square |
| scalar `x76`, `x86`, `rinv` | 3 | rational function of the input and its reciprocal |
| unit `x155 = c`, `x156 = 1/c`, `x157 = 1/c²` | 3 | common weight and its reciprocals |
| test square `x15, x16, x50, x51` | 4 | `T = (x15 + x16√2)²` |
| shared reference `x17–x20, x99, x100` | 6 | reference chart coordinates |
| three detector blocks n, t, z | 3 × 12 = 36 | same template: `F, G, h, s, t, d` in ℚ(√2) |
| contact lists 0, 1, 2 | 13 | one quartic contact curve at three slopes |
| two pole gadgets | 11 + 9 = 20 | ordinary pole and scalar pole, identical templates |
| product chain E, H, VG, mm, W, … | about 40 | normalized products of norm forms |
| tower | 5 | cover / weight tower |

(Exact assignment: `scripts/z-in-q/census.py`.)

## Tests run, all negative

1. **Linear elimination.** No variable is defined linearly by a row and used only linearly
   elsewhere (`linelim.py`). So no variable can be substituted out while keeping rows quadratic.
   This matches the credited "linear reduction to 138".
2. **Unused or single-use variables.** All 138 are used. Five appear in only one row, each as a
   square (`p² = …`): these are square tests and carry arithmetic content.
3. **Removing one of `c, 1/c, 1/c²` by rescaling.** Rescaling each variable by a power of `c`,
   `v ↦ c^e(v)·v`, is a bijection on solutions when `c ≠ 0`, so it cannot change the defining
   property. z3 shows that **no** exponents keep all rows quadratic after removing `x157`,
   `x156` or `x155` (`variants.py`). A minimal conflict for `x157` uses only four rows:
   `VG1.a`, `Lt.a`, `zsum.a` and `sharedT.relation3.0`. The cause is that `x19, x20` must keep
   weight 0 (the dense reference row mixes constants with their squares), yet they share
   `VG1.a` with the term `x157² = 1/c⁴`.
4. **Affine shift plus rescaling.** Shifting `VGia = VGia' + x157` removes the `x157²` terms
   (`shift.py`), but the conflict moves to `Wfinal`, which ties the chain to the pole's norm
   coordinates `x150, x151`. Still infeasible.

5. **Duplicate registers** (`fingerprint2.py`). A solver chooses an acyclic assignment of rows
   to the registers they define, including `.a/.b` row pairs that define an element of ℚ(√2)
   by division. That gives 90 registers, 48 free witnesses (input, `c, 1/c, 1/c²` and 44
   choices) and 26 genuine constraint rows. All variables were then evaluated at random points
   modulo `2^61 − 1`. **No two variables are proportional**, even allowing a factor `k·c^j` with
   `|j| ≤ 4`. *Caveat:* this compares variables as functions of the free witnesses, not on the
   solution set cut out by the 26 constraints. Coincidences that hold only on solutions are
   not tested.

Tests 3–4 agree with Brox's published obstruction "Physical detector weights and Laurent
scaling" (v67), now checked on the current V23 system itself.

Brox's `negative_results/` also excludes several structural ideas, so do not retry them without
reading those first: merging the two pole square tests, sharing first-conic values across pole
certificates, products of contact functions, and fixed rational parity combinations.

**Untested idea: pinning a witness.** There are `138 − 1 − 116 = 21` more variables than
equations beyond the input. If the existence proof could always choose some witness equal to a
fixed constant, that witness could be deleted. But the proof chooses witnesses by approximation
inside open sets, and a fixed constant may break that. This needs a reading of the
"integer witnesses" part of the proof.

## Conjectures

**Z-C1 (compilation is exhausted).** No system with fewer than 138 variables arises from the V23
system by triangular changes of coordinates, meaning rescalings by powers of `c` together with
affine shifts by earlier variables. Then any saving has to change the mathematics, not only the
compilation.
*Evidence:* tests 1–4. *Not yet shown:* general affine shifts across all blocks (the next solver
run), or non-triangular changes.

**Z-C2 (the realistic route below 138).** The savings of the 128-variable one-conic family are
compilation tricks: reusing the raw weight in place of a stored square, and omitting an inverse
register once nonvanishing is forced elsewhere. These carry over to a *specified* member
(explicit `N`) only if its threshold can be made effective. The gap 128 → 138 is therefore an
effectivity problem, not a register problem.
*Evidence:* Brox's `computation/one_conic_quartic128_20261212/README.md`. *Status:* this is a
reading of their text, not checked.

## Comparison with the 128-variable family (added 2026-12-23)

`census.py` run on Brox's `computation/one_conic_quartic128_20261212/system.json` (same file
format). Most blocks are **identical** in both systems: input square, test square, shared
reference, the three n/t/z detector blocks, E0–E2, H0–H2, H, Lt, gS, exsq0, VG0–VG2, mm, zquot,
pT, pZ, and the unit triple `c, 1/c, 1/c²`.

| Only in the 138 (specified) | Variables | Only in the 128 (ineffective) | Variables |
| --- | ---: | --- | ---: |
| scalar pole gadget `scalarPole_{P,Z,X,U,V,p,q}` | 7 | `F, J, A, Hsel, Y2` | 5 |
| `ScW` (2), `ScNorm`, `ScS` | 4 | `Psi` (2), `Sshort` (2), `Tscaled` (2) | 6 |
| explicit input scalar `x76, x86, rinv` | 3 | `raw, rawinv, cs, ls` | 4 |
| tower | 5 | | |
| third contact list (`slope2` + 3) | 4 | | |
| `Zerror` pair | 2 | | |

The main structural difference: **the 138 runs two native pole gadgets (ordinary and scalar);
the 128 runs one**, folding the scalar data into it through
`S = 1 + c²f² + cℓ²V² + c³ℓ²T²` and the single pole `7c/[9(1+cΘ)²]`. The price is that the
128's anchor `N` must be "sufficiently large", with no computable bound. The 138's separate
explicit scalar and second pole are what make `N = 10` usable.

**Z-C3 (hybrid; the most promising lead found so far).** Keep the 138's effective input scalar
(`x76, x86, rinv`) but replace its second pole gadget, and the blocks serving only it, by the
128's single combined pole. The result would be a *specified* quartic with fewer than 138
variables.
*What decides it:* whether the 138's explicit height argument for the scalar still works when
its pole test is merged. The 128 proof gets that step only for large ineffective `N`.
*Known risks:* Brox's v135 obstruction (fixed rational-function pole mergers fail for
independent scalar inputs) is a different setting but a warning. I have not built the hybrid, so
I give no variable count.
*Before working on it:* ask Brox whether this hybrid has been tried.
*Built 2026-12-23:* candidate `hybrid/system133p.json` (133 variables, one pole on `(7/16)·b_ord·b_sc`).
*Verdict 2026-12-23:* not viable by Version 23's argument. One pole tests one parity bit per
prime, and the rows let `c` and the scalar `R` both have odd valuation at a scalar prime. See
`hybrid/README.md`.

**Z-C4 (successor to Z-C3).** Make the 128 family effective: keep its aligned single-pole design
(scalar weight `c·L_s²`, odd `v(c)` forced at scalar primes) and replace its ineffective height
step (a "positive trace theorem" with an inexplicit constant) by Version 23's effective
split-contact estimate (§V23.6). If it works, it gives a specified quartic with at most 128
variables. *Pre-check (2026-12-23):* Version 23 makes the aggregate step effective by explicit computation:
`B²_max < 17·Σ_{j=0}^{2} h(t_j) + 85` (eq. `v23:aggregate`), using **three** contact lists. Its
final inequality `H_0²·T_0 < (9/10)²·B_0⁴` holds with only **about 0.0204 bits of margin**. That
margin depends on the exact constants `K_o`, the 17, the tag `p⁷` and the amplifications `p⁻², p⁻⁴⁰`
at `C = p¹⁰`. The 128 family uses two lists. So Z-C4 likely needs the third list back (about 4
variables) and a fresh constant computation, which may lose the thin margin. A realistic target
is therefore about 132–135 variables, not 128, and that estimate is unverified.
*Follow-up:* see `N-Z2-effective-128.md`. The naive port lands near 137; the refined target Z-C4′
(Version 23's frame with an aligned single pole) was estimated at 133–136, but is **refuted as designed**: it has
no zero over most integers, and the known repair brings it to about 137–140. See `N-Z2`.

## Write-up of the negative results

`negative/` holds a paper with two proved obstructions, a checker, and the Protocol A status:
the unit registers cannot be rescaled away (Theorem 1), and the aligned single-pole design has no
zero over infinitely many integers (Corollary 4). See `negative/README.md`.

## Frontier leads checked (2026-12-23)

- **Affine rows.** Neither the 138 nor Brox's 128 has a row of degree at most 1, so no variable
  can be removed by affine substitution. (This corrects the scope of test 1, which only covered
  variables used linearly everywhere.)
- **Third slope as a polynomial in the other two.** Saves 4 variables on paper, but fixes the
  free slope `t₀`, which Version 23's witness construction uses to select contact primes.
  Completeness would break.
- **Simpler scalar `R`.** Every variant found that keeps `R`'s odd primes and its valuation at
  193 still needs three registers.
- **Brox's 95-variable quartic** (`computation/mordell_twist95_20261208`, commit `1d39d9c`).
  It assumes a **uniform height bound for all quadratic points** on a fixed genus-7 curve,
  `h(g) ≤ A(1 + log|disc K|)`. That is an effective-Mordell (Vojta-type) conjecture, open, and
  not reachable by Chabauty–Coleman, which works one field at a time. The family is also
  ineffective.
- **Brox's 102–107 circuits.** These need a power bound `η > 1/1025` for a four-contact odd
  mass. Only qualitative divergence is proved (genus-seven double cover). This is an open
  analytic problem.

**Conclusion.** Every large cut found so far rests on an open conjecture, and every elementary
cut tried here fails. No realistic route below 138 was found in this session.

## What Lean can and cannot do here

- **Can do:** a compression certificate. If a new system `P'` is obtained from V23, Lean can
  prove `∀ q, (∃ w, P138(q, w) = 0) ↔ (∃ w', P'(q, w') = 0)`. That is finite algebra, and it
  gives "P' defines ℤ **if** V23 does". That claim is honest, but it is relative to the
  manuscript.
- **Can also do:** a Lean proof of the four-row obstruction in test 3. It is small, but it is a
  negative result.
- **Cannot do now:** prove that any explicit quartic defines ℤ from scratch. That needs the
  elliptic-curve arithmetic, which is not formalized.

## Procedure: Protocol A for informal verification

This project follows "Protocol A" from a talk slide, *Protocols for informal math verification*.
The slide says Protocol A is "sufficient to weed out almost all hallucinations from frontier
models". Every claim in this track that is not checked in Lean must pass all four steps before
it is called verified. The table records the current status.

| Step | What it requires | How this track applies it | Status for N-Z1 |
| --- | --- | --- | --- |
| A1 | Full audit by a frontier model | An independent model session reads the note, the scripts and the cited files, and must not reuse this session's reasoning. Its findings are recorded in this note. | **not done** |
| A2 | Explicit reasoning and computations wherever possible | Each claim states its argument, or names the script and input that produced it, so anyone can rerun it. Solver "unsat" results cite the conflicting rows. | done for tests 1–4 (`scripts/z-in-q/`) |
| A3 | Inventory of cited theorems, which must be **published**, and of the conventions used | Keep a table of every theorem used, with its source, version and hypotheses, and of conventions (variable counting includes the input; pairs `(a, b)` mean `a + b√2`). Preprints and unpublished notes are marked as such and cannot carry a claim. | started: this note cites only repository files, not theorems. The table is still to write. |
| A4 | Every PR is backed by an update to the cumulative research notes | No commit or PR on this track without a matching update under `notes/z-in-q/`. A contribution to Glazer's or Brox's repository must also update their research notes, as their contribution rules ask. | in force from now |

A Lean proof replaces A1–A3 for the statement it proves, but only for that statement. A
compression certificate (see above) is still relative to the V23 manuscript, so the manuscript's
own claims keep their Protocol A status.

## Next steps

1. Extend the z3 search to general affine shifts (test Z-C1 properly).
2. Read the one-conic 128 construction row by row, and list which of its tricks the
   three-label 138 lacks.
3. Only once a concrete 137-variable system exists: write its Lean compression certificate.
