# Negative results on shortening the Version 23 quartic

Prepared 2026-12-23 for possible submission to the `negative_results/` folder of
`JoseBrox/diophantine-z-q_improvements`. **Not submitted.** Submission needs the user's decision
and the remaining Protocol A steps below.

- Paper: [`negative_v23_registers_and_poles.tex`](negative_v23_registers_and_poles.tex)
  (compiled PDF: [`negative_v23_registers_and_poles.pdf`](negative_v23_registers_and_poles.pdf), 5 pages, pdfTeX via Ubuntu texlive).
- Checker: [`check_negative.py`](check_negative.py). Run it with Version 23's
  `research/version23/construction/inputs/quadrics.json` (Glazer repository, commit `2bbbec36`).

## Results

| Result | Statement | Status |
| --- | --- | --- |
| Theorem 1 | None of `c, 1/c, 1/c²` (`x155, x156, x157`) can be deleted by a diagonal rescaling by integer powers of `c`, with arbitrary integer row shifts. | Hand proofs from 4, 4 and 5 rows; z3 confirms all three; **checked in Lean** (`lean/UnitRegisters.lean`, core Lean 4.36.0, axioms `propext` and `Quot.sound` only). |
| Lemma 2 | Soundness half of Version 23's pole rule. | Proved in the paper (elementary). |
| Lemma 3 | Nonzero abscissas on `y² = x³ − Dx` have even valuation at `ℓ ∤ 14`. | Proved in the paper. |
| Proposition 4 | In a design with one native pole of weight `c` on `Ψ = W₀W₁W₂W_s'`, and `c` forced negative and odd at scalar primes, no rational zero has negative odd `v_ℓ(c)` at an inert `ℓ ∉ F₀`. | Proof given; assumes (D0) (the design forces `v(f) > 0` above 193) and (E), which now follows from (D0) and Version 23's definitions. |
| Corollary 5 | Such a design has no zero over infinitely many integers (for example `X = 1`), so it does not define ℤ. | Proof via Chebotarev in `ℚ(√2, √−70)`. Conditional on (D0); a remark explains why the merged pole cannot supply (D0). |

**Deliberately left out** (kept in `../N-Z1-variable-map.md`, `../N-Z2-effective-128.md` and
`../hybrid/README.md`): the duplicate-register test (random evaluation, not a proof); the
failure of Version 23's argument for the product-merge hybrid (a failure of an argument, not a
theorem); and all variable-count estimates.

## Protocol A status

| Step | Requirement | Status |
| --- | --- | --- |
| A1 | Full audit by a frontier model | **done twice** (two independent agents, 2026-12-23). Findings and fixes below. |
| A2 | Explicit reasoning and computations | done: every step written out; `check_negative.py` confirms 37 row terms (including the 30 the proofs use) and reruns the solver |
| A3 | Inventory of cited theorems (published) and conventions | done in §4 of the paper. Unpublished inputs, all made explicit: hypothesis (D0), and Version 23's definitions of the quantities entering the factors (needed for (E)) |
| A4 | Any PR is backed by an update to the research notes | this folder and the links from `N-Z1` and `N-Z2` |

## A1 audit findings and how they were resolved (2026-12-23)

The auditor reran the checker, ran its own z3 check using only the rows cited in the proofs
(all `unsat`), and checked Theorem 1, Lemma 2, Steps 1–3 and 5 and the Corollary's arithmetic
line by line. The square class of `−2400/(105·2²⁰)` is `−70`, with no Legendre-symbol mismatch
for primes up to 3000.

| # | Severity | Finding | Resolution |
| --- | --- | --- | --- |
| 1 | MAJOR | Step 4 used `G = conj(1/x(H−P))`. Version 23 has this only when `v(f) > 0` above 193 (Lemma `v23:shift`), and it gets that from its scalar pole, which the design removes. | Added hypothesis **(D0)**; Proposition 4 and Corollary 5 now assume it; the abstract says so. **Open:** a concrete design must prove (D0). |
| 2 | MAJOR | "An admissible rescaling gives the same projection" is false when deleting `x155` or `x156`. | Reworded: admissibility is necessary, and sufficient only for `x157`. The theorem, a non-existence claim, is unaffected. |
| 3 | MAJOR | "Abscissas have even valuation, Silverman (published)" is mislabelled; it is false for general curves. | Replaced by Lemma 3, proved for `y² = x³ − Dx` with `ℓ ∤ 14`. (E) now follows from it and Version 23's definitions. |
| 4 | MINOR | Inventory omitted Lemma `v23:shift`, rows Q20–Q21, note N-Z2 and Hensel. | Added. |
| 5 | MINOR | Notation: `x86` is coordinate 14 (the scalar `R`); `K` clashed with `ℚ(√2)`; `G_c` undefined. | Fixed. |
| 6 | MINOR | Multiplicity in the weight formula; ambiguous "defining row" for `x156`. | Fixed. |
| 7 | MINOR | `F₀` should name the discriminant of the model. | Now `64D³`, primes 2 and 7. |
| 8 | MINOR | Abstract stated the second result unconditionally. | Made conditional on (D0). |
| 9 | MINOR | Chebotarev is more than needed. | Noted that reciprocity plus Dirichlet suffices. |

## Second A1 audit (2026-12-23)

The second auditor reran the checker, rechecked every hand-proof step and the arithmetic, and
confirmed that all nine first-audit fixes are present. Nothing was CRITICAL.

| # | Severity | Finding | Resolution |
| --- | --- | --- | --- |
| M1 | MAJOR | Proposition 4 needs `v(c)` **negative** and odd. With `v(c)` positive, `s` is a unit and the pole rule gives nothing. | "Negative and odd" in (D3), Proposition 4, Corollary 5 and the abstract. The alignment rows force a negative valuation (Lemma `v23:weight`). |
| 1 | MINOR | Chart identities are rows Q28–Q51, not Q6–Q11 (which are the reference rows). | Fixed. |
| 2 | MINOR | The pole has five rows in seven coordinates. | Fixed. |
| 3 | MINOR | `x(P) = 57/8 − 7√2/2`, so `P` reduces to `O` only above 2. | `F₀` simplified; the `X = 1`, `ℓ = 131` example is now a genuine instance. |
| 4 | MINOR | Remarks shared the theorem counter, so numbering mismatched the README. | Remarks now have their own counter. |
| 5 | MINOR | Only 30 of the 37 checked terms are used. | Text and checker docstring say so. |
| 6 | MINOR | Insufficiency for deleting `x155` or `x156` was asserted, not shown. | Now "we can show sufficiency only for `x157`". |
| 7 | MINOR | Notation clashes (`u`, `F`, `G`, ordering of (D0)). | Deleted register is `𝗎`; (E) names `B_z`, `B_H`; (D0) listed first. |
| 8 | MINOR | Scope of (E) and the inventory. | The design now lists the Version 23 rows it contains; the inventory says where Lemma 3 and reduction to `O` are used. |

Also added: a remark on (D0). The merged pole cannot supply it, because `W₁` can absorb the
condition at 193. So a single aligned pole design either adds a pole-type mechanism for (D0),
and then Corollary 5 applies, or it lacks (D0), and then Version 23's argument at 193 fails.

## Before submitting

1. A1 findings: resolved (above).
2. Brox's `CONTRIBUTING.md` asks for: `python3 scripts/verify.py --full` in his repository, a
   rebuilt and inspected PDF, and an updated file manifest. None of this has been done.
3. Settle (D0) for a concrete design, or keep Proposition 4 explicitly conditional on it.
4. Second audit: done (above). A third pass after these edits is optional; the changes were local.
