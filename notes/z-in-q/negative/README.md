# Negative results on shortening the Version 23 quartic

Prepared 2026-12-23 for possible submission to the `negative_results/` folder of
`JoseBrox/diophantine-z-q_improvements`. **Not submitted.** Submission needs the user's decision
and the remaining Protocol A steps below.

- Paper: [`negative_v23_registers_and_poles.tex`](negative_v23_registers_and_poles.tex)
  (not compiled here: this container has no TeX installation).
- Checker: [`check_negative.py`](check_negative.py). Run it with Version 23's
  `research/version23/construction/inputs/quadrics.json` (Glazer repository, commit `2bbbec36`).

## Results

| Result | Statement | Status |
| --- | --- | --- |
| Theorem 1 | None of `c, 1/c, 1/c²` (`x155, x156, x157`) can be deleted by a diagonal rescaling by integer powers of `c`, with arbitrary integer row shifts. | Hand proofs from 4, 4 and 5 rows; z3 confirms all three. |
| Lemma 2 | Soundness half of Version 23's pole rule. | Proved in the paper (elementary). |
| Proposition 3 | In a design with one native pole of weight `c` on `Ψ = W₀W₁W₂W_s'`, and `c` forced odd at scalar primes, no rational zero has odd `v_ℓ(c)` at an inert `ℓ ∉ F₀`. | Proof given; assumes hypothesis (E). |
| Corollary 4 | Such a design has no zero over infinitely many integers, so it does not define ℤ. | Proof via Chebotarev in `ℚ(√2, √−70)`. |

**Deliberately left out** (kept in `../N-Z1-variable-map.md`, `../N-Z2-effective-128.md` and
`../hybrid/README.md`): the duplicate-register test (random evaluation, not a proof); the
failure of Version 23's argument for the product-merge hybrid (a failure of an argument, not a
theorem); and all variable-count estimates.

## Protocol A status

| Step | Requirement | Status |
| --- | --- | --- |
| A1 | Full audit by a frontier model | **in progress** (independent agent, 2026-12-23); findings to be recorded here |
| A2 | Explicit reasoning and computations | done: every step written out; `check_negative.py` confirms the 37 row terms used and reruns the solver |
| A3 | Inventory of cited theorems (published) and conventions | done in §4 of the paper. One unpublished input remains: hypothesis (E) for `Z`, `T` and the chart entries, taken from the Version 23 manuscript and **stated as a hypothesis** |
| A4 | Any PR is backed by an update to the research notes | this folder and the links from `N-Z1` and `N-Z2` |

## Before submitting

1. Resolve the A1 findings.
2. Brox's `CONTRIBUTING.md` asks for: `python3 scripts/verify.py --full` in his repository, a
   rebuilt and inspected PDF, and an updated file manifest. None of this has been done.
3. Ideally, remove hypothesis (E) for `Z`, `T` and the chart entries by proving it from the
   definitions, or by citing a published source.
