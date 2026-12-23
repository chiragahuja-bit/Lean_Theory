# Hybrid candidate H133 (conjecture Z-C3)

**Status: CANDIDATE. Not shown to define ℤ in ℚ.** The rows are quadratic and the count is
exact. Nothing else is claimed. Protocol A: A2 done for the construction only; A1 and A3 not done.

- System: [`system133.json`](system133.json): 133 variables (input `x1` included), 113 rows.
- Builder: [`../../../scripts/z-in-q/build_hybrid.py`](../../../scripts/z-in-q/build_hybrid.py),
  run on Version 23's `research/version23/construction/inputs/quadrics.json`.

## The change

Version 23 uses one gadget twice. Write `Pole(w, Ψ)` for the nine variables
`N, S, P, Z, X, U, V, p, q` with rows

```
N = Ψa² − 2Ψb²            N·S = N + 2·(1/w)·Ψa
9w·P = 7p²,  9w·Z = 7q²,  X = 1 − P·Z,  9U·V = 9S² − 7w,  ratio row in P, Z, X, U, V
```

(the ordinary pole has exactly these rows with `w = c`). Version 23 runs `Pole(c, W)` and
`Pole(K·x86, ScW)`, where `x86` is the explicit scalar of the input and `K` a 47-digit constant.

H133 runs **one** pole, `Pole(c·x86, Ψ)` with `Ψ = W·(1 + ScW)` in ℚ(√2). The new registers are
`cw = c·x86`, `iw = 1/(c·x86) = x156·rinv/K_r`, and `Ψa, Ψb`. The scalar pole, `ScNorm` and `ScS`
are removed: 138 − 9 + 4 = 133.

The weight is `c·x86`, not `c`, because a pole only tests primes where its weight has odd
valuation. With weight `c` alone it would never see the primes of `x86`.

## What must be proved (open)

1. **Soundness at scalar primes.** Where the old scalar pole acted, the merged pole must give the
   same conclusion about `ScW`. This needs `W` and `c` to behave like units there, so that the
   scalar factor dominates. The 128 family proves its analogue with a valuation-class argument
   (the terms of `S` lie in distinct nonzero classes mod 4).
2. **Soundness at ordinary primes.** Symmetrically, `1 + ScW` must not disturb the ordinary
   conclusion. It should reduce to 1 at those primes.
3. **Degenerate case.** If `W = 0` or `1 + ScW = 0`, then `Ψ = 0` and the rows
   `N = 0, N·S = 2·iw·Ψa` hold for any `S`. Check that other rows exclude this, as Version 23 must
   exclude `N(W) = 0`.
4. **Completeness — the main risk.** For each integer input, the witnesses must make the merged
   pole soluble, which ties the square class of `c·x86` to the argument. Brox's negative result
   *Combining pole certificates* (v16) says that sharing pole data "requires matching input
   square classes". It must be checked whether the witness construction can align the classes of
   `c` and `x86`, or whether that result rules H133 out.
5. **Constants.** The old scalar pole carried a constant `K` in its weight, and constants change
   square classes. `c·x86` may need a constant factor (for example `K·c·x86/9`).

If item 4 fails, H133 fails. Items 1–3 are the analogue of the 128 family's valuation proof.

## How to attack it

Read Version 23's proof of the scalar pole (manuscript `quartic_v23.tex`, the scalar section on
pp. 12–41 per `DEPENDENCIES.md`) next to the 128 README's sections "Arbitrary rational solutions"
and "Integer witnesses". Then answer item 4 first, because it can kill the idea fastest.
