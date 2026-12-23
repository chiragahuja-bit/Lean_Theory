# N-Z3: The mass estimate behind the 102–107-variable circuits

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-Z3` |
| Addresses | the gap 138 → 107 (Brox's quotient-compressed circuits) |
| Sources | Brox `computation/native_quotient_compression_20261207` (commit `b42f6d4`); `papers/elliptic_divisibility/qualitative_mass_and_twist_finiteness_20261207` (commit `d1060d3`) |
| Status | study only; no new theorem |
| Last updated | 2026-12-23 |

## The statement needed

- **Curve and points.** `E: y² = x³ − 2x` (CM by ℤ[i]), `P = (9/4, −21/8)`, and `W_j = [j]P`.
  Since `x(P)` is a square and `x` mod squares is a homomorphism here, `x(W_j) = g_j²` for every
  `j`. Put `η = y/g`, so `η² = g⁴ − 2`.
- **The function.** `f = g(4g² − 9)/η` on `C: η² = g⁴ − 2`. It has six simple zeros and six
  simple poles.
- **The mass.** `L_all(j) = Σ |v_p(f(W_j))|·log p` over primes outside a fixed set where
  `v_p(f(W_j))` is odd. Up to fixed primes this is the log of the squarefree part of `f(W_j)`.
  The odd primes split into four supports: the denominator of `g`, the numerator of `g`, `η`,
  and `4g² − 9`.
- **Needed (107 variables, anchor `A = 1025`):** a uniform `L_all(j) ≥ κ·|j|^θ` with
  `θ > 1/1025`. Smaller widths need `θ > 1/A` with `A = 2^(a−1) + 1`, for example `θ > 1/33` at
  102 variables. Alternatively, a uniform "coverage fraction" `L_R ≥ θ·h(X)` with
  `θ > 7/1920` at 107 variables.

## What is proved

**Qualitative divergence, `L_all(j) → ∞` (Brox's group, unconditional).** If `L_all(j)`
stayed bounded, `f(W_j)` would lie in finitely many square classes `d`. Each twist
`C_d: d·w² = f` has genus 7 (Riemann–Hurwitz with 12 simple branch points), so by Faltings it
has finitely many rational points. This is ineffective and gives no rate.

## Literature check (2026-12-23)

- I found no unconditional lower bound for squarefree parts of elliptic divisibility sequence
  terms. The closest statement, that every term has a primitive divisor occurring to an **odd**
  power, is the Cornelissen–Zahidi **conjecture** ([arXiv:1009.0872](https://arxiv.org/pdf/1009.0872)).
- For Lucas sequences, even the qualitative statement (finitely many terms with squarefree part
  on a fixed prime set) is proved in recent work only under the number-field abc conjecture
  ([arXiv:2605.24909](https://arxiv.org/abs/2605.24909)). Murty–Wong treat squarefree parts of
  Lucas and Lehmer terms under abc ([paper](https://mast.queensu.ca/~murty/murty-wong.pdf)).
- Primitive divisors themselves are known, effectively and uniformly in some CM cases
  (Streng's thesis, [pdf](https://pub.math.leidenuniv.nl/~strengtc/mthesis.pdf); Ingram–Silverman,
  [chapter](https://link.springer.com/chapter/10.1007/978-1-4614-1260-1_12)), but with no
  control of exponent parity. A single primitive prime gives only `log p ≳ log j`, not `j^θ`.

**Assessment.** A power-rate lower bound for the log of the squarefree part along a cyclic
group of points looks out of reach of current unconditional methods. It would follow from abc
or weaker abc-type hypotheses, which is consistent with Brox's tables: under ordinary abc they
reach 48 quartic variables. This is a judgement from the sources above, not a proved barrier.

## Numerics (illustration only)

`scripts/z-in-q/mass_small.py` factors `f(W_j)` for small `j`. It counts odd primes outside
`{2, 3, 7}`, a slightly smaller exclusion set than the circuit's.

| j | size of `f(W_j)` (digits) | `L_all(j)` approx. | `L_all/j²` |
| ---: | ---: | ---: | ---: |
| 2 | 12 | 21.8 | 5.4 |
| 3 | 27 | 50.5 | 5.6 |
| 4 | 50 | 105.9 | 6.6 |
| 5 | 77 | 163.5 | 6.5 |
| 6 | 114 | 252.5 | 7.0 |
| 7 | 152 | 340.4 | 6.9 |
| 8 | 202 | 458.2 | 7.2 |

(`j = 1` is excluded: `f(P) = 0`.) The squarefree part is essentially the whole number,
`L_all ≈ 7j²`, consistent with the heuristic `L_all(j) ≍ ĥ·j²` and enormously above
`j^{1/1025}`. Small cases say nothing about whether the bound holds for every `j`.

## Possible angles, with a basic check of each

| Angle | Idea | Check |
| --- | --- | --- |
| Primitive divisors | `v_p(B_{km}) = v_p(B_m) + v_p(k)` gives odd primes from each divisor of `j`. | Needs parity control: the Cornelissen–Zahidi conjecture. Even then, prime `j` gives only `log j`. |
| CM structure | `E` has CM by ℤ[i]; the sequence is Lucas-like over ℤ[i]. | Reduces to Gaussian Lucas squarefree parts, which are equally open. |
| Baker / elliptic logarithms | Effective bounds for S-integral points with explicit S-dependence. | The points here are rational, not S-integral for a fixed S. No reduction found. |
| Change the design | Ask for a weaker, provable property (for example "has a primitive divisor"). | Would need a new circuit. Not explored. |

## Conclusion

The 107 route needs a quantitative strengthening of a Faltings-type finiteness result. That
appears to be an open problem of roughly weak-abc strength. No realistic route was found in
this session, so it stays recorded as an open target.
