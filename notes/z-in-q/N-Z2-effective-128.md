# N-Z2: Can the 128-variable family be made effective? (conjecture Z-C4)

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-Z2` |
| Addresses | an explicit (specified) quartic defining ℤ in ℚ with fewer than 138 variables |
| Depends on | `N-Z1`; Version 23 manuscript (`manuscripts/quartic_v23.tex`, Glazer repo `2bbbec36`); Brox's `one_conic_quartic128_20261212`, and at Brox commit `b1b71f2` `one_conic_quartic129_20261206` and `one_conic_quartic_20261206` (130) |
| Status | design analysis; nothing built or proved |
| Protocol A | A2 (explicit reasoning) for the readings below; A1 and A3 not done |
| Last updated | 2026-12-23 |

## What makes Version 23 effective, and the 128 family not

**Version 23 (138, specified).** Three slopes `t₀, t₁, t₂`, one per contact list, with shifts

```
t₁ − t₀ = 32 + S₀/2,     t₂ − t₁ = 32 + (S₀ − S₁)/2        (eq. v23:shifts, line 839)
```

The manuscript says (line 842): *"The two differences recover the full field sum of the three
abscissae. This is where the third list enters the effective bound."* The aggregate
`Z_agg = 1 + 3d + Σ x(Q_i) = −54 − 3ρ − (2+2ρ)t₀ + (2+4ρ)t₁ − 2ρt₂` is **affine** in the three
slopes, so `h(Z_agg) ≤ Σ h(t_j) + log 128`. The lower bound `h(Z_agg) ≥ M'²/4 − …` comes from
explicit duplication bounds and real-place positivity. Together they give
`B²_max < 17·Σ h(t_j) + 85` (eq. `v23:aggregate`), and the final inequality holds with about
**0.0204 bits** of margin.

**128 / 129 family (ineffective).** Two slopes and one shift, `F(T + 17) = −6(A + D)²` with
`T = t₁ − t₀` and the **trace** `A = ¼ Tr Σ x(Q_i)`. A trace can cancel between the two
conjugate points, so its lower bound uses a "positive trace theorem" with an ineffective constant
(Von Buhren 2017, as cited in the Version 23 manuscript). The large-`N` absorption
(`B ≥ P_N M`) is a second place where only "sufficiently large `N`" is shown.

## Consequence: the naive Z-C4 gains almost nothing

Making the 128 effective in Version 23's way means restoring the full-sum aggregate, which
needs the **third list** (about 4 variables: slope, square, partial, root) and the **second conic**
that list hangs on (Version 23's tower, 5 variables). Estimate: 128 + ~9 ≈ 137. So the 138
is, in effect, the 128's design made effective.

## Refined target Z-C4′: Version 23's frame with an aligned single pole

The one structural saving left is in the poles.

- Version 23 runs **two** poles, ordinary (weight `c`) and scalar (weight from `R`, the explicit
  scalar of the input). Merging them naively fails: see `hybrid/README.md`, which shows one pole
  tests one parity bit per prime.
- Brox's 130-variable one-conic construction already uses *"a single projective pole for the
  product of the ordinary and scalar tests"*. It works because the scalar `F` enters the contact
  conics, `(w − j)·d_j² = F³·G(t_j)`, which forces `v_p(c)` odd at every prime of odd `v_p(F)`.
  The scalar weight `c_s = c·L_s²` then has the same parity as `c`, and the merged `S` has terms
  in distinct valuation classes mod 4, so nothing cancels.
- In Version 23 the scalar `R` does **not** enter the conics. That is why its two parity bits are
  independent and it needs two poles.

**Z-C4′ (conjecture).** In Version 23's frame (three lists, tower, explicit scalar `R`,
`C = 193¹⁰`), put `R` into the contact conics as the 130 family does with `F`, and replace the two
poles by one aligned product pole. The result is a specified quartic with fewer than 138
variables.

**Variable ledger (rough, unverified).** Version 23 spends about 13 variables on the scalar side
(scalar pole 7, `ScNorm`, `ScS`, `ScW` 2, `Zerror` 2). The 128 family spends about 10 on the
aligned product (`Psi` 2, `Sshort` 2, `Tscaled` 2, `cs`, `ls`, `raw`, `rawinv`). Putting `R` into
the conics may reuse `rinv = K/x86` as the analogue of `J = 1/F`. Plausible range: **133–136**.

## Proof obligations

1. **Alignment lemma.** With `R` in the conics, every prime of odd `v(R)` (the scalar primes
   `ℓ | M`, and 193) forces `v(c)` odd with the right sign: the analogue of lines 17–19 of the
   129 README.
2. **Merged pole soundness.** The analogue of the 128's valuation-class argument, giving all
   scalar inequalities of Version 23 §`v23:scalar` and all ordinary ones of §`v23:local`.
3. **Completeness.** Version 23's witness construction (§`v23:converse`) must still go through
   with `R` inside the conics. The conic solubility conditions change.
4. **Effective constants.** Recompute §`v23:endpoint`. The margin there is about 0.02 bits, and
   any new constant may break it. Then `C = 193¹⁰` may need a larger exponent, which is harmless
   for the variable count.

## Recommended order

Do obligation 4's feasibility first. It is pure computation once the new constants are known,
and it is the cheapest way for the idea to fail. Then do 1, which is local algebra modelled on the
129 README. Obligations 2 and 3 are the long proofs.
