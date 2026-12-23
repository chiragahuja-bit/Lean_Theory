# N-Z2: Can the 128-variable family be made effective? (conjecture Z-C4)

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-Z2` |
| Addresses | an explicit (specified) quartic defining ℤ in ℚ with fewer than 138 variables |
| Depends on | `N-Z1`; Version 23 manuscript (`manuscripts/quartic_v23.tex`, Glazer repo `2bbbec36`); Brox's `one_conic_quartic128_20261212`, and at Brox commit `b1b71f2` `one_conic_quartic129_20261206` and `one_conic_quartic_20261206` (130) |
| Status | **Z-C4′ as designed is refuted** (no zero over most integers; see "Anchor and scalar-prime check"). The repaired version is estimated at 137–140, so no gain. |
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

## Alignment lemma (obligation 1): proposed rows and proof, 2026-12-23

Version 23's contact conics (§`v23:tower`) are `λ_j·d_j² = G(t_j)` with weights
`λ = (w, w−1, W−1)` and `G(T) = ∏_{b∈𝓑}(32T − b)`, `𝓑 = (−77, 23, 21, −75, 51, 77)`. Its scalar
is `R = K·x86/(9C²) = x86` (since `K = 9C²`).

**Proposed rows (+2 variables, `μ₀` and `f`).**
- *Conic:* in list 0 (rows Q14–Q16) replace the weight `w` by the register `μ₀ = w·rinv`, where
  `rinv = K/x86` (row `Rinv`). The list-0 rows then give `w·d₀² = (x86/K)·G(t₀)`.
- *Guard:* `x86·(t₀ − κ) = K·f²` with `κ = −21/32`, where `G(κ) = 2¹¹·3⁶·7⁴·11`. (Corrected the
  same day: the first version used `κ = 0`, but `G(0)` is divisible by 23, and 23 can divide `M`.)

**Lemma.** Let `ℓ` be a prime outside `𝒮 ∪ D_*` (that is, any prime that can divide `M`, including
19 and 23) with `v_ℓ(x86)` odd. Then `v_ℓ(c)` is negative and odd.

*Proof.* The guard gives `v(t₀ − κ) = 2v(f) − v(x86)`, which is odd; in particular `t₀ ≠ κ`.
If `v(t₀ − κ) > 0`, then `G(t₀) ≡ G(κ) (mod ℓ)`, a unit since the primes of `G(κ)` are
2, 3, 7 and 11, all in `𝒮`. If `v(t₀ − κ) < 0`, then `v(t₀) < 0` and `v(G(t₀)) = 6v(t₀)`. Either way `G(t₀) ≠ 0` and `v(G(t₀))` is even, so the conic gives
`v(w) ≡ v(x86) ≡ 1 (mod 2)`, finite. The first-list case of Lemma `v23:weight` turns this into a
negative odd `v(c)`. ∎

*Check:* `scripts/z-in-q/check_alignment.py`, 4,000 random ℓ-adic trials over 20 primes
including 19 and 23: no failures. (193 is in `D_*`, so outside the lemma; but since
`v₁₉₃(x86) = 21` and `G(κ)` is a unit at 193, the rows still force odd `v₁₉₃(c)`.)

**Consequences and drawbacks found.**
1. **The anchor 193.** 193 is not in `Γ`, and `v₁₉₃(x86) = 21` for every input, so the lemma
   forces `v₁₉₃(c)` odd and negative. But Version 23's honest witnesses make `c` a small local
   square at 193 (§`v23:finish`, fixed places). So the anchor construction and its entry
   calculation (§`v23:anchor`, which feeds the 0.02-bit margin) must be redone with odd `c` at
   193, as the 129 family does ("this includes 193 even when an input has a 193-denominator").
   Alternative: use `x86/193` in the conic and guard, so that the lemma skips 193. But then the
   scalar test at 193 needs another source. Either way, this is now part of obligation 4.
2. **The product merge is now ruled out.** After alignment, `c` and `x86` are odd at the same
   primes, so `b_ord·b_sc` would have even valuation at every scalar prime (see
   `hybrid/README.md`). The merge must instead follow the 128 family: one pole with weight `c`,
   and the scalar data folded into `S` with terms in distinct valuation classes mod 4.
3. **Depth, not just parity** (resolved below: not needed off the anchor). The 128-style fold
   was thought to need `|v(c)|` at least as large as the scalar depth, as in the 128 family's `v_p(c_s) = −e` with `e ≥ δ`, obtained from `c_s = c·L_s²` with
   `v(L_s) ≤ 0`. The lemma gives only parity. This is **obligation 1b, the depth lemma**, and it
   is next.
4. **Completeness costs.** Honest witnesses must now satisfy the guard (`t₀` in the square class
   of `rinv`) and the modified conic, and must make the ordinary test pass at the scalar primes
   too. These are extra local conditions in §`v23:converse`, plausibly met by the prime selection
   and CRT, but not checked.

Updated ledger: alignment +2; dropping the scalar pole −9 (`scalarPole` 7, `ScNorm`, `ScS`);
128-style fold about +3 to +5. That gives roughly **134–136** if obligations 1b–4 hold.

## Depth lemma (obligation 1b), 2026-12-23: not needed off the anchor; constants at the anchor

**The fold.** Replace Version 23's scalar factor
`W_s = 1 + R⁻²(p⁻²f)² + R⁻¹(p⁻⁴⁰Z)² + R⁻³T²` (§`v23:scalar`) by one weighted by `c`, and run
one pole on the product:

```
W_s' = 1 + c²·α²(p⁻²f)² + c·α(p⁻⁴⁰Z)² + c³·α³T²,   α = 193^(−2m) (a constant),
Ψ = 𝒲·W_s',   s = 1 + c·Tr(1/Ψ),   pole weight c.
```

**At a scalar prime `ℓ | M`.** Here `v(c) = −δ` with `δ` odd, by alignment, and `α` is a unit.
1. The terms of `W_s'` lie in the classes `−2δ, −δ, −3δ (mod 4)`, which are distinct and nonzero
   for odd `δ`. So the minimum is unique and `v(W_s') ≤ 0` in each slot, reducing to 1 when it
   is a unit. The same holds for each factor `W_j` of `𝒲`, by Version 23's
   Proposition `v23:ordinary-div`.
2. The pole rule gives `2v(s) < −δ`, hence a slot with `v(Ψ) > −δ/2`. Since every factor has
   valuation at most 0, each factor exceeds `−δ/2` in that slot.
3. So `v(f) > 3δ/4`, `v(Z) > δ/4` and `v(T) > 5δ/4`. All are positive for every `δ ≥ 1`.

Version 23's argument at `ℓ | M` (§`v23:anchor`) uses only this positivity: `H, Q_z, Q_m` are
successively deeper formal points, which gives `ℓ | z` and `t/z ≡ 1 (mod ℓ)`. So **no lower
bound on `δ` is needed off the anchor.** This matches the 128 family, which notes that its
scalar inequalities "give all the original scalar inequalities".

**At a designated ordinary prime.** The same class argument gives `v(W_s') ≤ 0`, so `W_s'`
cannot hide the ordinary conclusion. This is why the fold must be weighted by `c`, not `R⁻¹`.

**At the anchor 193.** Version 23 needs exact depths: `v(f) > 23`, `v(Z) > 21/2 + 40` and
`v(p_z/p_m) > 27/2`. These feed `A₀ = 26·p³⁷` and the 0.02-bit inequality. With `α = 193^(−2m)` the
extraction gives `v(f) > 3δ/4 + 2m`, and similarly for the other terms. An even power of 193
leaves every valuation class unchanged. So the anchor depths can be reached with **constants
only, no new variables**, provided honest witnesses can have odd `v₁₉₃(c)`. That proviso is the
remaining anchor obligation.

**Cost of the fold.** Version 23 builds `W_s` from scaled registers (rows Q98–Q99 with
`Z' = p⁻²⁷Z` and `T' = T/R`). The `c`-weighted fold needs the analogous registers with `c`; the
count is to be fixed when the rows are written.

## Anchor and scalar-prime check, 2026-12-23: Z-C4′ as designed has no zero over most integers

**Soundness at 193 works.** With `α = 193^(−2m)` and `m = 11`, extraction from `v(Ψ) > −δ/2`
gives `v(f) > 3δ/4 + 2m + 2 ≥ 24.75 > 23`, `v(Z) > δ/4 + m + 40 ≥ 51.25 > 50.5` and
`v(T) > 5δ/4 + 3m ≥ 34.25 > 13.5`. These meet Version 23's anchor needs. With `m` odd the
classes become `{2, 1, 3}` or `{2, 3, 1}` mod 4, still distinct and nonzero.

**Completeness fails, at every scalar prime.** Version 23's ordinary factor for `j = 1` is
`W₁ = 1 + cU⁴ − c³V⁴ + c²F² + c⁴G⁴`, with `U = cH_*`, `V = cE_z`, `F = B_z` and
`G = B_H = conj(1/x(H − P))` (§`v23:product`).

*Claim.* Let `ℓ ∉` a finite set, and suppose `v_ℓ(c) = −δ` with `δ` odd, which alignment forces at
every scalar prime `ℓ | M` and at 193. Then the merged pole and the scalar fold have **no common
rational solution**.

*Proof.* The pole rule gives a slot with `v(Ψ) > −δ/2`. Every factor of `Ψ` has valuation at most
0 there (by the class arguments), so `v(W₁) > −δ/2` and `v(W_s') > −δ/2` in that slot.
- From `W_s'`: `v(f) > 0`, so `x(H)` has a pole and `H ≡ O (mod ℓ)`.
- From `W₁`: the term `c⁴B_H⁴` has class 0 mod 4 and the others odd classes, so the minimum is
  unique and `v(W₁) ≤ min(0, −4δ + 4v(B_H))`. Hence `v(B_H) > 3δ/8 > 0`, so `x(H − P)` has a
  pole and `H ≡ P (mod ℓ)`.

Together these give `P ≡ O (mod ℓ)`. That is false for `ℓ` outside the finitely many primes where
the fixed point `P` reduces to `O`. ∎

*Check:* `scripts/z-in-q/check_anchor_W1.py`, 5,000 random ℓ-adic trials: whenever `B_H` is a
unit and `v(c) = −δ` is odd, `v(W₁) ≤ −4δ`. No counterexamples.

So every integer input with a scalar prime `ℓ | M` outside a finite set has no zero, and most
integers have such a prime. **Z-C4′ with Version 23's ordinary factors does not define ℤ.**

**The known repair, and its cost.** The 128 family faces this exact problem. It uses an ordinary
weight `c_o = c·(1 − H_o)²·(…)` with `(1 − H_o)` made small at scalar places, so that "the
ordinary product reduces to one in both slots". Porting it needs separate registers for the pole
weight (`raw` and `rawinv` in the 128) and the ordinary weight (the `c, 1/c, 1/c²` trio), plus
the selector (`Hsel`): about +3 to +4 variables.

Revised ledger: alignment +2, weight split and selector +3 to +4, `c`-weighted fold +3 to +5,
scalar pole −9. That gives about **137–140, no gain** over 138.

## The 193 condition (D0), 2026-12-23: the merged pole cannot supply it

The negative-results paper (`negative/`) proves Proposition 4 under (D0): the design forces
`v(f) > 0` at a place above 193. Version 23 gets this from its separate scalar pole at 193.
Can the merged pole give it?

- At 193 the alignment rows force `v(c) = −δ` odd: `v₁₉₃(R) = 21` and `G(κ)` is a unit at 193.
  The pole rule then gives a slot `σ` with `v(σΨ) > −δ/2`.
- `W₀`, `W₂` and `W_s'` obey the class argument at 193 **without** (D0). Each entry they need is
  an abscissa or a reciprocal abscissa by rows that hold unconditionally: `fS² + Df² = 1`
  (Q6–Q11), the chart rows `Fs² + DF² = Gτ² + DG² = 1`, `Z = x(H)/p_z` and `T = k_*p_z/p_m`.
- `W₁ = 1 + cU⁴ − c³V⁴ + c²F² + c⁴G⁴` is the exception. Its entry `G = B_H` is known to equal
  `conj(1/x(H − P))`, and so to have even valuation, only **after** (D0) (Lemma `v23:shift`).
  Without (D0), `v(σG) = δ` is possible. Then the terms `1` and `c⁴G⁴` both have valuation 0 and
  can cancel, so `v(σW₁) > 0` is possible. `W₁` then absorbs the condition `v(σΨ) > −δ/2`, and
  nothing forces `W_s'`, hence `f`, at 193.
- Forcing (D0) some other way means certifying a positive valuation at 193. In this system that
  is exactly what a native pole does, at about 7–9 variables: the saving the merge was meant to
  make.

**Dichotomy.** A single aligned pole design either (a) adds a mechanism enforcing (D0), and then
the paper's Corollary 5 shows it has no zero over infinitely many integers; or (b) does not, and
then Version 23's soundness argument at 193 breaks, because it needs (D0) to identify `B_H`.
Case (b) is a failure of the argument, not a proof that the design fails. So the paper keeps
Proposition 4 conditional and records the dichotomy as a remark (to be added after the second
audit, which is reading the paper now).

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
