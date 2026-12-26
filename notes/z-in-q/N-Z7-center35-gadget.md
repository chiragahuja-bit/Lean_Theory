# N-Z7: A cheaper pole for Center 35? (fork B, 2026-12-26)

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-Z7` |
| Goal | replace the 7-coordinate pole of Brox's Center 35 quartic by a gadget with fewer coordinates, completed only by **released** claimed proofs |
| Sources | Brox, `papers/conditional_few_variables/center35_20261212/{README,locks}.md` (commit `e222afa`); `norm37_20261212/README.md` §4 (commit `1fec6e8`); `computation/affine_contact_width_20261209/paired_squares/all_classes.md` (commit `ad70d90`); `docs/audits/reciprocal_rigidity34_20261213.md` (main `d3defb6`) |
| Status | **sound 5-coordinate gadget found (33 variables); its completeness is NOT supplied by the released claims.** Nothing below 35 established. |
| Check | `scripts/z-in-q/g35_soundness_check.py` |

## 1. What Center 35 needs from its pole

**Rows** (README §1): `(p′)² = BP′`, `(q′)² = BQ′`, `U′V′ = ℋ`, `(A+P′)U′ = (A+Q′)K′`,
`(A−P′)V′ = (A−Q′)K′`, with `ℋ = (A−S)² − 2R_gV_g + GY_g` quadratic in existing coordinates.
They imply `ℋ(A² − P′²) = K′²(A² − Q′²)`.

**Soundness use** (README §2, `locks.md` "Common criterion"): only that *at every prime where
`v(AB)` is odd, `ℋ` has even order or is zero*. `locks.md` turns this into
`v(R), v(V) > s − |e|/4`, which drives the comparison.

**Completeness use** (README §4, Norm 37 §4): `ζ = AB` has class `j₀ = 7∏p_j ≡ 7 (mod 8)`; `k₀`, the
squarefree part of `ℋ`, is `≡ 1 (mod 8)` and coprime to `j₀`, and each is a square modulo the
primes of the other. **Bhargava–Burungale v2 Thm 2.3** then supplies an *auxiliary* twist `n′`
and points on `E_{D′}: y² = x³ − D′²x` for **both** `D′ = n′` and `D′ = n′k₀`, with `x′ ∈ ζℚ^×2`.
From these, `s_{D′}⁴ − ζ² ∈ ζD′ℚ^×2`, and with `p′, q′` the two values, the ratio
`ℋ(A² − P′²)/(A² − Q′²)` is a square because `n′` cancels.

So the second pair `(q′, Q′)` buys **freedom**: the auxiliary twist `n′` dodges any Sha
obstruction on a single fixed curve.

## 2. Candidates

### G5: single twist (`q′ = Q′ = 0`), 5 new coordinates, 4 rows → **33 variables**

Rows: `(p′)² = BP′`, `U′V′ = ℋ`, `(A+P′)U′ = AK′`, `(A−P′)V′ = AK′`. Brox already uses
`p′ = q′ = 0` when `k₀ = 1`.

- **Soundness: proved.** The rows give `ℋ(A² − P′²) = (AK′)²` (SymPy-checked). If `v(AB)` is
  odd, `v(P′/A) = 2v(p′) − v(AB)` is odd or infinite. So `A² − P′²` is nonzero with even order
  `2·min(v(A), v(P′))`, and `ℋ` has even order or is zero. This is Brox's own argument with
  `Q′ = 0`, and it works at every prime, including 2. Also `A ± P′ ≠ 0`: equality would make
  `v(P′/A) = 0` at a prime of odd `v(AB)`, and such a prime exists because `AB` is nonsquare.
  **Computer check:** 14,018 random ℓ-adic trials with `v(AB)` odd (ℓ ∈ {2, …, 31, 193}) gave 0
  violations. Control: 133 violations among 5,982 trials with `v(AB)` even, so the test is
  not vacuous.
- **Count:** Center 35 minus 7 plus 5 = **33 variables**, 24 rows.
- **Completeness requirement (exact).** Write `P′ = p′²/B`. Then `A² − P′² = (ζ² − p′⁴)/B²`, so the
  requirement is `ζ² − p′⁴ ∈ k₀ℚ^×2`. Inverting Brox's formula, this is equivalent to:
  > **(KC)** the curve `E_N: y² = x³ − N²x`, `N = j₀k₀`, has a rational point with
  > `x ∈ j₀ℚ^×2` (nonzero `y`), i.e. the Kummer class `j₀` lies in the image of `E_N(ℚ)`.

  The class `j₀` is locally soluble everywhere: `k₀` is a square at the primes of `j₀` and
  vice versa, `k₀ ≡ 1 (mod 8)`, and positivity holds. So `j₀` is a 2-Selmer class.
- **What the released claims give.** `N ≡ 7 (mod 8)`, so `E_N` has root number −1. With
  **finiteness of Sha** (OpenAI, 19 Dec) and the Dokchitsers' 2-parity theorem (published), the
  rank is odd, hence ≥ 1. **That does not put the specific class `j₀` in the image.** It is in
  the image exactly when it does not map to a nonzero element of Sha[2]. That would follow if the
  2-Selmer group were minimal (dimension 1 modulo torsion), since finite Sha makes `dim Sha[2]`
  even. But `k₀` is the squarefree part of `ℋ`, which the witness construction does **not**
  control. Its primes enlarge the Selmer group without bound.
- **Known obstruction.** Brox's `all_classes.md` proves that in every class `d ≡ 7 (mod 8)`,
  infinitely many prepared scalars give everywhere-locally-soluble fibers with **no** rational
  point (for his two-square fibers). This is the same phenomenon: fixed-fiber Kummer classes can
  sit in Sha. His stated blocker, "a smaller pole needs a theorem selecting soluble fibers on
  the actual integer witnesses", is exactly (KC).
- **Verdict:** sound, but **not complete under released claims**. 33 is conditional on (KC), an
  unproved selection statement.

### G5′: reuse the existing `T` (`BT = S²`, so `T ∈ Bℚ^×2`) as `P′`, keep a free `q′` → 33

Coordinates `q′, Q′, K′, U′, V′`. Soundness as in G5, since `T/A` has odd valuation where `v(AB)`
is odd. But `T = γ²A²/B` is fixed by the construction, so the ratio has **one** free twist and
no cancellation. Completeness is again a fixed-fiber Kummer problem. **Same verdict as G5.**

### G6: keep both free twists, drop one register

The certified relation `ℋ(A²−P′²) = K′²(A²−Q′²)` needs `P′, Q′` as registers. Writing them via
`p′²/B` makes rows cubic. The two-row linkage needs `K′`: eliminating it gives the cubic
`(A+P′)(A−Q′)U′ = (A+Q′)(A−P′)V′`. Any quadratic encoding of "`ℋ` times a ratio of two values of
`ζ² − t⁴` is a square" that I tried needs at least 7 coordinates. **No 6-coordinate version found**
(not a proof of impossibility).

### G0: the existing norm identity alone

`(A−S)²ℋ = ((A−S)² − R_gV_g)² − AB(Y_g + SG/B)²` makes `ℋ` a norm from `ℚ(√AB)` up to squares,
with no new coordinate. **Refuted as a replacement:** at a prime where `v(AB)` is odd the
extension is ramified, and norms can have odd order (`N(√AB) = −AB`). So it does not certify the
parity property.

## 3. Check against Brox's known obstructions

- The *reciprocal rigidity* theorem (13 Dec) concerns deleting `T` by affine rechoices. It is
  not about the pole, and G5 keeps `T`. Not violated.
- The *all-classes Hasse failures* apply in spirit to G5 and G5′ (fixed-fiber completeness);
  they are why the verdict is negative.
- The *two-square criterion* certifies a different property ("no negative odd valuation of
  `b`"), so it does not apply to Center 35's pole (see `N-Z5` §7).

## 4. Result and remaining obligations

- **Best count:** 33 (G5), **conditional on (KC)**, which is not among the released claims.
  With released claims only, **nothing below 35** was obtained.
- **To make 33 unconditional modulo released claims**, one would need a *selection theorem*: for
  each integer input, among the witness choices Center 35's construction allows, some choice
  makes `j₀` lie in the image of `E_{j₀k₀}(ℚ)`. Possible routes, all open:
  1. control the primes of `k₀`, which requires influence over the squarefree part of `ℋ`;
  2. an equidistribution statement for 2-Selmer groups along the actual family `N = j₀k₀`, in the
     style of Heath-Brown, Kane or Smith, but for a thin, witness-dependent family;
  3. a new gadget with one cheap source of freedom (fewer than 2 coordinates). None found.
- Finite Sha plus parity give rank ≥ 1 for every `E_{j₀k₀}`, a genuine but insufficient gain.
