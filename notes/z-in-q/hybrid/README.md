# Hybrid candidate H133p (conjecture Z-C3)

**Status: NOT VIABLE by Version 23's argument (2026-12-23, see "Verdict").** Not proved to fail either. The rows are quadratic, the count is exact,
and the identities below are checked with SymPy. Protocol A: A2 done for the construction and
the reductions below; A1 (independent audit) and A3 (theorem inventory) not done.

- System: [`system133p.json`](system133p.json): 133 variables (input `x1` included), 113 rows.
- Builder: [`build_hybrid.py`](../../../scripts/z-in-q/build_hybrid.py), run on Version 23's
  `research/version23/construction/inputs/quadrics.json`. It asserts `K = 9C²` with `C = 193^10`.
- An earlier attempt (`system133.json`, merged argument `Ψ = W(1+ScW)`) was **withdrawn**. It
  normalized `S` the opposite way from the scalar pole, so it did not reproduce the scalar test.

## What one pole tests

Version 23, §`v23:projective` and Lemma `v23:pole-rule`: for a triple `(R', d', s')` the seven
pole coordinates satisfy rows that test the single number

```
b* = d'R' / s'²
```

- **Soundness:** if the rows hold, `b*` has no prime of negative odd valuation.
- **Completeness:** rational witnesses exist if (C1) `0 < b* < 1`, (C2) the reduced denominator
  of `b*` is a square, (C3) `b* ∈ 7·ℚ₂^{×2}`, and (C4) `v₂(b*) ≥ 4`. The proof uses Lemma
  `v22:native-pole` and Theorem `v23:two-points` (points on `y² = x³ − n²x`, after
  Bhargava–Burungale, Lemma 2.2).

Version 23 runs two poles:

| Pole | Triple | Tested number |
| --- | --- | --- |
| ordinary | `(c, 7/9, S_o)` | `b_ord = 7c / (9 S_o²)` |
| scalar | `(R, 7/(9C²), ScS)` with `R = K·x86/(9C²)` | `b_sc = 7 x86 / (9C² ScS²)` |

(Derivation of the gadget, checked in SymPy: `X = 1 − PZ` gives `X+Z−P = (1−P)(1+Z)` and
`P+X−Z = (1+P)(1−Z)`. The ratio and `UV` rows then say that `(1 − b*)(1 − P²)(1 − Z²)` is a
square, with `P, Z` in the class `7/(9w)·□`.)

## The change

H133p keeps `S_o` and `ScS` and runs **one** pole on

```
b_h = μ · b_ord · b_sc,   μ = 7/16,
w_h = 49·c·x86 / (16K),   S_h = S_o · ScS.
```

The new registers are `w_h` and `S_h`. The scalar pole's seven coordinates are removed:
`138 − 7 + 2 = 133`. The constant `μ` must lie in `7·□`: the product of two numbers in `7·□`
lies in `□`, which would break (C3). `7/16 = 7·(1/4)²` works.

## Item 4, completeness: reduced to one condition

Assume Version 23's witnesses make both `b_ord` and `b_sc` satisfy (C1)–(C4). Then:

- (C1) holds: Version 23 prepares each pole input in `(0, 7/9)`, so `0 < b_h < (7/16)(49/81) < 1`.
- (C3) holds: `b_h ∈ 7·□ · 7·□ · 7·□ = 7·□` in `ℚ₂`.
- (C4) holds: `v₂(b_h) ≥ −4 + 4 + 4 = 4`.
- **(C2) does not follow.** Each factor has a square denominator, but the product can still have
  a negative **odd** valuation at a prime `ℓ`. That happens when one factor has valuation `−2k`
  and the other an odd valuation `m` with `0 < m < 2k`.

**Open condition (C2′):** the witness construction can be arranged so that no prime has one
factor with negative even valuation and the other with a smaller positive odd valuation. The odd
valuations of `b_sc` come from the input's scalar `x86`, which is fixed once the input is given.
Those of `b_ord` come from the weight `c`, which is a witness. So (C2′) asks whether the
construction can keep the two prime supports apart. That looks plausible, since the CRT and
prime selection choose `c` after the input, but I have not checked it against the construction.

So the risk I first flagged under item 4 does not apply. Brox's *Combining pole certificates* (v16)
concerns two poles **sharing** a parameter `e`. H133p has one pole and shares nothing.

## Items 1–3, soundness: the masking problem

The merged rule gives only: `b_ord · b_sc` has no negative odd valuation. Version 23's argument
needs each factor separately. From the product one recovers the separate statements at a prime
`ℓ` only if, where one factor has negative odd valuation, the other has **even** valuation and
does not cancel it.

- **Parity.** Away from `2, 3, 7, 193`, `v(b_ord) ≡ v(c)` and `v(b_sc) ≡ v(x86)` (mod 2). Masking
  needs a prime where `v(c)` and `v(x86)` are both odd. An adversary picking witnesses for a
  non-integer input could try to choose `c` that way.
- **Needed lemma (S′):** the other rows of the system forbid, at every prime, `v(c)` and `v(x86)`
  being simultaneously odd, or at least in a way that cancels. The 128 family solves its
  analogue by forcing the parity of `v₁₉₃(F)` and by its valuation classes mod 4. Note that
  `tower.common_weight` ties the square class of `c` to `outer_linear_inv`.
- Brox v16, §2, shows that products of scaled contact functions can be squares on an unbounded
  family. That is the same masking phenomenon, a warning that (S′) may need real work.
- **Degenerate case (item 3)** is now moot: `S_h = S_o·ScS`, and both factors are already
  constrained by Version 23's rows.

### Pre-check of (S′), 2026-12-23: a real risk, not yet a refutation

- **Where the scalar pole does its work** (Version 23, §`v23:scalar`): at primes `ℓ | M`, the
  primes outside a fixed set dividing the input's numerator, denominator and a few shifts to odd
  order, where `μ = v_ℓ(R)` is odd. It also works at the anchor `193`, where `v₁₉₃(R) = 21`.
  There the pole rule gives `2v_ℓ(s_s) < μ`, which leads to `ℓ | z` and `t/z ≡ 1 mod ℓ`.
- **The tower rows alone let a witness give `c` odd valuation at any prime.** Take `v_ℓ(cover) = 1`
  and `v_ℓ(outer_cover) = 1`, with suitable unit residues. Then `inner_inv_weight` and
  `outer_linear_inv` have valuation 1, the square row `inner_root` has even valuation, and
  `c = linear_correction² / outer_linear_inv` has `v_ℓ(c) = −1`. (Checked by hand on the five
  tower rows only.)
- **Consequence.** If the remaining rows (contact lists, ordinary chain) also allow this at some
  `ℓ | M`, then at that prime `v(b_ord) + v(b_sc)` is even and the merged pole says nothing. The
  scalar conclusion at `ℓ` is then lost. At the anchor `193` this would be fatal.
- **Still to check:** whether the contact and ordinary rows confine the odd primes of `c` to the
  "consumed" primes (as the 128 family's conic squareclasses do), and whether those can meet `M`
  or `193`.

## Verdict (2026-12-23): Version 23's soundness proof does not carry over

- Version 23's completeness construction (§`v23:finish`, "exterior" bullet) itself produces
  witnesses where `c` has **positive odd valuation** at primes outside the designated set: where
  `q = w(w−1)/(w−a)` has odd valuation, subject only to a local splitting condition. Lemma
  `v23:weight` forces odd `v(c)` at the contact primes `M_j`, but no row keeps odd `v(c)` away
  from the scalar primes `ℓ | M`.
- At a prime where `v(c)` and `v(R)` are both odd, the merged pole's premise ("`v(d'R')` odd")
  fails, so it gives nothing. The scalar conclusion at `ℓ` (`ℓ | z`, `t/z ≡ 1 mod ℓ`) is what
  rules out a denominator `ℓ` in the input, so the proof breaks.
- **Reason (parity count):** one pole tests one parity bit per prime, the parity of `v(b*)`.
  Version 23 needs two independent bits at the scalar primes (for `c` and for `R`), and its rows
  do not force them apart.
- This is a failure of the **argument**, not a proof that H133p admits a non-integer. A real
  counterexample would need a global rational solution for a non-integer input.

**How the 128 family avoids this** (parent `one_conic_quartic129_20261206/README.md`, lines
17–19 at Brox commit `b1b71f2`): its scalar weight is `c_s = c·L_s²`, a square multiple of `c`,
and its conic rows force `v_p(c) = −δ` odd at every prime of odd `v_p(F)`. The two tests fire at
the same primes with the same parity, and the terms of `S` occupy distinct valuation classes
mod 4. **Its ineffectiveness comes from elsewhere**: the height step `B² ≪ 1 + h(t₀) + h(t₁) + h(F)`
uses a "positive trace theorem" with an inexplicit constant, absorbed by taking `N` large.

## Next

Drop the product merge. The better route is the reverse direction (**Z-C4** in `N-Z1`): keep
the 128 family's aligned single-pole design, and replace its ineffective height step with Version
23's effective split-contact estimate (§V23.6). Not yet checked: whether that estimate applies to
the 128's aggregate `A = ¼ Tr Σ x(Q_i)`, since the two systems' aggregate rows differ.
