# N-Z6: Route Z-C7, Version 23 with two-square poles (132 variables)

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-Z6` |
| Route | `Z-C7` of `N-Z5` §7: replace both native poles of Version 23 by Brox's two-square test |
| Status | **construction and soundness done; completeness open**, with a specific gap that finite Sha alone does not close |
| Files | `route132/system132.json`, `scripts/z-in-q/r132_build.py`, `scripts/z-in-q/r132_check.py` |
| Last updated | 2026-12-26 |

## 1. Construction (checked by computer)

Version 23 runs two native poles (Lemma `v23:pole-rule`), each in 7 coordinates:

| Pole | `(R′, d′, s′)` | pole input `b = d′R′/s′²` |
| --- | --- | --- |
| ordinary | `(c = x155, 7/9, ordinaryS)` | `b_o = 7c/(9S_o²)` |
| scalar | `(R = x86, 7/(9C²), ScS)`, `C = 193¹⁰` | `b_s = 7R/(9C²·ScS²)` |

(`x86` is the stored *name* of coordinate 14, the scalar `R`.) Each pole is replaced by the
projective two-square block in 4 coordinates `s, w, Y, Z`:

```
w = R′·s,    Y² = s′² + d′·w·s − d′R′,    Z² = s′² + d′·w·s − 4d′R′    (denominators cleared)
```

The rows defining `ordinaryS` and `ScS` are kept.

- **Count:** 138 − 2·7 + 2·4 = **132 variables**, 116 − 2·5 + 2·3 = **112 rows**, all quadratic,
  every coordinate used (`r132_build.py`, which also asserts `K = 9·193²⁰`).
- **No free substitutions:** `linelim.py` finds no fully linear variable.
- **Exact match:** SymPy (`r132_check.py`, part 1) confirms each block equals `scale·s′²` times
  Brox's affine rows `Y² = 1 + b(s² − 1)`, `Z² = 1 + b(s² − 4)`, with `b` exactly Version 23's
  pole input.

## 2. Soundness (proved here)

**Lemma.** Let `p ≠ 3`, `N = d′R′`, and suppose `v_p(N)` is odd. If the block has a solution over
`ℚ_p`, then `2v_p(s′) < v_p(N)`. This includes `s′ = 0` and `s, Y, Z = 0`.

*Proof.* Suppose `2v(s′) > v(N)` (equality is impossible by parity).
- If `v(s) < 0`, then `N(s² − 1)` has odd valuation `v(N) + 2v(s) < 2v(s′)`, so `s′² + N(s² − 1)`
  has odd valuation, and `Y² = …` is impossible.
- If `s` is integral, then `(s² − 1) − (s² − 4) = 3` is a unit, so one of them is a unit (also at
  `p = 2`). The corresponding term `N(·)` has odd valuation `v(N) < 2v(s′)`, and the same
  contradiction follows. If that term is zero, the other bracket is `±3`, a unit, so the same
  argument applies to it. ∎

This is exactly the conclusion of Version 23's pole rule. Version 23 uses the rule, for soundness,
only at the scalar primes `ℓ | M` (outside `𝒮 ∋ 3`, line 776), at `p = 193` (line 787) and at
the contact primes `ℓ | M_j ≥ 29` (line 996). It never uses it at `p = 3`.
`r132_check.py` part 2 confirms the case split for `p ∈ {2, 5, 7, 11, 13}` (no failures). **So
soundness of the 132 system follows from Version 23's argument unchanged**, given Version 23's
retained inputs.

## 3. Completeness: the selection theorem needed

For an integer input, the honest witnesses (§`v23:converse`) fix `b_o` and `b_s`. The block is
then soluble iff (Brox, two-square note §3) **`E_b: y² = x³ + b(10b−4)x² + 9b⁴x` has a finite
point with `x ∈ b·ℚ^×2`**, for `b = b_o` and for `b = b_s`.

**Structural reason this is harder than the native pole.** The native pole's completeness
(Lemma `v22:native-pole`) uses points on congruent-number twists `E_n` and `E_{nk}` with a
**free auxiliary `n`**, chosen by a simultaneous descent. The 7 coordinates buy that freedom. The
two-square fiber is **pinned by `b`**: there is no free twist.

**What finite Sha would give (sketch; standard 2-isogeny bookkeeping, not checked in detail).**
Let `φ` be the 2-isogeny with kernel `(0,0)`. Then `2^r = |α(E_b)|·|α′(E′_b)|/4`, and
`α((0,0)) = 9b⁴` is a square. Suppose `Sel^φ = {1, b}` and `|Sel^φ̂| = 4`. Then `r ≤ 1`. If Sha is
finite (OpenAI's 19 December claim), the Selmer parity, which is unconditional by
Dokchitser–Dokchitser, equals the rank parity, so `r = 1`. Hence `α(E_b) = Sel^φ ∋ b`, and the
class is realized. So the selection theorem would be:

> **(Sel)** The honest witness construction can be refined so that, for `b ∈ {b_o, b_s}`, the
> 2-isogeny Selmer groups of `E_b` are minimal: `Sel^φ = {1, b}` and `|Sel^φ̂| = 4`.

**The gap.** The Selmer groups depend on local conditions at every bad prime of `E_b`, which are
the primes dividing `2·3·b·(b − 1)·(4b − 1)`. The construction controls the primes of `b`, since
`b_o = 7c/(9s_o²)` with `c` chosen by prime selection and CRT. It does **not** control the
numerators of `b − 1` and `4b − 1`. With `s_o = 1 + cθ` and `θ = Tr(1/𝒲)` fixed before `c`,
these are the quadratics `−9θ²c² + (7 − 18θ)c − 9` and `−9θ²c² + (28 − 18θ)c − 9` in the free
parameter `c`. Moreover `c` itself is a high-degree rational function of the free conic parameter
of the tower. Forcing minimal Selmer groups therefore needs control of prime factors of
polynomial values: a Schinzel/Bunyakovsky-type hypothesis. That is **not** among the released
claims; Green–Tao–Ziegler covers only linear forms.

**Fibration alternative (checked against the literature only by memory; to verify).**
Swinnerton-Dyer's method, in the form of Harpaz–Skorobogatov–Wittenberg (2014), proves Hasse
principles for pencils of genus-one curves assuming finite Sha. It replaces Schinzel by
Green–Tao–Ziegler only when all degenerate fibers lie over rational parameter values. Here the
degenerate fibers are at `b ∈ {0, ∞, 1, 1/4}`. Over the `c`-line, `b = 1` and `b = 1/4` are
rational iff `7(7 − 36θ)` and `7(7 − 9θ)` are both squares. That is a condition on earlier
witness data, and the conic parametrization of `c` adds further non-split fibers. So this route
does not apply without a redesign.

**The anchor 193.** The scalar pole has `v₁₉₃(b_s) = 1 − 2v(ScS)`. The same selection problem
applies, with the extra constraint that the anchor's local preparation must survive.

## 4. Verdict

- **Proved or checked:** the 132-variable candidate is a well-formed quadratic system. Its blocks
  test exactly Version 23's pole inputs, and soundness transfers.
- **Open:** completeness. It needs (Sel), which finite Sha reduces to minimal 2-isogeny Selmer
  groups for the specific `b_o` and `b_s`. Arranging that needs control of the factorization of
  `b − 1` and `4b − 1`, which is beyond the released claims and the published additive-combinatorics
  tools in this setting.
- **So the 132 route is not established.** The precise missing input is a Selmer-selection
  theorem for the pinned fibers `E_{b_o}` and `E_{b_s}`.

## 5. What could change this

1. **A redesign that frees the fiber.** For example, a two-square variant with one free twist
   parameter. That costs a variable and may reduce the saving from 6 to 4.
2. **A redesign with split degenerate fibers.** Make `b − 1` and `4b − 1` products of linear forms
   in a free parameter, so that Harpaz–Skorobogatov–Wittenberg plus finite Sha applies.
3. **Ask Brox's group** whether they have a selection theorem for pinned genus-one fibers; their
   notes (8–14 December) flag exactly this as open.
