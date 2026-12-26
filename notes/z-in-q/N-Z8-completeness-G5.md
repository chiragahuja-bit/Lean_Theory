# N-Z8: Attempt at completeness for the 33-variable gadget G5

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-Z8` |
| Addresses | completeness of G5 (`N-Z7`): Center 35 with the single-twist pole, 33 variables |
| Status | **completeness not achieved**; reduced to one precise statement (SEL) |
| Last updated | 2026-12-26 |

## 1. What completeness requires

G5 keeps `(p′)² = BP′`, `U′V′ = ℋ`, `(A+P′)U′ = AK′`, `(A−P′)V′ = AK′`. These give
`ℋ(A² − P′²) = (AK′)²`. Put `ζ = AB` and `p = p′`, so `P′ = p²/B`. A solution exists if and only if
there is a rational `p` with

    ℋ · (ζ² − p⁴) ∈ ℚ^×2,

or `ℋ` is itself a square (take `p = 0`). Write `ℋ = k₀·□` with `k₀` squarefree, and `ζ = j₀·□` with
`j₀ = 7∏pⱼ`. The curve `k₀w² = ζ² − p⁴` is a twist related to `E_N: y² = x³ − N²x` with
`N = j₀k₀`. A rational point is equivalent (fork B, `N-Z7`) to **(KC): a point of `E_N(ℚ)` whose
abscissa lies in the class `j₀·ℚ^×2`.**

## 2. The order of choices in Center 35 (`selected.md`, Brox commit `e222afa`)

1. The input `X` fixes the center `C = [W]R` (`W = 2X+1`) and the six shifts.
2. The packet gives five primes `pⱼ` (≡ 1 mod 8, ≡ 3 mod 7, as large as needed). This fixes
   `j₀ = 7∏pⱼ`, so the class of `AB` (≡ 7 mod 8).
3. Then the point indices `h, i` are chosen by congruences modulo `c_o c_r p^k`, with infinitely
   many solutions. `H = [h]R₁`, `U = [i]R₁`, `V_mov = [i−W]R₁`.
4. `ℋ` is computed from the matrix, so `k₀ = k₀(h, i)`. The construction makes `ℋ` a local square
   unit at each selected prime and at 2, 7, ∞, so `k₀ ≡ 1 (mod 8)` and the local conditions put
   `j₀` in the 2-Selmer group of `E_N`.

## 3. Strategies tried

| Strategy | Idea | Verdict |
| --- | --- | --- |
| Force `k₀ = 1` | choose `h, i` with `ℋ` a global square | **Hopeless as stated.** It needs a rational point on a double cover of `E×E` branched along `ℋ = 0`, very likely of general type. Vojta-type results (including OpenAI's claim) predict such points are rare. |
| Primes to suit `k₀` | fix `k₀`, then choose `pⱼ` to satisfy Rédei/Monsky conditions making `Sel₂(E_N)` minimal | **Blocked by the order.** `k₀` depends on `h, i`, chosen after the `pⱼ`. Choosing the `pⱼ` last would break the packet's role in the point lifts (step 3 uses the `pⱼ`). |
| Selmer selection in `(h, i)` | among the infinitely many admissible `(h, i)`, find one with `Sel₂(E_{j₀k₀})` minimal | **The only route.** Needs (SEL) below. |
| Finite Sha alone | parity gives rank ≥ 1 for `N ≡ 7 mod 8` | Not enough: rank ≥ 1 does not put the specific class `j₀` in the image. |

## 4. The remaining statement

**(SEL).** For every integer input and every admissible packet, there are admissible indices
`(h, i)` such that the 2-Selmer group of `E_{j₀k₀(h,i)}` is minimal: rank one modulo the torsion
contribution.

**Why (SEL) would suffice.** `j₀` is in the Selmer group by the local conditions of step 4. If
the Selmer group is minimal, then either finite Sha (OpenAI's claim, via parity) or, for curves
meeting their prime conditions, the published results of Tian–Yuan–Zhang (already cited by
Version 23) give rank one with trivial `Sha[2]`. Then every Selmer class, `j₀` included, comes
from `E_N(ℚ)`, which gives (KC).

**Evidence (heuristic only).** For squarefree `N ≡ 7 (mod 8)` in natural density, minimal 2-Selmer
occurs with positive probability (Heath-Brown; Swinnerton-Dyer; Kane; Smith's work on congruent
numbers). Infinitely many admissible `(h, i)` exist, so a random-model heuristic predicts (SEL).

**Why it is not proved.** The family `k₀(h, i)` is **thin**: squarefree kernels of `ℋ` along
multiples of a fixed point, in congruence classes. Known Selmer-distribution theorems need
natural-density families with controllable prime factors. Controlling the primes of `ℋ([h]R,[i]R)`
is a Schinzel-type problem, the same obstacle fork A met in `N-Z6`. None of the released claims
(abc, truncated Vojta, extended RH, Schanuel, BSD rank, finite Sha) gives equidistribution
along such a family.

## 5. Verdict

G5 gives **33 variables, conditional on (SEL)** together with Center 35's hypotheses and the
released claims. (SEL) is a new selection hypothesis, not a released proof, so by the project's
criterion the result is **not below 35 yet**. This also explains Brox's two-twist design: the
auxiliary twist `n′` in Bhargava–Burungale Thm 2.3 replaces (SEL) by a theorem, and costs exactly the
two extra coordinates.

**What could close it:**
1. Prove (SEL), or a weaker selection that suffices, for this specific family. This is research in
   arithmetic statistics.
2. A gadget that obtains a free twist for one coordinate (giving 34). Fork B found none, because
   the obvious eliminations make rows cubic.
3. Ask Brox's group whether a single-twist pole has been considered, and how they view (SEL).
