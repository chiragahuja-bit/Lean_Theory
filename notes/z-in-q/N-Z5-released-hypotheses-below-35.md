# N-Z5: Released claimed proofs, and a route below 35 (conjecture Z-C5)

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-Z5` |
| Goal | a quartic defining ℤ in ℚ with fewer than 35 variables, assuming only hypotheses whose claimed proofs have been **released** (and need audit) |
| Status | survey; **Z-C5 (32) fails the compatibility check**; follow-ups Z-C6 (45) and Z-C7 (132) open |
| Last updated | 2026-12-23 |

## 1. Claimed proofs released in 2026 (survey, 23 December)

| Claim | By, date | Released form | Check status (as reported) |
| --- | --- | --- | --- |
| abc (effective), truncated Vojta, effective Zilber–Pink (mixed Shimura), Schanuel, extended RH for Dedekind zeta | OpenAI, 12 Dec (12 manuscripts) | papers + Lean in `openai/math` | Lean replay reported passing (A. Sutherland); no mathematical review |
| BSD rank part over ℚ; **finiteness of Sha** for abelian varieties over number fields | OpenAI, 19 Dec (4 manuscripts, ~23,600 Lean files) | papers + Lean | one outside build succeeded; comparator not run; no review |
| No Landau–Siegel zeros | OpenAI, Oct | paper (+ Lean?) | not checked here |
| abc over number fields, effective Roth, effective Mordell, Vojta, effective Zilber–Pink ("Alpöge package", 41 statements) | L. Alpöge with Claude, 7 Dec | **statements; several reports say all proofs are `sorry`**. One later report claims proofs accepted; unconfirmed. | under your criterion, may **not** count as a released proof |
| Riemann hypothesis | Alpöge with Claude, 20 Nov | full Lean proof | reportedly certified by the Lean community |

Sources: [implicator](https://www.implicator.ai/openai-releases-twelve-manuscripts-claiming-solutions-long/),
[Notebookcheck](https://www.notebookcheck.net/OpenAI-claims-an-AI-proof-of-the-abc-conjecture-What-is-verified.1476883.0.html),
[madrobot](https://madrobot.blog/2026/12/13/openai-abc-schanuel-riemann-proofs-lean/),
[math.observer on BSD](https://math.observer/breakthroughs/openai-bsd-rank-conjecture-claim-2026/),
[polbyte on BSD](https://polbyte.com/en/news/birch-swinnerton-dyer-rank-conjecture-proof-openai-lean/),
[technology.org on Alpöge](https://www.technology.org/2026/12/09/alpoge-abc-conjecture-claude-proof-claim-lean-statements/),
[ai-tldr on Alpöge proofs](https://ai-tldr.dev/releases/alpoge-anon-claude-lean-proofs-verified/),
[Alpöge–Claude RH](https://arxiv.org/pdf/2612.09198).
All secondary and partly inconsistent; the primary sources are the `openai/math` files.

## 2. What already exists below 138 under hypotheses (Brox)

- Quartic, ordinary abc: **48** (family).
- Quartic, Alpöge package: **35** ("Center 35", specified recipe), 37, 41, 43.
  Brox (14 Dec) says OpenAI's truncated Vojta supplies its missing height input "at the level of
  intended statements"; audits are pending.
- Nothing below 35 at degree 4. Brox's targets are ≤ 19 (quartic) and ≤ 9 (unrestricted).
- Brox's stated blocker: **"A smaller pole needs a theorem selecting soluble fibers on the actual
  integer witnesses."** In every class `d ≡ 7 (mod 8)` some two-square fibers are everywhere
  locally soluble with no rational point (`computation/affine_contact_width_20261209/paired_squares/all_classes.md`).

## 3. Candidate route Z-C5: a two-square pole in Center 35, giving 32

**Center 35's census** (`papers/conditional_few_variables/center35_20261212`, commit `e222afa`):
`X, a` (2); nine field variables over `K` (18); `A, P, B` (3); `T, R_g, V_g, G, Y_g` (5);
**native pole `P′, Q′, p′, q′, K′, U′, V′` (7 coordinates, 5 rows)**. Total 35 variables, 25 rows.

**Brox's two-square test** (`papers/pole_parameters/two_square_one_parameter_20261208.md`,
commit `2b6030a`): `Y² = 1 + b(s² − 1)`, `Z² = 1 + b(s² − 4)`.
- *Soundness* is local: if `v_p(b) < 0` is odd (`p ≠ 3`) there is no solution, which is the same
  implication as the native pole.
- *Local solubility* holds on the actual prepared inputs.
- *Global solubility* is equivalent to: `E_b: y² = x³ + b(10b−4)x² + 9b⁴x` has a rational point
  with abscissa in the class `b·ℚ^×2`. Brox: "Positive rank without this particular Kummer
  class does not suffice." This is **open** in his notes (8–14 December).

**Projective quartic form** for `b = N/σ²`, `N = d′R′`:

```
u = R′·s,   Y′² = σ² + d′·u·s − d′R′,   Z′² = σ² + d′·u·s − 4d′R′
```

That is 4 coordinates (`s, u, Y′, Z′`) and 3 quadratic rows. Replacing the 7-coordinate pole gives
**35 − 7 + 4 = 32**. The same swap in the 48-variable abc quartic would give about **45**, if it has
the same 7-coordinate pole (not checked).

**How the released claims would close the gap (sketch, unproved).** Suppose Sha is finite (OpenAI,
19 Dec). Then the Cassels–Tate pairing gives `rank E_b ≡ dim Sel₂(E_b) − dim E_b[2]` (mod 2)
(parity). If the witnesses can be chosen so that the relevant 2-Selmer group is as small as
possible while containing `b·ℚ^×2`, then rank is forced up to fill it, Sha[2] = 0, and the class
has a rational point. Version 23 does this kind of selection for its own family
("simultaneous-descent lemma … full 2-Selmer corank 1", then a restricted converse theorem).
Finite Sha would replace the restricted converse theorems, which do not cover the non-CM
family `E_b`.

## 4. Obligations (what must be proved or audited)

1. **Selection theorem.** Within Center 35's ordered witness construction, choose `b` (through
   `c` and `t₀`) so that the 2-isogeny Selmer data of `E_b` are minimal while all other local
   preparations hold. This is the new mathematics, of the same type as Bhargava–Burungale's
   simultaneous descent.
2. **Projective soundness.** Adapt Brox's local parity proof to the projective rows, including
   `σ = 0` and the zero strata, as Brox does for `t₀ = 0` in the ten-coordinate census.
3. **Compatibility.** The two-square test must fit Center 35's other rows (which coordinate plays
   `R′`, which plays `σ`), and the count must be redone exactly.
4. **Audits.** Check that OpenAI's Sha-finiteness and BSD-rank Lean statements say what step 1
   uses. Check Center 35's own hypotheses, which come from Alpöge's package (possibly
   statements only) or from OpenAI's truncated Vojta (Brox: pending audit).

## 5. Other released claims and what they could do

- **Extended RH and no Landau–Siegel zeros (OpenAI).** These give effective prime-distribution
  and class-number bounds. They do not reduce variables, but they could make the abc-48 and other
  families **effective** (the Sun-estimate question in `N-Z4`).
- **Effective Zilber–Pink, Schanuel.** No use in these constructions identified.
- **BSD rank.** Gives rank ≥ 1 when the analytic rank is odd. It helps step 1, but alone it does
  not give a point in a prescribed Kummer class.

## 7. Compatibility check (2026-12-26): Z-C5 fails; two weaker routes remain

**Center 35's pole tests a different property.** From its rows
`(p′)² = BP′`, `(q′)² = BQ′`, `U′V′ = ℋ`, `(A+P′)U′ = (A+Q′)K′`, `(A−P′)V′ = (A−Q′)K′`
(README §1), one gets `ℋ(A² − P′²) = K′²(A² − Q′²)`. At a prime where `v(AB)` is odd, `P′/A` and
`Q′/A` have odd valuation, so both brackets have even valuation and **`v(ℋ)` is even** (§2). So
Center 35's pole certifies the *parity of `ℋ` at the odd primes of `AB`*. Its completeness uses
Bhargava–Burungale v2 Thm. 2.3, with points on the twists `n′` and `n′k₀`, `k₀` the squarefree
part of `ℋ` (§4).

Brox's two-square test certifies a different property: *`b` has no prime of negative odd
valuation*. That is the native-pole property. So the swap is **not a drop-in** for Center 35, and
**Z-C5 (32 variables) fails as stated**. A route below 35 by this idea would need a new small
gadget for Center 35's parity property, whose completeness would again be a rational-point problem.
Not attempted.

**Where the swap does apply.**

| Quartic | Native pole (7 coordinates) | Swap gives | Hypotheses then |
| --- | --- | --- | --- |
| abc-48 (Brox `abc48_20261212`, rows (3)) | `p₀² = 7uP₀`, `q₀² = 7uQ₀`, `L₀ = 1 − P₀Q₀`, `U₀V₀ = T_p² − 7u`, ratio row; `b = 7u/T_p²` | **45** (**Z-C6**) | OpenAI abc + finite Sha + selection theorem + retained inputs |
| Version 23 (138) | two native poles (ordinary, scalar) | **132** (**Z-C7**) | finite Sha + selection theorem + retained inputs; **no abc** |

Quartic rows for the swap with `b = N/σ²`: `w = R′s`, `Y′² = σ² + d′ws − d′R′`,
`Z′² = σ² + d′ws − 4d′R′`, checked in SymPy to equal `σ²` times Brox's affine rows. For abc-48:
`N = 7u`, `σ = T_p`.

**Soundness matches.** If `v(d′R′)` is odd, "`b` has no negative odd valuation" is equivalent to
Version 23's pole rule `2v(s′) < v(d′R′)`, because `v(b) = v(d′R′) − 2v(s′)`. Caveat: Brox's
two-square proof excludes `p = 3`, and the degenerate cases `σ = 0` and `b ∈ {1, 1/4}` need
handling.

**Completeness is the open part, as before.** Every pole input `b` arising from the honest
witnesses needs a rational point on `E_b` in the class `b·ℚ^×2`. That is the selection theorem of
§4, obligation 1. For Z-C7 it must work with Version 23's anchor and witness order, including the
scalar pole at 193.

**Next:** Z-C7 is the most interesting. It would improve the explicit record using a released
claim, without abc. Its first check is whether Version 23's pole inputs (`b_o = 7c/(9s_o²)` and
the scalar `b_s`) can be steered into Selmer-minimal classes while keeping every other
preparation, the same selection question as before.

## 6. Recommended next step (superseded by §7)

Start obligation 3, an exact compatibility check of the two-square swap inside Center 35's rows,
because it is concrete and cheap. If the count really is 32, take up obligation 1 (the selection
theorem), which is the real mathematics. Coordinate with Brox: his group owns Center 35 and may
already be pursuing this.

## 8. Results of the two parallel attempts (2026-12-26)

- **Route 132 (`N-Z6-route132.md`, fork A).** The construction (132 variables, 112 quadratic rows,
  `route132/system132.json`) and soundness are verified: Version 23 uses the pole rule only at
  primes where the two-square obstruction holds, never at 3. Completeness is **not established**.
  For the honest pole inputs the two-square fiber is fixed by `b`, and making its 2-isogeny
  Selmer group minimal requires controlling the primes of `b − 1` and `4b − 1`, quadratics in a
  free witness. That is a Schinzel-type hypothesis, not among the released claims.
- **Below 35 (`N-Z7-center35-gadget.md`, fork B).** Best candidate G5 (single-twist pole,
  `q′ = Q′ = 0`): **33 variables**. Its soundness is proved, and random checks agree (14,018
  trials, 0 violations, with a non-vacuous control). Completeness is **open**: it needs a point
  in a prescribed Kummer class on `y² = x³ − N²x`. Finite Sha with parity gives rank ≥ 1 but not
  that class.
- **Common lesson.** In both cases the saved coordinates are exactly what gave the witnesses a
  **free twist parameter** (Bhargava–Burungale's auxiliary twist `n′`, or the native pole's `n`).
  Completeness relies on that freedom, and finite Sha does not replace it. So a cheaper pole
  needs either a new source of freedom costing fewer coordinates, or a selection or
  equidistribution theorem for Selmer groups in thin families. Neither is among the released
  claims.
