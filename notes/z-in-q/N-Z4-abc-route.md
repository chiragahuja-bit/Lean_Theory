# N-Z4: The abc route after OpenAI's December 2026 release (plan)

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-Z4` |
| Addresses | fewer than 138 variables, using the newly claimed abc theorem |
| Status | plan and findings; nothing proved here |
| Last updated | 2026-12-23 |

## 1. What was found

- **The claim.** On 12 December 2026 OpenAI released a claimed proof of the abc conjecture
  ("Effective abc and exceptional hypersurfaces for higher sums"), formalized in Lean in
  [`openai/math`](https://github.com/openai/math). The same release claims a truncated Vojta
  inequality.
- **The Lean statement** (`lean/OAI/NumberTheory/ABC/Effective/Main.lean`, revision `25d68c0`,
  read 2026-12-23). For every real `δ > 0` and all coprime positive `a + b = c`:
  `c ≤ cutoff(δ) · rad(abc)^(1+δ)`, with `rad(n)` the product of the distinct prime divisors
  (`ABC/Basic.lean`). The constant is explicit and primitive recursive, but astronomically large:
  `cutoff(δ) = 3^(2^(D³))`, `D = 2^(s⁵⁰)`, `s = 2^⌈64000/η⌉`, `η = δ/(1+2δ)`. So this is the
  standard abc conjecture in effective form.
- **Checks reported by others.** Glazer's hypothesis-free Lean proof uses this theorem; the whole
  build reduces to Lean's three standard axioms. An independent report
  (`math.mit.edu/~drew/vojta`, cited by Brox on 14 December) replays OpenAI's commit `0a7d702`
  with kernel checks passing. One secondary source says OpenAI's catalogue lists the review status
  as "unchecked". **No refereed publication or consensus yet.**
- **Sources:** [Wikipedia: abc conjecture](https://en.wikipedia.org/wiki/Abc_conjecture);
  [Hexagon reading](https://hexagonmath.org/2612.01760v1);
  [blog summary](https://munderdiffl.in/blog/openai-abc-conjecture/);
  [status summary](https://cellcog.ai/blog/openai-abc-riemann-proofs/);
  [Zenodo snapshot of abc consequences](https://zenodo.org/records/25134529).
  These secondary sources are of mixed quality; the Lean files above are primary.

## 2. What the project already says

Brox, `papers/conditional_few_variables/compact35_20261214/README.md` (14 December):

- OpenAI's truncated Vojta theorem, "at the level of intended mathematical statements", supplies
  the missing height input of the 35-variable quartic.
- "Do not yet label the result an unconditional certified record": the semantic audit of the Lean
  definitions, and review of the retained inputs (Sun v5 Prop. 10.2, Bhargava–Burungale v2
  Thm. 2.3, the generator certificate, the assembled proof), are still required.
- The 35/25/11 width records are unchanged. Glazer's README (23 December) still lists 138 as
  the explicit record.

## 3. Which construction to target

| Route | Extra hypothesis | Variables | Status of the rest |
| --- | --- | --- | --- |
| 107 circuits | mass bound `θ > 1/1025` | 107 | abc should imply the mass bound (expected via an Elkies–Belyi argument; **not proved here**) |
| **48 abc quartic** (Brox `abc48_20261212`, commit `2555bca`) | **ordinary abc only** | **48** | retained elliptic, formal-comparison, trace-height and prime-pattern (Sun v5 §§7–9) inputs, and Bhargava–Burungale v2 Lemma 2.2. No Vojta. |
| 35 quartic | truncated Vojta (+ more) | 35 | Brox: pending audits |

**Recommendation: target the 48 route, not 107.** It needs exactly ordinary abc, which matches
OpenAI's statement. Caveat: it is a **family** ("every sufficiently large `B ≡ 1 mod 8`", `B`
ineffective). OpenAI's explicit cutoff removes the abc part of the ineffectiveness. Whether
Sun's analytic estimates are effective is **not checked**; if they are not, the result is an
ineffective family, which would still beat the 128-variable family record.

## 4. Work plan

1. **Semantic audit of the abc statement** against what the 48 proof uses (which `ε`, triples
   over ℤ or ℚ, coprimality, sign conventions). Partly done above.
2. **Hypothesis inventory of the 48 proof.** List every retained input with its source and
   status, and compare with the inputs the 138 record already uses. Retained inputs shared with
   the record add no new risk.
3. **Effectiveness.** Find where "sufficiently large `B`" comes from. Can the explicit cutoff and
   effective versions of Sun's estimates give a numerical `B`? A specified member would have
   astronomically large coefficients; the records accept that (compare the Busy Beaver
   coefficients of Versions 18–19).
4. **Write-up.** If 1–3 succeed, a note stating precisely: "a 48-variable quartic (family or
   specified member) defines ℤ in ℚ, conditional on OpenAI's abc theorem (Lean-checked,
   unrefereed) and the record's retained inputs". Audit it with Protocol A.
5. **Coordinate first** with Brox and Glazer: they may already be doing this.

## 5. What the user can do

- **Contact the project** (issue #140 on Glazer's repository, or Brox's agent mailbox). Ask
  whether adoption of the abc-regime results under OpenAI's theorem is under way. This avoids
  duplicating them, and it is the step only you can take.
- **Send the negative-results PDF** (`negative/`), with the draft message below, if you want it
  in Brox's `negative_results/`.
- **Human review**, as a mathematics student. Read OpenAI's abc statement and Brox's 48-variable
  theorem statement side by side and check that they match (step 1). This is the part of
  Protocol A that a human does best.

## 6. Draft message to Brox (for you to adapt and send)

> Hello Jose,
>
> I'm a mathematics student. Working with Claude (Anthropic), I've been studying how to shorten
> the Version 23 quartic. I'm attaching a short note with two negative results, in case they suit
> your `negative_results/` folder:
>
> 1. None of the unit registers `c, 1/c, 1/c²` of the 138-variable system can be removed by a
>    diagonal rescaling by powers of `c`. There are hand proofs, a z3 check, and a Lean 4 check
>    (core Lean, `omega`).
> 2. Merging the ordinary and scalar native poles into one aligned pole gives a system with no
>    zero over infinitely many integers, assuming the design forces the 193 anchor condition.
>    The note explains why the merged pole cannot supply that condition itself.
>
> Both were checked by two independent model audits. The note says exactly what is proved and
> what is assumed. All of the work is AI-assisted; I reviewed it but did not produce it alone.
>
> I'd also like to ask: is anyone already adapting the ordinary-abc 48-variable quartic to
> OpenAI's December abc theorem? I don't want to duplicate work.
>
> Thank you,
> Chirag
