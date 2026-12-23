# Z-in-Q: ideas parked for later

## I-1: An AI-assisted Lean library for the number theory behind the quartics

*Recorded 2026-12-23 at the user's request. Parked: not being worked on.*

**Goal.** Formalize enough arithmetic of elliptic curves over ℚ that an *explicit* quartic
(such as the 138-variable one) can be proved in Lean to define ℤ in ℚ, not only relative to a
manuscript.

**What the quartic proofs use** (from the Version 23 dependency map; to be checked
item by item): rank-one elliptic curves and their rational points; canonical and naive heights
with explicit comparison bounds; 2-descent and Selmer groups; root numbers and L-function
vanishing; Châtelet surfaces (Colliot-Thélène–Sansuc–Swinnerton-Dyer); results of
Tian–Yuan–Zhang; the Rédei matrix formula (Stevenhagen); local–global facts for quadratic forms.

**What already exists, so the library would not start from zero:**
- Mathlib: Weierstrass curves and the group law of an elliptic curve.
- OpenAI's `openai/math` Lean library (revision `25d68c07…`, pinned by Glazer's repo): an
  effective abc theorem, modularity results and `BSD.RADCOM.independent`, which supplies a
  rational point of infinite order. Glazer's hypothesis-free Lean proof (about 2.9·10¹¹
  variables) is built on it.

**First step when this is picked up.** Compare `research/version23/DEPENDENCIES.md` with
`openai/math`, and list which inputs of the 138 proof are already formalized and which are missing.
