"""Break tests: change one expected value in a copy of a source file and check Lean rejects it.

Each mutant must fail to compile, with its first error inside the mutated theorem. A control
(the unchanged file, copied the same way) must compile, so that a failure is due to the change.
Run from the repository root:  python3 -I review/break_tests.py <outdir>
"""
import json
import pathlib
import re
import subprocess
import sys

OUT = pathlib.Path(sys.argv[1])
OUT.mkdir(parents=True, exist_ok=True)

# (id, file, theorem, old text, new text, what the change claims)
MUTANTS = [
    ("M1", "LeanTheory/Sanity/Curves.lean", "curvature_circle",
     "curvature (circle r) s = 1 / r", "curvature (circle r) s = 2 / r",
     "circle of radius r has curvature 2/r"),
    ("M2", "LeanTheory/Sanity/Curves.lean", "arcLength_circle",
     "arcLength (circle r) 0 (2 * Real.pi * r) = 2 * Real.pi * r",
     "arcLength (circle r) 0 (2 * Real.pi * r) = Real.pi * r",
     "circle has length πr"),
    ("M3", "LeanTheory/Sanity/SpaceCurves.lean", "curvature_helix",
     "curvature (helix a b) t = a / (a ^ 2 + b ^ 2)",
     "curvature (helix a b) t = b / (a ^ 2 + b ^ 2)",
     "helix curvature b/(a²+b²) (κ and τ swapped)"),
    ("M4", "LeanTheory/Sanity/SpaceCurves.lean", "torsion_helix",
     "torsion (helix a b) t = b / (a ^ 2 + b ^ 2)",
     "torsion (helix a b) t = -b / (a ^ 2 + b ^ 2)",
     "helix torsion with the opposite sign"),
    ("M5", "LeanTheory/Sanity/Fenchel.lean", "totalCurvature_circle",
     "totalCurvature (circle r) 0 (2 * Real.pi * r) = 2 * Real.pi",
     "totalCurvature (circle r) 0 (2 * Real.pi * r) = 4 * Real.pi",
     "circle has total curvature 4π"),
    ("M6", "LeanTheory/Theory/Curves/FenchelTheorem.lean", "fenchel",
     "(hcl : IsClosedCurve γ L) : 2 * π ≤ totalCurvature γ 0 L",
     "(hcl : IsClosedCurve γ L) : 3 * π ≤ totalCurvature γ 0 L",
     "Fenchel with 3π instead of 2π"),
    ("M7", "LeanTheory/Theory/Curves/Frenet.lean", "frenet_serret",
     "HasDerivAt (binormal γ) (-torsion γ t • normal γ t) t :=",
     "HasDerivAt (binormal γ) (torsion γ t • normal γ t) t :=",
     "Frenet–Serret with B′ = +τN"),
    ("M8", "LeanTheory/Theory/Curves/Frenet.lean", "frenet_serret",
     "HasDerivAt (tangent γ) (curvature γ t • normal γ t) t ∧",
     "HasDerivAt (tangent γ) (curvature γ t • binormal γ t) t ∧",
     "Frenet–Serret with T′ = κB"),
    ("M9", "LeanTheory/Sanity/Rupert.lean", "not_isRupert_singleton",
     "theorem not_isRupert_singleton (v : E3) : ¬ IsRupert {v} := by",
     "theorem not_isRupert_singleton (v : E3) : IsRupert {v} := by",
     "a single point is Rupert"),
    ("M10", "LeanTheory/Theory/Curves/SphereAngle.lean", "angle_le_integral_norm_deriv",
     "angle (u a) (u b) ≤ ∫ t in a..b, ‖deriv u t‖ := by",
     "angle (u a) (u b) ≤ (∫ t in a..b, ‖deriv u t‖) / 2 := by",
     "angle on the sphere ≤ half the arc length"),
    ("M11", "LeanTheory/Kernel/Curves.lean", "curvature_eq_norm_of_unit_speed",
     "(hunit : ∀ t, ‖deriv γ t‖ = 1) (t : ℝ) : curvature γ t = ‖deriv (deriv γ) t‖ := by",
     "(hunit : ∀ t, ‖deriv γ t‖ = 1) (t : ℝ) : curvature γ t = 2 * ‖deriv (deriv γ) t‖ := by",
     "unit-speed curvature is twice ‖γ″‖"),
]


def lean(path):
    p = subprocess.run(["lake", "env", "lean", str(path)], capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def theorem_span(text, name):
    """Line range (1-based) of the declaration `name` in text."""
    lines = text.splitlines()
    start = next(i for i, l in enumerate(lines) if re.match(rf"\s*theorem {re.escape(name)}\b", l))
    end = len(lines)
    for j in range(start + 1, len(lines)):
        if re.match(r"(theorem|lemma|def|noncomputable|end |section|namespace|/--|@\[)", lines[j]):
            end = j
            break
    return start + 1, end


results = []
controls = {}
for mid, f, thm, old, new, claim in MUTANTS:
    src = pathlib.Path(f).read_text(encoding="utf-8")
    k = re.search(rf"theorem {re.escape(thm)}\b", src).start()
    assert src.find(old, k) != -1, (mid, "old text not found in the theorem")
    if f not in controls:
        cpath = OUT / ("control_" + f.replace("/", "_"))
        cpath.write_text(src, encoding="utf-8")
        rc, out = lean(cpath)
        controls[f] = rc == 0 and ": error" not in out
    j = src.find(old, k)
    mutated = src[:j] + new + src[j + len(old):]
    mpath = OUT / f"{mid}_{pathlib.Path(f).name}"
    mpath.write_text(mutated, encoding="utf-8")
    rc, out = lean(mpath)
    errs = [int(m.group(1)) for m in re.finditer(rf"{re.escape(mpath.name)}:(\d+):\d+: error", out)]
    lo, hi = theorem_span(mutated, thm)
    first = min(errs) if errs else None
    ok = controls[f] and rc != 0 and first is not None and lo <= first <= hi
    msg = ""
    if first is not None:
        m = re.search(rf"{re.escape(mpath.name)}:{first}:\d+: error: ?(.*)", out)
        msg = m.group(1)[:120] if m else ""
    results.append(dict(id=mid, file=f, theorem=thm, claim=claim, rejected=rc != 0,
                        first_error_line=first, theorem_lines=[lo, hi], error_in_theorem=ok,
                        control_compiles=controls[f], first_error=msg))
    print(f"{mid}: {'REJECTED' if ok else 'PROBLEM'} {thm}: {claim} | line {first} in {lo}-{hi} | {msg}",
          flush=True)

(OUT / "results.json").write_text(json.dumps(results, indent=1, ensure_ascii=False))
print("ALL REJECTED" if all(r["error_in_theorem"] for r in results) else "SOME NOT REJECTED")
