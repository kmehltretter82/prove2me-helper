# Finite checks of `M10_childA_plan.md` (2026-12-25)

These check the paper argument of the plan. The accepted sketch on child A does not depend on them.

| Check | Script | Result |
|---|---|---|
| F1, F4 (R10 has no regular simple extension, R12 has 4) | `facts.py` | reproduced |
| `baseR10`, `signedR12` are TU, 3-connected, neither graphic nor cographic | `matrices.py` | yes |
| 4.4, \|W\| = 1 | `classify.py 1` | 505 configurations: 455 nonregular, 28 with R12, 22 with none of the four; all 22 are graphic and 3-connected |
| 4.4, \|W\| = 2 | `classify.py 2` | 1437: 1320 nonregular, 106 with R12, 11 with none; all 11 are graphic and 3-connected |
| 4.4, leftovers of \|W\| = 1 with one added chord | `chords.py` | running; log `chords1.log` |
| 4.4, \|W\| = 3, 4 | `classify.py 3 4` | running; log `w234.log` |
| 4.3 triangle case, 4.4 end cases 2-4 | `rest.py` | running; log `rest.log` |
| A2, the 2-element cases (c.1), (c.2) | - | **not run** (needs Truemper's statement of 11.3.12) |

Notes.
- The counts for |W| = 1 differ from the plan (515 configurations, 11 with none); the symmetry reduction or the list of configurations differs. I did not find the cause.
- A configuration without any of the four matroids is not a counterexample if it is graphic, since M is assumed nongraphic.
  But the full graph may have further edges, so the graphic leftovers still need the chord check.
