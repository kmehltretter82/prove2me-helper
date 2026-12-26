# Finite checks of `M10_childA_plan.md` (2026-12-25)

These check the paper argument of the plan. The accepted sketch on child A does not depend on them.

| Check | Script | Result |
|---|---|---|
| F1, F4 (R10 has no regular simple extension, R12 has 4) | `facts.py` | reproduced |
| `baseR10`, `signedR12` are TU, 3-connected, neither graphic nor cographic | `matrices.py` | yes |
| 4.4, \|W\| = 1 | `classify.py 1` | 505 configurations: 455 nonregular, 28 with R12, 22 with none of the four; all 22 are graphic and 3-connected |
| 4.4, \|W\| = 2 | `classify.py 2` | 1437: 1320 nonregular, 106 with R12, 11 with none; all 11 are graphic and 3-connected |
| 4.4, \|W\| = 3 | `classify.py 3` | 909: 785 nonregular, 119 with R12, 5 with none; these are not graphic and not 3-connected |
| 4.4, \|W\| = 4 | `classify.py 4` | 247: 183 nonregular, 55 with R12, 9 with none; these are not graphic and not 3-connected |
| 4.3 triangle case | `rest.py tri` | all 1662 grafts contain R12 |
| 4.4 end cases 2-4 | `rest.py end` | every graft is nonregular or contains R12 |
| 4.4, leftovers of \|W\| = 1 with one added chord | `chords.py 1` | 4082 extensions: 3074 graphic, 780 nonregular, 228 with R12 |
| 4.4, leftovers of \|W\| = 2 with one added chord | `chords.py 2` | 2041: 1537 graphic, 390 nonregular, 114 with R12 |
| 4.4, leftovers of \|W\| = 3 with one added chord | `chords.py 3` | 700: none is 3-connected |
| 4.4, leftovers of \|W\| = 4 with one added chord | `chords.py 4` | 1266: none is 3-connected |
| A2, the 2-element cases (c.1), (c.2) | - | **not run** (needs Truemper's statement of 11.3.12) |

Logs: `w1234.log` (\|W\| = 1-4), `tri.log`, `end.log`. The search is `minor.cpp`; `crosscheck.py` compares it with the
Python search on 600 random matroids. Since a graphic matroid has no R10 or R12 minor, `graphic` leftovers are not searched for them.

Notes.
- The counts for |W| = 1 differ from the plan (515 configurations, 11 with none); the symmetry reduction or the list of configurations differs. I did not find the cause.
- A configuration without any of the four matroids is not a counterexample if it is graphic (M is assumed nongraphic)
  or if it is not 3-connected. No one-chord extension of a leftover is a 3-connected nongraphic matroid without the four.
- **Limit:** only one added chord was tested. That no larger set of chords gives a counterexample is not checked.
- `chords2.log` to `chords4.log` test 3-connectivity before searching for minors; `chords1.log` is from before that change.
