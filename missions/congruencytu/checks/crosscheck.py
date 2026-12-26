"""The C++ minor test agrees with the Python one on random small binary matroids."""
import random
from bm import *

random.seed(1)
hits = {t.name: 0 for t in FOUR}
for trial in range(600):
    r = random.randint(3, 7)
    cols = random.sample(range(1, 1 << r), random.randint(r, min((1 << r) - 1, 14)))
    a, b = minors_in(cols, FOUR), minors_in_python(cols, FOUR)
    assert a == b, (cols, a, b)
    for x in a:
        hits[x] += 1
print("agree on 600 random matroids; positives:", hits)
