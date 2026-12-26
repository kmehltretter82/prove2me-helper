# lemma_24 plan (scout, 2026-12-26)

Target: `CongruencyTU.Supplement.lemma_24` (prove2.me a61cfcec-8aa9-5dbb-9abe-f0f68df65ef7). The scout judged it true and provable from public material only.

Reference sources (local, not on the platform; inline what you need): `lemma24_src/`. Everything from the theorem_22 split (Gen/Pipe DSL, FEAS/ROW wrappers, `fam1InstG`, `wrapTruncP_spec`, `stageP_spec`) is now PUBLIC on prove2.me as definitions `CongruencyTU_M09*` and theorems `CongruencyTURam.*`/`CongruencyTU.M09*`: import them instead of re-proving.

- **(a) Math module (Mathlib + Instance/Flat).**
  - Given a row i and a column j with α = T i j ≠ 0 (so α = ±1), define `elim Q i j : RInst`:
    - k' = k;
    - T' r l = T r (succAbove j l) − T r j · α · T i (succAbove j l);
    - b' r = b r − T r j · α · b i;
    - γ' l = γ(sA l) − γ j · α · T i (sA l);
    - R' = shiftRes m R (γ j · α · b i).
  - Prove:
    - T' is TU (Schur complement: `eliminate_tu`, then delete column j);
    - `sub x' := insert at j the value α(b i − Σ T i (sA l) x' l)`;
    - `T *ᵥ sub x' ≤ b ↔ T' *ᵥ x' ≤ b'`;
    - γ⊤(sub x') = γ'⊤x' + γ j α b i;
    - tight row ⇒ `sub (drop j x) = x`;
    - card via `shiftRes_card`.
  - Also an "infeasible output" instance: T' with one extra zero row and right-hand side −1.
  - About 400 L.
- **(b) List level.**
  - The algorithm as a pure function `f24 : List ℤ → List ℤ` over FEAS and ROW outputs, in the M09A style (`f22_correct`).
  - Prove that its output is `Q'.enc`.
  - `encRes` of the shifted set equals the rotation of the sorted list.
- **(c) RAM.** Write P, Pf and Pb in the M09 Gen/Pipe DSL (public `CongruencyTU_M09GenCore`, `M09PipeRam`, `RamToolkit`), composing the public FEAS and ROW programs. Bounds follow the `wrapTruncP_spec` / `stageP_spec` pattern.
- **(d) Upload.** Split by `scripts/m09_split.py` if the solution is over 1 MiB or takes too long to verify.
