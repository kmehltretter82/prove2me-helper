# CongruencyTU: handoff for a Claude Code cloud session (2026-12-25)

Mission: Prove2Me CongruencyTU (id b8dc064c-9ce4-4be1-b29e-df3c574a4cd5), Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Setup: `scripts/setup_cloud.sh`. API client: `scripts/p2m.py`, which reads `PROVE2ME_API_KEY` from a cloud secret. Rules: `docs/AGENT_PRACTICES.md`.

## Hard rules
- No `sorry` (not even in comments), no `native_decide`, no new axioms, no `macro`.
- Import only Mathlib and the platform `Definitions.*` / `Theorems.*`.
- `theorem solution` goes at top level, with `open CongruencyTU`.
- Diff every statement against the canonical platform statement before submitting.
- At most 2 failed submissions per target.
- Server limits: about 300 s compile, 200k heartbeats, 1 MiB per file.
- Never post to Slack or GitHub issues for the user; the agent may draft.

## State
- **Proved:** lemma_7, lemma_8, lemma_21, lemma_25, lemma_54, lemma_57, theorem_19.
- **Proved today and public:**
  - `CongruencyTU.Seymour.pivot_core`
  - `CongruencyTU.Network.network_tu`
  - `CongruencyTU.Network.tree_potential`
  - `CongruencyTU.Seymour.irreducible_sum3_of_split` (child B; theorem 5a3ede4c-6a5b-56fa-b3cb-c50862c2c80a, proof submitted 2026-12-25)
  - `CongruencyTU.Network.network_realize` (task 2; theorem dcc06c2b-fe3b-52f5-b121-5813a5ee24d9, submission 0d64d01b-4f7f-459d-a92f-6fdc088916ad ACCEPTED, 2026-12-25). It uses the public definition `CongruencyTU_NetworkRealize` (bdae6020-39af-5d48-b5ca-0a6d077b4304).
- **Accepted sketches:**
  - theorem_14 ⇐ `Seymour.decomposition_cases` ∧ `Seymour.decomposition_algorithm`
  - theorem_15 ⇐ theorem_35, 40, 52 + `BaseBlock.case_classifier` + `BaseBlock.solver_dispatch`
- **Open:** theorem_22, 14, 35, 40, 52, 15, 2, and theorem_18 (unfaithful, not needed).

## Tasks for the cloud session (pure matrix/graph maths; suits Opus 5.6)
1. **Child D `Seymour.decomp_extend`** (Artmann App. B.4) and **child E `Seymour.network_extend`**.
   - Statements are in `M10_research_round4.md` §7.
   - Prove them, then submit them as standalone public theorems.
2. **`NetworkRealize` maths core** (Lemma 32, realizing a network matrix).
   - **Done** (2026-12-25): `CongruencyTU.Network.network_realize`, see State. Correctness only; no RAM program and no running-time bound.
   - Sources: `Def_CongruencyTU_NetworkRealize.lean` (the procedure), `M12_NetworkRealize_solution.lean` (the proof).
   - Plan: `M12_network_realize.md`.
3. **Child A `irreducible_cases`** (Schrijver Cor. 19.6b), via Truemper.
   - Plan: `M10_childA_plan.md`. This is large: 6–9.5k lines.
4. **Sketch for decomposition_cases** once D and E are proved: `decomposition_cases ⇐ A`, using the proved B, C, D and E.

## Tasks that stay local
- **theorem_52 sketch:** `submit/M13Split/Check.lean` has a parse error at line 83, column 59, inside a struct literal `{ k := …, c := 0 } : OInst`. Fix it, check with LSP, then run `up.py`.
- **theorem_22 upload:** stage-2 extraction paused at 24 of 64 modules. To resume:
  `nohup bash notes/m09split/stage2.sh >> notes/m09split/stage2.log 2>&1 &`
- **theorem_40 blueprint:** `Lean/Proofs/M12_Blueprint.lean`.

## Files in this folder
- `M10_research_round4.md`: the route for decomposition_cases through children A–E, with the Lean statements in §7.
- `M10_childA_plan.md`: the plan for child A.
- `M12_network_realize.md`: the plan for NetworkRealize.

The local Lean drafts are not in this repo, so the cloud session starts from these notes. The draft names mentioned above are for reference.

Get the platform definitions from prove2.me: modules `Definitions.Def_CongruencyTU_*` (Core, Sums, Seymour, Network, Machine, Instance, Appendable, Pattern). Get the proved public theorems the same way. Upload each proved result right away, as a standalone public theorem with a proof.
