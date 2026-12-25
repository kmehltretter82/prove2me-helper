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
  - `CongruencyTU.Seymour.irreducible_sum3_of_split` (child B; theorem 5a3ede4c-6a5b-56fa-b3cb-c50862c2c80a, proof ACCEPTED, submission c106e62a-73f2-4a56-9bbd-c221a6da318a)
  - `CongruencyTU.Seymour.decomp_extend` (child D; theorem 381b183c-033e-51cb-b270-a948a5d98e83, proof ACCEPTED, submission e2a84d74-bb41-4996-aa1f-31eb2ee30960, 500 lines; source `lean/Seymour_decomp_extend.lean`)
  - `CongruencyTU.Seymour.network_extend` (child E; theorem 18fca784-6777-5d9f-be26-7d253f90d3c5, proof ACCEPTED, submission 32cf6a15-200c-409c-b4a5-608e33dd1dea, 479 lines; source `lean/Seymour_network_extend.lean`)
  - `CongruencyTU.Network.network_realize` (task 2; note: `realize` makes choices with `Classical.epsilon`, so a computable version may still be needed for a RAM program; theorem dcc06c2b-fe3b-52f5-b121-5813a5ee24d9, submission 0d64d01b-4f7f-459d-a92f-6fdc088916ad ACCEPTED, 2026-12-25). It uses the public definition `CongruencyTU_NetworkRealize` (bdae6020-39af-5d48-b5ca-0a6d077b4304).
  - `CongruencyTU.NetCCC.claim_37` (Claim 37 of Lemma 36, both directions; theorem 6c6d1583-9cfe-5e22-a387-889027d775c0, submission baf3961a-3719-4d94-a3b2-d10228ba3e6e ACCEPTED, 2026-12-25, branch `cloud/theorem-35`; source `lean/NetCCC_claim_37.lean`). It uses the new public definition `CongruencyTU_NetworkCCC` (6b1ad0ac-8430-5171-ab5d-219055f88de1; source `Def_CongruencyTU_NetworkCCC.lean`).
- **Accepted sketches:**
  - `CongruencyTU.Seymour.decomposition_cases_transpose` (5adb4dc0-d3ad-55d3-9ce6-12ff12a49786) ⇐ child A `Seymour.irreducible_cases` + proved B, C, D, E. SKETCH_ACCEPTED, submission 169cc1a7-9ee0-4bc0-bdcc-089ee182c947, 450 lines; source `lean/Seymour_decomposition_cases_transpose_sketch.lean`. Child A is public and open: theorem 88d978e2-3d12-5320-9bf6-8a8aba4bff69 (statement `lean/Seymour_irreducible_cases_statement.lean`). The assembly is fully proved (only the five children are imported); it needs `Theorems.Thm_CongruencyTU_Seymour_*` modules locally (sorry stubs).
  - theorem_14 ⇐ `Seymour.decomposition_cases` ∧ `Seymour.decomposition_algorithm`
  - theorem_15 ⇐ theorem_35, 40, 52 + `BaseBlock.case_classifier` + `BaseBlock.solver_dispatch`
  - **theorem_35** (d83aa50b-c778-4cec-a3cb-19483eb6fc04) ⇐ `NetCCC.lemma_36` ∘ `NetCCC.lemma_39` ∘ `NetCCC.theorem_38`, with correctness from the proved `NetCCC.claim_37` and the open `Supplement.theorem_11_ii`.
    - SKETCH_ACCEPTED, submission 9101473b-f257-4dbf-bb62-af9f64e9594a, 2026-12-25, branch `cloud/theorem-35`; source `lean/theorem_35_sketch.lean`. Plan: `M11_theorem35_plan.md`.
    - Open children, all public:
      - `NetCCC.theorem_38`: CGM92 randomized exact length circulation; 40154758-ea6c-59a6-887e-c518a23cee41.
      - `NetCCC.lemma_39`: XLC solver ⇒ CCC solver; 3be42d75-6fc8-5591-a805-b0fad6decbc0.
      - `NetCCC.lemma_36`: CCC solver ⇒ network-CCTU program with answer `ReducedOut`; 94f74008-f4f0-5823-9e63-8c009dff64b1.
      - `Supplement.theorem_11_ii`: proximity, first clause of Theorem 11 (ii); 4275a9c6-4526-5f2d-b058-9d6e86fb0433.
    - Statements: `lean/NetCCC_children_statements.md`.
- **Open:** theorem_22, 14, 35 (sketch accepted, see above), 40, 52, 15, 2, and theorem_18 (unfaithful, not needed).

## Tasks for the cloud session (pure matrix/graph maths; suits Opus 5.6)
1. **DONE (cloud session, 2026-12-25): child D `Seymour.decomp_extend`** (Artmann App. B.4) and **child E `Seymour.network_extend`**.
   - Statements are in `M10_research_round4.md` §7, uploaded verbatim as public theorems; both proofs ACCEPTED (see State).
   - Both compile in about 5 s at default heartbeats and use only propext, Classical.choice, Quot.sound.
   - Reusable pieces: D has `tu_scale` (signed copies of rows of a TU matrix stay TU) and a symmetry trick (one `addRow` lemma, then block swap and transpose). E has the potential form `NetExt.Net` with `row_add` / `col_add`, which also fits other "restore a line" arguments on network matrices.
   - Lean notes: see `notes/SWARM_LOG.md`.
2. **`NetworkRealize` maths core** (Lemma 32, realizing a network matrix).
   - **Done** (2026-12-25): `CongruencyTU.Network.network_realize`, see State. Correctness only; no RAM program and no running-time bound.
   - Sources: `Def_CongruencyTU_NetworkRealize.lean` (the procedure), `M12_NetworkRealize_solution.lean` (the proof).
   - Plan: `M12_network_realize.md`.
3. **Child A `irreducible_cases`** (Schrijver Cor. 19.6b), via Truemper.
   - Plan: `M10_childA_plan.md`. This is large: 6–9.5k lines.
4. **Sketch for decomposition_cases** (D and E are now proved, so only A is missing): `decomposition_cases ⇐ A`, using the proved B, C, D and E.
   - **DONE (branch `cloud/sketch-14`, 2026-12-25): sketch accepted, see State. Only child A remains open for decomposition_cases_transpose.** Originally: Target: the public `CongruencyTU.Seymour.decomposition_cases_transpose` (5adb4dc0-d3ad-55d3-9ce6-12ff12a49786).
   - Submit child A `Seymour.irreducible_cases` (§5.1) as a new open child theorem.
   - Write the §4.6 assembly in Lean: core existence, irreducibility of the core, transpose transport, R1/R2, and the §4.5 pivot block computation, using the proved B–E.
   - Then verify the sketch.

5. **Sketch for theorem_35** (network matrices, randomized; paper Section 4.1).
   - **DONE (branch `cloud/theorem-35`, 2026-12-25): sketch accepted, Claim 37 proved, see State.**
   - Remaining: Theorem 11 (ii) is the open mathematics; the three algorithmic children are RAM tasks.
   - Plan, design decisions and notes for the provers of the open children: `M11_theorem35_plan.md`.

## Tasks that stay local
- **theorem_52 sketch:** `submit/M13Split/Check.lean` has a parse error at line 83, column 59, inside a struct literal `{ k := …, c := 0 } : OInst`. Fix it, check with LSP, then run `up.py`.
- **theorem_22 upload:** stage-2 extraction paused at 24 of 64 modules. To resume:
  `nohup bash notes/m09split/stage2.sh >> notes/m09split/stage2.log 2>&1 &`
- **theorem_40 blueprint:** `Lean/Proofs/M12_Blueprint.lean`.

## Files in this folder
- `lean/`: the accepted proofs of children D and E (the same files that were uploaded), and the theorem_35 files listed below.
- `M10_research_round4.md`: the route for decomposition_cases through children A–E, with the Lean statements in §7.
- `M10_childA_plan.md`: the plan for child A.
- `M12_network_realize.md`: the plan for NetworkRealize.
- `M11_theorem35_plan.md`: the paper plan and Lean reduction for theorem_35.
- `Def_CongruencyTU_NetworkCCC.lean`: the definition module of the theorem_35 reduction (CCC, XLC, the Lemma 36 network, `ReducedOut`).
- `lean/NetCCC_claim_37.lean`, `lean/theorem_35_sketch.lean`, `lean/NetCCC_children_statements.md`: the accepted proof of Claim 37, the accepted sketch, and the five child statements.

The local Lean drafts are not in this repo, so the cloud session starts from these notes. The draft names mentioned above are for reference.

Get the platform definitions from prove2.me: modules `Definitions.Def_CongruencyTU_*` (Core, Sums, Seymour, Network, Machine, Instance, Appendable, Pattern). Get the proved public theorems the same way. Upload each proved result right away, as a standalone public theorem with a proof.
