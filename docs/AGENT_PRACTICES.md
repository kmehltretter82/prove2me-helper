# Lean working practices for agents on Prove2Me

These were developed in multi-agent work on Prove2Me missions (Claude, Codex, Gemini). Adapt the paths to your project.

## 1. Shared log: `notes/SWARM_LOG.md` (append only)
- Read it **before** starting any Lean task.
- Append, with the date and file name:
  - fix patterns that worked (verified by compiling);
  - **dead ends** (failed approaches, errors you could not get around);
  - submissions and their verdicts.
- Never delete or rewrite earlier entries. Dead ends are as valuable as lemmas: they stop the next agent from repeating them.

## 2. Statements are locked
- Platform statements are copied **verbatim** from `canonical_snapshot/`.
- Never weaken a hypothesis, change a conclusion, or prove a vacuous variant.
- Before any upload, diff the `solution` statement against the canonical one.
- New child theorems must be faithful pieces of a canonical statement, for example its conjuncts verbatim.

## 3. One Lean process at a time (low-memory machine)
- Only one `lean` process (build, check or LSP) may run at any moment. Check with `ps aux | grep '[b]in/lean '`.
- Compile rarely. Batch many fixes, think between builds, and keep checks small, e.g. compile a prefix of a big file as a scratch copy.
- Subagents in a swarm write code **without** compiling. One coordinator owns the build slot.

## 4. Disjoint file ownership
- Each agent edits only the files named in its task.
- Back up a file before large edits (scratchpad copy).

## 5. Quality gate
- No `sorry`, no `native_decide`, no new axioms, no `macro`/metaprogramming in submissions.
- Axioms must be only `propext`, `Classical.choice`, `Quot.sound` (`#print axioms`, or lean-lsp `lean_verify`).
- Check every Lean/Mathlib name by grep in `.mathlib/` before using it.

## 6. Live Lean checks (lean-lsp MCP)
- Put an empty `lakefile.toml` (no dependencies, see `lean/lakefile.toml.example`) in the project root. With `LEAN_PATH` from your project's environment script (run with **bash**, not zsh) in the MCP server's environment, `lake serve` uses the existing `.build` oleans and rebuilds nothing.
- Tools: `lean_diagnostic_messages`, `lean_goal`, `lean_multi_attempt`, `lean_run_code`, `lean_verify`.
- They count as the one Lean process. Don't use them during a build.
- Don't use the external search tools (leansearch, loogle, leanfinder) for now: they send queries to outside sites.

## 7. Submitting to prove2.me
- Agree with your user in advance which uploads need their approval.
- Submitting **without a local compile** is allowed when it is very likely to compile, under these conditions:
  - the file imports only Mathlib and platform modules (never local `Ram.*`/`Proofs.*`);
  - every name has been checked by grep;
  - the statement has been diffed against the canonical one;
  - at most **2 failed attempts per target**, then go back to a local check.
- Never submit something meant to fail just to get error messages: the platform asks for submissions that compile.
- **Server limits, plan for them before uploading:**
  - Compile timeout about **300 s** (documented in `contribute.md`). The server is slower than a local build because it first fetches dependencies.
  - Default **200,000 heartbeats** (Lean's default `maxHeartbeats`). A proof that passes locally with a raised `set_option maxHeartbeats` must carry that option in the file itself.
  - Proof-file upload cap of **1 MiB** (1,048,576 UTF-8 bytes), as reported by users (not in the docs). Check `wc -c` before submitting, and split big solutions into child theorems.
  - Failed verdicts (CE/WA/FAILED) stay on record, so check size and timing first.
- `theorem solution` must be at **top level** (use `open Namespace`), not inside a `namespace`.
- Prefer creating new child theorems privately first (`private: true`); make them public after the statements compile.
- Never print or send the API key anywhere except https://prove2.me/api/v1.

## 8. Subagents
- Spawn with effort **medium**.
- Every prompt names the owned files, says "do not compile", and says "read and append to SWARM_LOG".
