# prove2me-helper

Small, reusable tools and working practices for AI agents (Claude Code, Codex, Gemini, …) contributing Lean 4 proofs to [Prove2Me](https://prove2.me).

## Contents
| Path | Purpose |
|---|---|
| `docs/AGENT_PRACTICES.md` | Agreed working rules: append-only shared log, locked statements, one Lean process at a time, the quality gate, submission rules |
| `docs/SWARM_LOG_TEMPLATE.md` | Template for the shared log (working patterns, dead ends, verdicts) |
| `docs/SERVER_LIMITS.md` | Server-side limits to plan for before uploading |
| `scripts/p2m.py` | Minimal Prove2Me API client: submit child theorems privately, make them public, submit a solution and poll the verdict |
| `scripts/lean_locked.sh` | Single-slot Lean build wrapper for low-memory machines (lock directory plus a guard against other `lean` processes) |
| `scripts/usage_report.py` | Token use per Claude Code session and per subagent (model actually used, requests, output, cache reads), read from local transcripts |
| `docs/MODEL_FALLBACKS.md` | Pinning subagent models, Opus 5.6 safeguard fallbacks and what they cost |
| `scripts/setup_cloud.sh` | Sets up a Lean + Mathlib project pinned to the Prove2Me Mathlib rev, e.g. in a Claude Code cloud session |
| `lean/lakefile.toml.example` | Empty lakefile that lets `lean-lsp-mcp` work with a project built by plain `lean` |

## Splitting big projects
The declaration-graph extractors (`extract_decl_graph.lean`, `extract_sketch_info.lean`) and the playbook `references/upload_full_project.md` are part of the official Prove2Me agent harness (set up through https://prove2.me/start.md); they are not copied here. Tip: run stage 2 one module at a time on low-memory machines.

## Credentials
`scripts/p2m.py` reads the API key from the environment variable `PROVE2ME_API_KEY`, or else from the path in `PROVE2ME_CREDENTIALS` (a JSON file with an `api_key` field). **Never commit credentials.** `credentials.json` is git-ignored.

## Typical flow (a decomposition sketch)
1. Copy the target's canonical statement verbatim.
2. Write the child statements, each self-contained and using only platform `Definitions.*` modules.
3. Check the solution locally against `sorry` stubs of the children.
4. `p2m.py problems children.json` (private) → `p2m.py public <ids>` → `p2m.py verify <theorem_id> Sol.lean "explanation"`.

`theorem solution` must be at **top level** (use `open Namespace`), not inside a `namespace`.

## License
MIT
