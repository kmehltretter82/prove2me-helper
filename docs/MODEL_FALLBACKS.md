# Subagent models, safeguard fallbacks and token use (Claude Code)

What we observed on Lean/maths missions (December 2026). Measure with `scripts/usage_report.py`.

## Pinning a subagent model
- The `opus` alias may resolve to an older Opus. Pin an exact model ID with a custom agent type,
  `.claude/agents/<name>.md` with `model: claude-opus-5-6` in the frontmatter. Agent types load at session start.
- Never trust an agent's statement about its own model. Check `message.model` in its transcript
  (`~/.claude/projects/<project>/<session>/subagents/agent-*.jsonl`); `usage_report.py` shows it per agent.

## Safeguard fallbacks (Opus 5.6)
- Per Anthropic's support article "Why Claude switched models in your conversation with Opus models":
  - cryptanalysis and frontier-LLM flags fall back to Opus 5.5;
  - offensive-cyber flags fall back to Opus 4.8;
  - dual-use biology flags fall back to Opus 5.
- In our runs, prompts about modular arithmetic or congruence constraints together with machine programs or algorithms fell back
  to 5.5. This happened partway through a task, even when the prompt itself looked harmless. Pure matrix, graph and combinatorics
  tasks (total unimodularity, network matrices, decompositions) stayed on 5.6.
- Phrase subagent prompts in the language of the actual mathematics. Do not reword a task to evade a safeguard; narrow its scope instead.

## Cost
- The support article says a refusal before any output is not charged in most categories. The
  fallback answer is billed at the fallback model's rates, and the prompt-cache miss is credited.
  The switch is sticky for the conversation.
- Re-read (cache-read) tokens dominate. Long subagents re-read millions of tokens. In our runs the 5.6
  agents needed far fewer requests (8–12) than comparable runs that fell back to 5.5 (30–39).
- Effort: default medium. Occasionally run one real task at a higher effort to compare; avoid duplicate A/B runs.
