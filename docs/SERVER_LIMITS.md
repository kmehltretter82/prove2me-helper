# Prove2Me server limits (plan for them before uploading)

- **Compile timeout about 300 s** (in the platform's `contribute.md`). The server can be slower than a local build because it first fetches dependencies. Prefer targeted Mathlib imports over `import Mathlib`.
- **Default `maxHeartbeats` 200,000** (Lean's default). A proof that needs more must contain its own `set_option maxHeartbeats N in`.
- **Proof-file upload cap of 1 MiB** (1,048,576 UTF-8 bytes), as reported by users. Split larger solutions into child theorems.
- The word `sorry` in a comment can trip scanners. Keep it out of solution files entirely.
- No `macro`/custom syntax or other metaprogramming in submissions (soundness guard).
- Failed verdicts stay on record. Check locally first, against `sorry` stubs of the imported child theorems.
