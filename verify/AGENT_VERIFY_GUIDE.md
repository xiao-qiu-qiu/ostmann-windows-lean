# Independent Verification Guide — Finite-Window Ostmann Discrepancy (`Ostmann`)

## Fast-Track Offline Kernel Replay (Zero Mathlib / Lake Needed)

1. Install official **Lean 4.36.0** (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and **Python 3.10+**.
2. Download and unzip `OstmannWindows-4.36.0-offline.zip` (42.8 MB, SHA-256 `4f398a3bb61b44b805e3f62e79335f8649e255b11b7b5d1858229e1ff35ec5ec`).
3. Run:

```bash
python -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

### Expected Output (Exit Code `0`)
- `SHA-256 7ada5f8028a8fee1c6e424d678c697bedca48cf79a834b63facff10e6d2f41fb` (`ostmann-windows.jsonl`, 271,303,305 bytes)
- Targets `Ostmann.finite_window`, `Ostmann.finite_window_eps` verified; axioms strictly `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution`

### AI Agent Anti-Cheating Checklist
- Scan `src/*.lean` for `\bsorry\b`, `\badmit\b`, `^\s*axiom\b`, `native_decide`, `@[implemented_by`, `@[extern`, `unsafe` — confirm **0 hits**.
- Review `src/OstmannWindows.lean`: confirm direct use of `Set.ncard`, `A + B`, `∆`, `Set.Ioc`, and `n.toNat.Prime`, with `B : Set ℤ` completely unrestricted.
