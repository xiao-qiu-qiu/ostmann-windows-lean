# A Finite-Window Discrepancy Bound for Sumsets Near the Primes (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (6 pages)](paper/ostmann_windows_paper.pdf) · [中文译本 PDF (3 pages)](paper/ostmann_windows_paper_zh.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional **Lean 4.36.0** formalization and self-contained manuscript establishing quantitative finite-window discrepancy lower bounds for the symmetric difference $((A + B) \triangle \mathbb{P}) \cap I$ for **arbitrary** intervals $I = (x, x + H]$ and **completely unrestricted** summands $B \subset \mathbb{Z}$, pushing the controlled summand size $|A|$ up to $c \log H / (\log\log H)^4$.

---

## Main Results (2 Native Theorems in `Ostmann`)

Let $I = (x, x + H]$, $M = \max A - \min A \le H/2$, and $I^\circ = (x + M, x + H - M]$. Both top-level declarations in [`lean/src/OstmannWindows.lean`](lean/src/OstmannWindows.lean) use standard Lean 4 / Mathlib primitives directly (`Set.ncard`, `A + B`, `∆`, `Set.Ioc`, `n.toNat.Prime`):

| Lean Declaration | Controlled Side $A$ | Discrepancy Lower Bound $\#(((A+B)\triangle\mathbb{P}) \cap I)$ |
|---|---|---|
| `Ostmann.finite_window` | $2 \le |A| \le c\log H / (\log\log H)^4$ | $\#(\mathbb{P} \cap I^\circ) - C H / (\log H \log\log H)$ |
| `Ostmann.finite_window_eps` | $2 \le |A| \le (\log H)^{1-\varepsilon}$ ($0 < \varepsilon < 1$) | $\#(\mathbb{P} \cap I^\circ) - C_\varepsilon H / (\log H)^{1+\varepsilon/2}$ |

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download `OstmannWindows-4.36.0-offline.zip` (42.8 MB, binary-free) from **GitHub Release (`v1.0.0`)**, unzip it, and run with official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA-256 7ada5f8028a8fee1c6e424d678c697bedca48cf79a834b63facff10e6d2f41fb` (`ostmann-windows.jsonl`, 271,303,305 bytes)
- Targets `Ostmann.finite_window`, `Ostmann.finite_window_eps` verified; axioms strictly `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution`

---

## Verification Summary & Honest Boundaries

- **Proof corpus**: 22 modules (Mathlib + a single elementary Mertens lemma from the locked Goldbach repository); zero `sorry`, zero custom axioms.
- **Honest scope**: The lower bound is expressed in terms of the actual inner prime count $\#(\mathbb{P} \cap I^\circ)$ (no short-interval prime count assumption is needed), and constrains the size/diameter of one summand $A$ while leaving $B$ completely arbitrary; it is not the two-sided unconstrained Ostmann conjecture.

---

## AI Contribution Statement & Acknowledgements

> This work was conducted through human–AI collaboration. The core mathematical proof and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex), over Mathlib and a single elementary Mertens lemma. **Gemini 4 Neon** (via Antigravity) assisted with independent auditing, verification-kit packaging, manuscript editing, the Chinese edition, and repository setup. The human author directed problem selection, workflow orchestration, independent verification, and academic integrity review, and assumes responsibility for the published results.
