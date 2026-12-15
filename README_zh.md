# 素数附近和集的有限窗定量偏差下界（Ostmann 有限窗问题，Lean 4.36.0）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#验证摘要与诚实边界)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [英文论文 PDF (6 页)](paper/ostmann_windows_paper.pdf) · [中文译本 PDF (3 页)](paper/ostmann_windows_paper_zh.pdf) · [独立复验指南](verify/AGENT_VERIFY_GUIDE.md)

本仓库包含有限窗 Ostmann 问题的无条件 **Lean 4.36.0** 形式化证明与中英文论文：对任意长度 $H$ 的实窗口 $I=(x,x+H]$，在受控一侧 $A$ 的直径 $M \le H/2$ 且基数推进至 $2 \le |A| \le c\log H / (\log\log H)^4$、另一侧 $B \subset \mathbb{Z}$ **完全任意**的条件下，证明对称差 $((A+B)\triangle\mathbb{P}) \cap I$ 的下界至少为削边内窗实际素数个数减去 $CH/(\log H\log\log H)$。

---

## 核心定理（2 条 `Ostmann` 导出定理）

- `Ostmann.finite_window`：$2 \le |A| \le c\log H/(\log\log H)^4 \implies \#(((A+B)\triangle\mathbb{P})\cap I) \ge \#(\mathbb{P}\cap I^\circ) - CH/(\log H\log\log H)$
- `Ostmann.finite_window_eps`：对任意固定 $0<\varepsilon<1$，$2 \le |A| \le (\log H)^{1-\varepsilon} \implies \#(((A+B)\triangle\mathbb{P})\cap I) \ge \#(\mathbb{P}\cap I^\circ) - C_\varepsilon H/(\log H)^{1+\varepsilon/2}$

---

## 离线一键内核复验（无需 Mathlib / Lake）

从 **GitHub Release (`v1.0.0`)** 下载 `OstmannWindows-4.36.0-offline.zip`（42.8 MB），解压后运行：

```bash
python -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

成功标志：导出 SHA-256 `7ada5f8028a8fee1c6e424d678c697bedca48cf79a834b63facff10e6d2f41fb`，公理严格为 `{Classical.choice, Quot.sound, propext}`，`Lean default kernel accepts the solution`（退出码 `0`）。

---

## 验证摘要与诚实边界

- **源码规模**：22 个模块（Mathlib + Goldbach 证明仓单条初等 Mertens 引理），零 `sorry`、零自定义公理。
- **诚实边界**：主项采用削边内窗的实际素数计数（不假设每个短窗均有通常密度的素数），要求受控一侧 $A$ 满足基数与直径界，并非两侧无约束版本。

---

## AI 贡献声明与致谢

> 本研究通过人机协作完成。核心数学证明与 Lean 4 形式化**主要由 AI 系统（GPT-6.3-Astra，经由 Dots 与 Codex）完成**。**Gemini 4 Neon**（Antigravity）协助完成了审计、复验包封装、中英文论文修订与仓库整理。人类作者负责选题、工作流编排、独立复验与学术诚信审核，并对公开发布的成果承担责任。
