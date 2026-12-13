# 强哥德巴赫猜想的研究笔记

> [!IMPORTANT]
> **`未解决 / UNSOLVED`**
>
> The strong Goldbach conjecture remains open. We have neither a proof nor a counterexample.
>
> 本文只证明有限范围的结论和辅助定理。对任意大于 2 的偶数，仍需证明它至少有一种素数分拆。

## 主要结果

**删掉 12 个素数仍然够用。** 对 694 至 1024 的每一个偶数，任意删除至多 12 个素数之后，都还能用剩下的两个素数相加得到它，允许重复。12 不能换成 13。比如 992 恰好有 13 种无序分拆，删去各对的较小端就能全部破坏。较小端为

```text
73 109 139 163 181 223 241 283 331 349 373 379 421
```

Lean 同时核验了 4 至 1024 的全部 511 个偶数，以及每个偶数起点到 1024 的精确删除阈值。这个范围用于验证删除问题的强度。常规的[大规模计算验证](https://doi.org/10.1090/S0025-5718-2013-02787-1)已经覆盖到 $4\cdot10^{18}$。

**固定和为什么重要？** 332 有 6 种无序素数分拆。把它的加法表重新配对，可以保留每一列的所有数字，并保持每个 $1\le d\le34$ 的两列真因数联合统计，却让双素数行从 12 行降到零。换位后各行的和不再固定为 332。详见[有限实例与大尺度推导](Switching.md)。

**还缺哪一步？** 对每个偶数都要证明至少有一对素数。总量、平均数和几乎处处的估计都允许例外。本文的[筛法和删除法](Methods.md)分别指出了候选数素性、逐点下界和稀疏删除稳定性中尚未证明的条件。

## 形式化范围

| 文件 | Lean 检查的结论 |
|---|---|
| [GoldbachFinite.lean](GoldbachFinite.lean) | 有限区间、任意删除和精确阈值，含 `remove_twelve` 与 `thirteen_block_992` |
| [GoldbachSwitch.lean](GoldbachSwitch.lean) | `switch_table` 给出有限换位，`Example332.countermodel` 核验 332 全表的观测和失败的固定和条件 |
| [GoldbachRobust.lean](GoldbachRobust.lean) | `prime_robustness_iff` 证明两个定量断言等价。两侧的真实性都仍待证明 |
| [GoldbachBlocks.lean](GoldbachBlocks.lean) | `delete_block` 给出使一整块偶数失去表示的有限删除上界 |
| [GoldbachSieve.lean](GoldbachSieve.lean) | 任意固定筛深的候选对构造、素性充分条件、100 的成功例和 58 的判据障碍 |
| [GoldbachParity.lean](GoldbachParity.lean) | 有限乘积模型的边缘分布、全通过质量差和局部线性下界的局限 |

**文字论证的范围。** [换位笔记第 2 至 6 节](Switching.md) 推导了几乎所有偶数上、观测范围到 $N^{0.69}$ 的统计现象。该部分依赖经典解析数论，尚未用 Lean 验证。另见[其他方法](Methods.md)中明确标注的中国剩余定理应用、实对数比较与渐近推论。以上为 OpenAI Codex 辅助完成的研究笔记，未经同行评审，不主张首证。

## 复核

在本目录使用 Lean 4.28.0。所有文件独立运行，只需标准库。Python 3.10 或更高版本可另行复核整数例子。

```sh
lean -DwarningAsError=true GoldbachFinite.lean
lean -DwarningAsError=true GoldbachSwitch.lean
lean -DwarningAsError=true GoldbachRobust.lean
lean -DwarningAsError=true GoldbachBlocks.lean
lean -DwarningAsError=true GoldbachSieve.lean
lean -DwarningAsError=true GoldbachParity.lean
python Check.py
```

[原始验证记录](Verification.txt) 列出 Lean 版本、源文件 SHA-256、38 项公理检查与退出码。[整数复核脚本](Check.py) 不依赖 Lean 的结果。
