# Lean proofs and research notes

本仓库收录数学与跨学科研究笔记，附原题链接及 Lean 4.28.0 验证记录。每份 Lean 源码都能独立运行。**A403164 为部分形式化**，其组合计数论证见正文。

## [金融工程 · Financial Engineering](FinancialEngineering/README.md)

- [Heston 累计方差的反例和充分条件](FinancialEngineering/Heston.md) · Log-concavity below the Feller threshold, [conditional means](FinancialEngineering/CIRMean.md) and a proposed [all-horizon comparison near the boundary](FinancialEngineering/CIRUniform.md).
- [SVI 的波动率下界](FinancialEngineering/SVI.md)与[两翼极值](FinancialEngineering/Wings.md) · A quantitative gap, strict and saturated slopes, and a [rational single-slice convexity screen](FinancialEngineering/SVIScreen.md).

**Partial formalization.** See the [scope and open questions](FinancialEngineering/README.md) and [verification log](FinancialEngineering/Verification.txt).

## [金融研究笔记 · Finance](Finance/README.md)

- [一人付全款的风险分摊](Finance/Insurance.md) · A proposed proof of Shneer's Conjecture 1 for arbitrary scales, with [exact probabilities and a random-scale extension](Finance/Mixtures.md).
- [调仓频率与收益的时间依赖](Finance/Kelly.md) · Adjacent-horizon log growth, equality conditions and [two fixed-market examples](Finance/Markov.md).
- [自动做市商的联合申报问题](Finance/AMM.md) · Voting by a continuum of liquidity providers, sharp distance bounds and the topology of trading functions.

**Partial formalization.** The [finance index](Finance/README.md) identifies what is checked in Lean and what is proved in writing. [Reproduction log](Finance/Verification.txt).

## [数学、调度博弈与量子输运](Research/README.md)

- [三台机器与七个任务](Research/LBDR.md) · A checked counterexample to the three-machine number in Theorem 5.4 of arXiv:2604.25301v4, with a proposed general proof of the sharp bound.
- [不等强度噪声下的慢模](Research/Transport.md) · A fixed-order diffusion limit for finite periodic cells, with a weighted graph extension.
- [卢卡斯数乘积的五个取值和出现频率](Research/A357520.md) · Exact coefficient sets and counting recurrences for arbitrary positive seeds.
- [Rule 79 任意初态分类](Research/Rule79.md) · Eventual fixation or alternation at every site, and a counting formula for finite seeds.

**Partial formalization.** The [scope table](Research/README.md) separates Lean theorems from analytical arguments and numerical tests. See the [verification log](Research/Verification.txt) for commands and results.

## Number theory, combinatorics and inequalities

> [!NOTE]
> **[强哥德巴赫猜想研究笔记](Goldbach/README.md)** · `未解决 / UNSOLVED`
>
> The strong Goldbach conjecture remains open. This repository contains six Lean proofs of partial results and [notes on their scope](Goldbach/README.md).

| Result | Proof notes · 中文 | Lean source | Main declarations |
|---|---|---|---|
| Fourth-order recurrence for A137644 | [五项递推为什么会抵消？](A137644.md) | [A137644.lean](A137644.lean) | `A137644.recurrence` |
| 123-avoiding permutations with increasing cycles · **partially formalized** | [三循环与生成函数](A403164.md) | [A403164.lean](A403164.lean) | `A403164.no_three_cycles`, `A403164.combine` |
| Zagier-reduced forms of discriminant $n^2+4$ and $n^2-4$ | [为什么刚好除以二？](Proof.md) | [Zagier.lean](Zagier.lean) | `Zagier.count_reduced`, `Zagier.A257008`, `Zagier.A257007` |
| A polynomial inequality for geometric sums | [等系数情形与四次因子](Geometric.md) | [Geometric.lean](Geometric.lean) | `Geometric.equal_coefficients`, `Geometric.sharp_bound`, `Geometric.equality_iff` |

## From a binomial sum to a recurrence

For [OEIS A137644](https://oeis.org/A137644), R. J. Mathar proposed a five-term recurrence for

$$
a_n=\sum_{k=0}^n \binom{n+k}{k}\binom{n+k}{n-k}.
$$

An explicit polynomial of degree five in $k$ turns the linear combination of the five rows into a first difference. The Lean proof starts from the factorial definition of each binomial coefficient and includes both boundary terms.

## Permutations by cycle structure

[A403164](https://oeis.org/A403164) counts permutations avoiding an increasing subsequence of length three whose cycles are increasing when written from their least elements. The written argument splits the generating function into three parts by the number of 3-cycles. For example, the 1,947 permutations of length 12 split into 924 with none, 844 with one and 179 with two.

**Scope of the Lean check.** Lean verifies the cycle restrictions and the final polynomial identity given the three class formulas. The path bijection and the derivation of those formulas are presented in the [written proof](A403164.md).

## Counting reduced forms

Write $Z(D)$ for the number of integer triples $(A,B,C)$ with $A,C>0$, $B>A+C$ and $B^2-4AC=D$. For integers $1\le c\le m$, the divisor-counting function $\tau$ gives

$$
2Z(m^2+4c)=\sum_{t=0}^{m}\tau\bigl(t(m-t)+c\bigr).
$$

The involution $(t,h,d)\mapsto(m-t,d,h)$ on ordered factorizations $hd=t(m-t)+c$ pairs a qualifying triple with a nonqualifying one. The choices $c=1$ and $c=m$ yield the formulas proposed by Ridouane Oudra in [OEIS A257008](https://oeis.org/A257008) and [A257007](https://oeis.org/A257007), respectively. The second formula starts at $n=3$. See [A257003](https://oeis.org/A257003) for the definition and parametrization.

## A fourth-power bound

For $f_n(z)=1+z+\cdots+z^n$, let $D_n$ be the left side minus the right side of the [two-variable inequality](https://math.stackexchange.com/a/4871725). For $x,y>0$ and $n\ge 2$ the proof gives

$$
2(x+y)D_n\ge (x-y)^4.
$$

The result treats equal coefficients. The more general statement for nonincreasing positive coefficients [has a counterexample](https://math.stackexchange.com/a/5145473).

## Reproduce the checks

With [Lean 4.28.0](https://github.com/leanprover/lean4/releases/tag/v4.28.0) or [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lean -DwarningAsError=true A137644.lean
lean -DwarningAsError=true A403164.lean
lean -DwarningAsError=true Zagier.lean
lean -DwarningAsError=true Geometric.lean
```

The [verification log](Verification.txt) includes source hashes, exit codes and the output of `#print axioms`. The listed results use only `propext`, `Classical.choice` and `Quot.sound`. No Mathlib installation is required.

For a separate finite check, run `python Check403164.py` with Python 3.10 or later. It compares enumeration by cycle count through length 13 and compares the three class series with the proposed expression through degree 41.

These AI-assisted proofs were developed with OpenAI Codex. The Lean checks establish the formal statements. Historical priority and peer review remain separate questions. This repository makes no claim of first discovery.
