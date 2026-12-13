# Lean proofs in number theory and inequalities

本仓库收录用 Lean 4.28.0 标准库验证的数学证明。每份源码都能单独运行，附有中文推导、原题链接和验证记录。

| Result | Proof notes · 中文 | Lean source | Main declarations |
|---|---|---|---|
| Zagier-reduced forms of discriminant $n^2+4$ and $n^2-4$ | [为什么刚好除以二？](Proof.md) | [Zagier.lean](Zagier.lean) | `Zagier.count_reduced`, `Zagier.A257008`, `Zagier.A257007` |
| A polynomial inequality for geometric sums | [等系数情形与四次因子](Geometric.md) | [Geometric.lean](Geometric.lean) | `Geometric.equal_coefficients`, `Geometric.sharp_bound`, `Geometric.equality_iff` |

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
lean -DwarningAsError=true Zagier.lean
lean -DwarningAsError=true Geometric.lean
```

The [verification log](Verification.txt) includes source hashes, exit codes and the output of `#print axioms`. The listed results use only `propext`, `Classical.choice` and `Quot.sound`. No Mathlib installation is required.

These AI-assisted proofs were developed with OpenAI Codex. The Lean checks establish the formal statements. Historical priority and peer review remain separate questions. This repository makes no claim of first discovery.

