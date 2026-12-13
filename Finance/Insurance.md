# One pays for all with heterogeneous Pareto losses

**保险风险分摊**　假设几家投保人的损失相互独立，由当期损失最大的一家支付全部损失，其他人付零。不同投保人的损失规模可以不同。在下述极重尾模型中，每加一名成员，老成员支付额超过任意固定非负门槛的概率都严格下降。恰好被选中付款的人仍要多付，结果比较的是事前的概率分布。模型中的平均损失为无穷大。结论不涉及真实保单的可行性、偿付能力或任何具体投资选择。

> **Proposed proof · partial formalization.** This note treats Conjecture 1 in Section 6.4 of Seva Shneer, [*One pays for all: mutually beneficial risk sharing for infinite-mean losses*](https://arxiv.org/abs/2612.09081v1), 5 December 2026. [The preprint](https://arxiv.org/html/2612.09081v1) already proves the two-person common-index case for arbitrary scales (Corollary 1), and the case of equally scaled fellow agents (Theorem 4). Its Remark 5 gives the two-index integral and reports numerical evidence. The new argument here is a reduction from arbitrary pools to pairs and an analytic estimate for that integral. The proof has not been peer reviewed. No claim of priority is made.

## Statement

Let a finite family of independent losses have survival functions

$$
\Pr(X_i>x)=\min\{1,(c_i/x)^{a_i}\},\qquad x>0,\qquad c_i>0,\quad 0<a_i\le 1/2.
$$

For a pool $A$ containing $j$, let $Y_j(A)$ be the sum of the losses in $A$ when $X_j$ is the largest, and zero otherwise. Ties have probability zero. For every nonempty $A\subsetneq B$ and $j\in A$ we claim

$$
\Pr(Y_j(B)>x)<\Pr(Y_j(A)>x)\qquad (0\le x<\infty).
$$

The two probabilities are one at negative levels. Take $A=\{j\}$ and a common exponent to obtain Conjecture 1 for at least two members. A one-person pool gives equality by definition. Our comparison permits distinct exponents and nested pools.

## The reduction to pairs

First let the independent losses be arbitrary nonnegative, atomless random variables. Fix an incumbent $j$ with loss $X$ and survival function $f(t)=\Pr(X>t)$. Suppose a prospective entrant with independent loss $Z$ satisfies

$$
\Pr(X>Z,\ X+Z>r)\le f(r) \qquad(r\ge0).
\tag{1}
$$

Condition on all old losses except $X$. Write $S$ for their sum and $M$ for their maximum, both zero if there are none. For a level $x\ge0$ write $r=x-S$. The old conditional probability of a payment above $x$ is

$$
f(\max\{M,r\}).
$$

The new conditional probability is

$$
\mathbb E_Z\left[f(\max\{M,Z,r-Z\})\right].
$$

These identities use mutual independence. The laws of $X,Z$ are unchanged when conditioning on the old fellow agents, and $X$ must both win and make the sum exceed $x$.

* If $M\ge r$, the new threshold is at least $M$. The new probability is at most $f(M)$, including when $r\le0$.
* If $M<r$, dropping the threshold $M$ gives an upper bound of $\Pr(X>Z,\ X+Z>r)$. Now $r>0$, so (1) bounds this by $f(r)$.

Averaging proves the comparison for one entrant. Iterating proves it for any finite sequence of entrants satisfying (1) with the incumbent. No pair condition among the old fellow agents is needed. Conversely, comparison for all nested pools includes each singleton and its two-person enlargement. Thus the directed pair tests characterize the entire nested-pool property.

If the incumbent has a positive survival probability at every finite level, the entrant has unbounded support, and (1) is strict for every positive $r$, both cases give strict improvement. In the first case, for fixed finite $M$ there is a $z_0>M$ with $f(z_0)<f(M)$. The entrant exceeds $z_0$ with positive probability. In the second case use strictness in (1).

**Short proof of the original conjecture.** For a common Pareto exponent at most $1/2$, Corollary 1 of the preprint gives (1) for arbitrary positive scales. The preceding reduction already gives the required weak stochastic order. The next calculation proves strictness and the heterogeneous extension independently.

## The two-index calculation

Write $a,b>0$ for the exponents of $X,Z$ and $d,e>0$ for their scales. For $0\le x<d$, the old tail is one, and $\Pr(Z>X)>0$. For $d\le x<e$, a payment by the incumbent requires $X>Z>x$ almost surely on the payment event, and $\Pr(Z>X>x)>0$. Both cases give strict improvement.

Take $x\ge\max\{d,e\}$ and put $p=\Pr(X>x)$ and $q=\Pr(Z>x)$. Compare payment before and after adding $Z$. The probability removed from the old upper tail is

$$
L=\Pr(X>x,\ Z>X)
=\int_x^\infty a d^a t^{-a-1}(e/t)^b\,dt
=pq\,\frac{a}{a+b}.
$$

The probability added is $G=\Pr(X\le x,\ X>Z,\ X+Z>x)$. This requires $x/2<X\le x$. Conditional on $X=xu$, the entrant must fall between $x(1-u)$ and $xu$. Thus

$$
\frac{G}{apq}=
\int_{\max\{1/2,d/x\}}^1
u^{-a-1}
\left[\min\{q^{-1},(1-u)^{-b}\}-\min\{q^{-1},u^{-b}\}\right]du.
$$

Since the first uncapped argument is larger, capping both can only reduce their difference. The upper bound after removing the caps and extending the interval is strict at finite $x$ whenever the bound is finite. Indeed near $u=1$ the first argument exceeds both the cap and the second argument. With $t=(1-u)/u$, the bound becomes

$$
\begin{aligned}
J(a,b)&=\int_{1/2}^1 u^{-a-1}\left[(1-u)^{-b}-u^{-b}\right]du\\
&=\int_0^1 (t^{-b}-1)(1+t)^{a+b-1}\,dt .
\end{aligned}
$$

For $0<a,b\le1/2$ the exponent $a+b-1$ is nonpositive. Consequently

$$
\frac{G}{apq}<J(a,b)\le\int_0^1(t^{-b}-1)\,dt
=\frac{b}{1-b}\le1\le\frac{1}{a+b}=\frac{L}{apq}.
$$

Hence $G<L$. This proves the strict pair test even at $a=b=1/2$, and completes the proof for every finite pool.

## Beyond the common cutoff

For any positive $a,b$, the exact integral for $G/(apq)$ tends increasingly to $J(a,b)$ as $x\to\infty$. The lower endpoint falls to $1/2$, and raising the common cap increases the nonnegative difference. Apply monotone convergence, allowing infinity. Thus the necessary and sufficient directed condition for the incumbent to benefit at every level is

$$
J(a,b)\le\frac{1}{a+b}.
$$

This reformulates the criterion in Remark 5. A simple sufficient condition is $a+b\le1$ and $b(a+b)\le1-b$ with $b<1$. It follows from the same integral estimate. For example, exponents $3/5$ and $1/20$ satisfy this test in both directions because $(3/5)(13/20)=39/100<2/5$. A pool can include one loss with exponent $3/5$ and any finite number with exponent $1/20$, with arbitrary scales.

The uniform common-index cutoff cannot be raised. If $a=b>1/2$ and $b<1$, then $J(a,b)>b/(1-b)>1>1/(a+b)$. If $b\ge1$, the integral diverges at zero. Equal indices above the cutoff therefore fail already for a pair at sufficiently high levels.

For a second proof using areas, exact two-agent formulas and an extension allowing common factors, see [Mixtures.md](Mixtures.md).

## Formal scope

[Insurance.lean](Insurance.lean) checks the one-step threshold comparison, finite induction, monotonicity under pool enlargement and the cleared exponent inequality in Lean 4.28.0 with Std. The ordered pair test is an explicit hypothesis of the reduction. In Lean it is stated for every real remainder. For $r<0$ it follows from $f(r)=1$ and the bound of one on the integrand. Start the recursion at $M=0$ and $r=x$. The file treats each independent average as a monotone operator preserving constants in $[0,1]$. One realization is upper expectation after clipping into $[0,1]$, which equals ordinary expectation on the bounded measurable integrands used here. Independence and iterated integration identify the recursively defined operator with the incumbent's payment tail. Those probabilistic identifications, strictness, the Pareto density integrals and limiting arguments are written proofs.

Run `lean -DwarningAsError=true Insurance.lean` in this directory. The five named theorem checks use only Lean's standard logical axioms.
