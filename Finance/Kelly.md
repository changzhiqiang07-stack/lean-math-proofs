# How much can waiting to rebalance help?

**中文摘要**　每期收益相互独立且同分布时，允许重新选择最优权重，持有 $n+1$ 期再调仓的每期预期对数增长率仍不会超过持有 $n$ 期的最优值。只要有一对相邻期限打平，就存在单独持有便在所有期限都最优的资产。反过来也成立。文中给出一个量化下界。

当不同日期有相关性时，排序可以翻转。我们给出由相对熵控制的上界。一个只有现金和两只风险资产的市场，在所有期限上同时达到这个上界。另见[固定市场的马尔可夫例子](Markov.md)。本文比较固定权重、无费用、无杠杆的理论模型，不比较能看着历史信号择时的策略。

> **Proposed proof · partial formalization.** The information-theoretic argument and its financial interpretation are written proofs. [Kelly.lean](Kelly.lean) checks summation, decomposition and inequalities assuming the indicated inputs. [CheckKelly.py](CheckKelly.py) compares two explicit markets. No empirical or priority claim is made.

## 1. Context and result

[Hsieh, Barmish and Gubner, *At What Frequency Should the Kelly Bettor Bet?*](https://arxiv.org/abs/1801.06737v2) formulated two conjectures about one risky position plus cash. [Left to Solve](https://lefttosolve.com/p/arxiv-1801.06737) records a [Lean solution credited to @ricnov](https://github.com/lefttosolve2/open-math-agents/pull/16417). See also [He, *Two-period equality characterizes frequency-independence in Kelly betting*](https://doi.org/10.5281/zenodo.24767013) for the single-risky-asset equality question. We make no claim to have first resolved those conjectures.

[Hsieh, *On Asymptotic Log-Optimal Buy-and-Hold Strategy*](https://arxiv.org/html/2103.04898v1), Conjecture 4.1, asks for the comparison against one-period rebalancing with many assets. We treat adjacent horizons, characterize a single equality, quantify the gap and study what changes under dependence. The one-period comparison by itself also follows by conditioning period by period on the weights that have drifted since the last rebalance.

Let $X_t=(R_{t1},\ldots,R_{tm})$ be the vector of nonnegative gross returns. Same-date dependence is unrestricted. There are finitely many assets. The investor chooses nonnegative initial fractions $w_i$ summing to one and holds each position through the block, including reinvestment within the same asset. Write

$$
U_{ki}=\prod_{t=1}^k R_{ti},\qquad
W_k(w)=\sum_i w_i U_{ki},\qquad
V_k=\max_w \mathbb E\log W_k(w),\qquad g_k=V_k/k .
$$

Use natural logs with $\log 0=-\infty$. We suppress the star in the notation for the optimum. Assume $\mathbb E\log^+(\max_i R_{1i})<\infty$ and some asset $j$ has $\mathbb E|\log R_{1j}|<\infty$, as would cash. All processes below have identical one-date marginals. The positive part of each log payoff is dominated by a sum of integrable one-period bounds. Reverse Fatou gives upper semicontinuity on the compact simplex. The safe benchmark gives a finite lower bound, so a maximizer exists and its wealth is positive almost surely. We compare expected log growth per period at fixed horizons. We do not allow trading based on past observations or charge transaction costs.

**Theorem 1.** If the vectors are independent and identically distributed across dates, $g_n\ge g_{n+1}$ for every $n\ge1$. The following statements are equivalent.

1. One adjacent comparison is an equality.
2. There is an asset $j$ with $R_{1j}>0$ almost surely and $\mathbb E[R_{1i}/R_{1j}]\le1$ for every asset $i$.
3. A single pure holding is optimal for every horizon.

Without such a dominant asset every adjacent comparison is strict. The ratio criterion also appears in [Hsieh's work on dominant assets](https://arxiv.org/abs/2004.12099). Section 4 gives a quantitative version. Section 5 shows that under dependence an increase can be as large as the information bound allows.

## 2. A retrospective label and an exact identity

For a path of length $k$, let $J$ be an auxiliary random asset label selected with any conditional probabilities $q_i(X^k)$, and let $p_i=\mathbb E q_i$. Here $X^k=(X_1,\ldots,X_k)$. For a portfolio $w$ write $\pi_{ki}(w)=w_iU_{ki}/W_k(w)$ for its terminal wealth shares where wealth is positive. Let $D$ be relative entropy and $I$ mutual information, measured in nats.

For weights $p$ and any label that chooses only assets with positive block returns almost surely, expanding the logarithm in the relative entropy gives

$$
\mathbb E\log W_k(p)=
\mathbb E\log U_{kJ}-I(J;X^k)
+\mathbb E D(q\Vert\pi_k(p)).
$$

We only apply this identity when the selected log returns are integrable. In that case the left side is integrable since $W_k(p)\ge p_J U_{kJ}$ almost surely. Use the convention that zero masses contribute zero.

Fix $N=n+1$ and a maximizing $w$ at horizon $N$. Draw $J$ with probabilities $\pi_N(w)$ after seeing the path. This is a proof device, never a trading rule. On each path,

$$
\sum_i\pi_{Ni}(w)\log U_{Ni}
=\log W_N(w)+D(\pi_N(w)\Vert w).
$$

The divergence is bounded by $\log(1/\min_{i:w_i>0}w_i)$. Positive log parts are integrably bounded, giving integrability of the selected block log and then of each selected date's log. In particular the label never selects a wiped-out position. With $p$ its marginal, averaging the last display gives

$$
V_N=\mathbb E\log U_{NJ}-I(J;X^N)-D(p\Vert w).
$$

The preceding identity for weights $p$ gives at least $\mathbb E\log U_{NJ}-I(J;X^N)$. Optimality forces $p=w$.

For now assume exchangeability of the $N$ return vectors. The label is invariant under permuting dates, so $\mathbb E\log R_{tJ}=b$ is constant. Use the projected probabilities $q_i^{(n)}=\Pr(J=i\mid X^n)$ on the first $n$ dates. Define

$$
a_k=I(J;X_k\mid X^{k-1}),\qquad
s_n=V_n-\mathbb E\log W_n(w)
+\mathbb E D(q^{(n)}\Vert\pi_n(w))\ge0.
$$

The two terms in $s_n$ measure the cost of reusing the longer block's weights and the mismatch in conditional labels. The preceding identities and the chain rule give

$$
V_N=Nb-\sum_{k=1}^{N}a_k,\qquad
V_n=nb-\sum_{k=1}^{n}a_k+s_n .
$$

Subtracting after scaling yields the exact identity

$$
nN(g_n-g_N)=N s_n+\sum_{k=1}^{n}k(a_{k+1}-a_k). \tag{1}
$$

## 3. Strictness under independence

With independent dates,

$$
a_{k+1}-a_k= I(X_{k+1};X_k\mid J,X^{k-1})\ge0 .
$$

Indeed expand $I(X_{k+1};J,X_k\mid X^{k-1})$ in the two orders. The dependence term without conditioning on $J$ vanishes by independence, and swapping dates $k,k+1$ gives the required $a_k$. All these quantities are finite because $J$ has finite entropy and the dates are independent. This proves the inequality by (1).

Equality forces $I(X_2;X_1\mid J)=0$. Fix a measurable set $A$ in the one-date state space. Put $p_i(A)=\Pr(X_1\in A\mid J=i)$ on the active labels and $p(A)=\Pr(X_1\in A)$. Conditional exchangeability and conditional independence of this pair give

$$
\sum_i w_i p_i(A)^2
=\Pr(X_1\in A, X_2\in A)=p(A)^2.
$$

The weighted variance is zero. Thus $J$ and $X_1$ are independent. This conclusion only concerns a single date. It is enough because

$$
g_N=b-I(J;X^N)/N
\le\sum_i w_i\mathbb E\log R_{1i}
\le \max_i\mathbb E\log R_{1i}\le g_N .
$$

The sum is over active labels. A pure holding $j$ therefore attains $V_N$, with finite expected log. For $Z=U_{Ni}/U_{Nj}$, moving a fraction $t$ of this holding to $i$ gives $\mathbb E[\log(1+t(Z-1))/t]\le0$. As $t\downarrow0$ the integrand increases to $Z-1$ by concavity, and for $0<t\le1/2$ it is bounded below by $-2$. Monotone convergence and independence imply

$$
1\ge\mathbb E Z=\left(\mathbb E[R_{1i}/R_{1j}]\right)^N .
$$

Conversely the ratio condition implies integrability of the negative log of the dominant asset by comparison with the benchmark, using $\log^+ z\le z$ for $z\ge0$. For any weights and any horizon, independence gives $\mathbb E[W_k(w)/U_{kj}]\le1$. Jensen proves optimality of $j$. This proves Theorem 1.

## 4. Size of the gap

Still under independence, (1) implies $nN(g_n-g_N)\ge I(X_2;X_1\mid J)$. For an event $A$ as above set

$$
\Delta_i=\Pr(X_1\in A,X_2\in A\mid J=i)-p_i(A)^2,\qquad
V(A)=\sum_i w_i(p_i(A)-p(A))^2 .
$$

Conditional on label $i$, the two-by-two table of indicator pairs differs from its product table by $\Delta_i,-\Delta_i,-\Delta_i,\Delta_i$. Its total variation distance is $2|\Delta_i|$. Data processing and Pinsker's inequality in natural logs give conditional relative entropy at least $8\Delta_i^2$. Since $\sum_i w_i\Delta_i=-V(A)$ by independence of the two dates, Jensen gives

$$
nN(g_n-g_N)\ge 8\left(\sup_A V(A)\right)^2.
$$

For a bound in portfolio terms suppose additionally that each log return lies in an interval of length at most $L>0$, with possibly different intervals. Write $r\ge2$ for the number of active labels, $B=\max_i\mathbb E\log R_{1i}$, $V=\sup_A V(A)$ and $d_i=\sup_A|p_i(A)-p(A)|$. Then

$$
0\le g_N-B\le L\sum_i w_i d_i\le L\sqrt{(r-1)V}.
$$

For the middle bound use $g_N\le b$, compare the conditional and original expectations of each active log return, and use its oscillation times total variation. For the last bound, the weighted deviations sum to zero. Cauchy–Schwarz on all labels except $i$ gives $w_i d_i^2\le(1-w_i)V$. Sum $\sqrt{w_i}\sqrt{1-w_i}$ and apply Cauchy–Schwarz again. Therefore

$$
g_n-g_{n+1}\ge
\frac{8(g_{n+1}-B)^4}{n(n+1)L^4(r-1)^2}.
$$

One may replace $r$ by the total number of assets if it is at least two. For a pure optimum the excess over $B$ is zero. The bound need not be sharp.

## 5. A sharp dependence correction, attained at every horizon

For an exchangeable block on a finite state space, write

$$
d_k=I(X_{k+1};X_k\mid X^{k-1}),\qquad
c_k=I(X_{k+1};X_k\mid J,X^{k-1}).
$$

The chain rule now gives $a_{k+1}-a_k=c_k-d_k$. Hence

$$
g_{n+1}-g_n\le\frac{1}{n(n+1)}\sum_{k=1}^n k d_k . \tag{2}
$$

More generally, without exchangeability let $P_k$ be the joint law of the $k$ dates, each with the same marginal $\mu$, and put $Q_k=\mu^{\otimes k}$. Then

$$
g_k-g_1\le D(P_k\Vert Q_k)/k. \tag{3}
$$

To see this, let $M(X_t)$ be the single-period optimal wealth factor. By a one-sided variation as in Section 3, $\mathbb E_\mu[R_i/M]\le1$. Independence under $Q_k$ implies $\mathbb E_{Q_k}[W_k(w)/\prod_t M(X_t)]\le1$. Divide this ratio by the likelihood $P_k/Q_k$ on the support of $P_k$ and apply Jensen under $P_k$. This proves (3). The same proof works for general laws with finite relative entropy, using the Radon–Nikodym derivative. For exchangeable finite-valued observations, the change in $D(P_k\Vert Q_k)/k$ from horizon $n$ to $N$ equals the right side of (2). Indeed, the chain rule writes $D(P_k\Vert Q_k)$ as the sum of $I(X_t;X^{t-1})$, whose consecutive increments are $d_t$ by exchangeability. Apply the same summation as in (1).

**Simultaneous attainment.** Pick a hidden fair sign $H$ once. Given $H$, independent signs $S_t$ agree with $H$ with probability $3/4$. Each sign is marginally fair. Use cash and two risky assets with gross returns

$$
1,\qquad c(1+S_t/2),\qquad c(1-S_t/2),\qquad c=6/5 .
$$

The signs can be recovered from the return vectors. Each risky asset has mean $c$. The equal split between them gives deterministic single-period wealth $c$ and is optimal by Jensen. With this same initial split and no intermediate trading,

$$
W_k=\frac{c^k}{2}\left(\prod_{t=1}^k(1+S_t/2)+\prod_{t=1}^k(1-S_t/2)\right)
=c^k\frac{P_k}{Q_k}.
$$

The two products are the likelihood ratios for the two hidden signs against independent fair signs. This attains (3) for every $k$, hence also (2). Because $d_1>0$ and every $d_k\ge0$, the sequence $g_k$ is strictly increasing.

Now remove the hidden sign and draw independent fair signs instead. Every single-date payoff and marginal probability stays fixed. Neither risky asset dominates the other, since the expected ratio in either direction is $(3+1/3)/2>1$. Cash fails the test because $c>1$. Theorem 1 gives strict decrease at every step. For this market the equal split is still optimal at every horizon. By sign symmetry and concavity we can first average the two risky weights. The pure equal split then dominates cash pathwise since its terminal wealth is at least $(c\sqrt{3}/2)^k>1$ by the arithmetic–geometric mean inequality.

The two economies therefore give opposite strict orderings **at every adjacent horizon** with the same one-period distribution. They are stylized examples. A fixed, unobserved regime can also make successive blocks dependent. Our criterion compares unconditional expected log growth using fixed weights, with no learning across blocks.

### A version with an equivalent martingale measure

The constant $c$ above makes the equal split outperform cash for sure in a single period. The ordering reversal also survives when there is no such sure gain. Replace $c$ on each date by a common multiplier $C_t$ taking $4/5$ and $12/5$ with equal probabilities, independent across dates and independent of all signs. The pair of risky returns reveals both $C_t$ and $S_t$. The single-period equal split $M=C_t$ remains optimal because each risky asset has expected ratio to it equal to one, and cash has ratio expectation $5/6$. The one-sided inequalities suffice by Jensen. For the hidden sign model the split's block wealth is still $\prod_t C_t$ times the likelihood ratio. The common multipliers cancel from the likelihood and add nothing to the dependence terms in (2). Both bounds remain exact. The independent model still has no dominant asset, giving strict decrease.

On any finite horizon all sign and multiplier paths have positive probability under both models. Under a new law, take fair independent signs. Independently, draw the multipliers on each date with probability $1/8$ of the high value, independently across dates. Under this equivalent law, conditional on the observed past, each discounted gross return has mean one. Thus even allowing ordinary self-financing trading in this finite market, there is no arbitrage. The frequency comparisons themselves continue to use the original fixed-weight admissible set and the original probabilities.

## Reproduction and references

[CheckKelly.py](CheckKelly.py) constructs all sign paths through length ten with rational probabilities. It checks the portfolio first-order inequalities and density identities exactly, and compares numerical log values to both sides of (2) and (3). It also checks the common-multiplier variant through length five and tests [the Markov examples](Markov.md). The finite paths do not establish the general theorem.

[Kelly.lean](Kelly.lean) checks the algebra of (1), the curvature split in (2) and the first-increment lower bound given monotonic increments and nonnegative slack. The information identities, maximization argument, equality case, quantitative bound and attainment examples above remain written proofs. [Markov.lean](Markov.lean) checks separate algebraic certificates for the two-period examples.

Standard information facts used here are the chain rule, nonnegativity of relative entropy, data processing and Pinsker's inequality. See Yury Polyanskiy and Yihong Wu, [*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf). The asset label above represents terminal wealth shares, with no information supplied to the investor.
