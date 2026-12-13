# One stationary point per strict SVI wing

**期权定价 · SVI 波动率微笑**　检验一条 SVI 曲线是否存在蝶式套利时，需要在左右两翼分别找一个函数的上确界。对于斜率绝对值小于 2 的翼，本文证明该函数先严格上升再严格下降，唯一的驻点就是全局最大点。对于斜率绝对值恰为 2 的翼，函数向外严格递增，在无穷远才趋近上确界。计算时，前一种只需用二分法找一个根，后一种可以直接代公式。

> **Proposed proof · partial formalization.** This note studies a deterministic condition for a single implied total variance smile. It makes no claim of historical priority, peer review or empirical performance. [Wings.lean](Wings.lean) checks algebraic steps, and [CheckWings.py](CheckWings.py) gives reproducible examples. The calculus and the connection with option prices are written arguments.

## What is being optimized?

We use the normalization of Martini and Mingone, [*No arbitrage SVI*](https://arxiv.org/html/2005.03340v2), Sections 5 and 6. Their Section 6.2.1 conjectures a single maximum on each side of zero, in the reciprocal coordinate $1/l$. The distinction between strict and saturated slopes matters. In cases (B2) through (B4), positivity of $G_1$ at finite points does not give a positive limit on a saturated wing. The statement below treats each wing separately.

The same authors' [*Explicit no arbitrage domain for sub-SVIs via reparametrization*](https://arxiv.org/html/2106.02418v1), Sections 4–6, already treat the extremal decorrelated case $b=2,\rho=0$, the symmetric case and SSVI. Their SSVI argument includes a numerical sign check in Appendix A. They also discuss an endpoint minimum of a reciprocal objective. Our aim is a common analytic proof for all the parameters below, with independent choices of skew and location subject to feasibility. We do not treat the vanishing families $|\rho|=1$.

Let $k$ be log-forward moneyness, $l=k/\sigma-\mu$, and write total variance as $\sigma N(l)$, with

$$
r=\sqrt{1+l^2},\qquad N=\alpha+b(\rho l+r),\qquad
 b>0,\quad |\rho|<1,\quad \alpha>-b\sqrt{1-\rho^2},\quad
 b(1\pm\rho)\le 2,\quad \sigma>0.
$$

Primes denote derivatives in $l$. Assume the paper's open Fukasawa interval condition on $\mu$. Specifically we use

$$
1-\frac{(l+\mu)N'}{2N}\pm\frac{N'}4>0
$$

at every finite $l$, and, on a saturated right or left wing, $\alpha>2\mu$ or $\alpha>-2\mu$, respectively. The latter conditions are stated explicitly because a strict inequality at finite points alone need not be strict in the limit.

The Durrleman expression for the sign of call convexity is $G=G_1+G_2/(2\sigma)$, where

$$
G_1=\left(1-\frac{(l+\mu)N'}{2N}\right)^2-\frac{(N')^2}{16},
\qquad G_2=N''-\frac{(N')^2}{2N}.
$$

Since $G_1>0$, the least $\sigma$ making $G\ge0$ everywhere is the larger of the two wing suprema of $f=-G_2/(2G_1)$ on $G_2<0$. This concerns the convexity test. A requirement such as vanishing call price at infinite strike must be considered separately.

**Theorem.** On the right wing, traveling from the positive zero of $G_2$ toward $+\infty$,

* if $b(1+\rho)<2$, then $f$ strictly increases to its unique stationary point, a nondegenerate maximum, then strictly decreases to zero,
* if $b(1+\rho)=2$, then $f$ strictly increases to $2/(\alpha-2\mu)$ and never attains this value.

For the left wing travel toward $-\infty$ and replace $(\rho,\mu)$ by $(-\rho,-\mu)$. In particular, $b=2$ and $\rho=\mu=0$ with any $\alpha>0$ give two saturated wings. The threshold is $2/\alpha$ even though there is no finite maximizer on either wing.

## 1. A geometric inequality

It suffices to prove the right-hand statement. Write

$$
a=l/r,\quad D=1-a^2,\quad d=a+\rho,\quad T=1+a\rho,\quad
B=N/(br)=T+(\alpha/b)\sqrt D .
$$

Here $N'=bd$, $N''=b/r^3$, $0<T<2$, and $T^2-d^2=D(1-\rho^2)>0$. For $d\ne0$ define

$$
w=\frac{2NN''}{(N')^2}=\frac{2BD}{d^2},\qquad
g=1-w,\qquad z=\frac{lN}{r^2 N'}=\frac{aB}{d},\qquad
p=2z-g=\frac{2BT}{d^2}-1.
$$

We have $p>0$. In fact, if $p<1$ then $B<d^2/T<T$, so the lower bound on $\alpha$ gives $(T-B)^2<T^2-d^2$. Thus $pd^2>B^2$ and $2p>wB$. If $p\ge1$ then $B=(1+p)d^2/(2T)<(1+p)T/2<1+p\le2p$. Consequently

$$
2p>wB\qquad\text{whenever }0<w<1.
\tag{1}
$$

At $l=0$ or $l>0$ with $d<0$, one has $z\le0$ when defined, hence $g=2z-p<0$. At $d=0$ one has $G_2=N''>0$ directly. Therefore any right-wing point with $G_2\le0$ has $l>0,d>0$.

On $d>0$ denote differentiation in $\log N$ by a dot, so $\dot u=(N/N')u'$. Differentiation gives $\dot w=w(g-3z)$. At a positive zero of $G_2$ we have $w=1$ and $\dot w=-3z<0$. Since $G_2(0)>0$ and $w\to0$ at $+\infty$, there is exactly one such zero. Indeed every crossing of $w=1$ on this interval is strictly downward. Beyond it $0<w<1$, $g>0$, and $\dot g=w(3z-g)>0$.

## 2. The derivative test

All subsequent calculations are on the open right wing $G_2<0$. Introduce four dimensionless quantities

$$
x=\frac4{N'}-\frac{2(l+\mu)}N,\qquad j=\frac{2g}{N'},\qquad
q=\frac{\dot g}{g},\qquad h=x^{-2}.
$$

The Fukasawa inequalities give $x>1$, so $0<h<1$. Since $\dot{(N')}/N'=w/2$,

$$
\dot x=j-x,\qquad \dot j=j(q-w/2),\qquad
q=\frac{w(3z-g)}{g}=\frac w2+\lambda,\qquad
\lambda=\frac{3wp}{2g}>0.
\tag{2}
$$

Writing $G_1=(N')^2(x^2-1)/16$ gives

$$
f=\frac{4g}{N(x^2-1)},\quad
\frac{\dot f}{f}=-\frac{xH}{x^2-1},\qquad
H=2j-(1+q)x-\frac{1-q}{x}.
\tag{3}
$$

The key fact is that every zero of $H$ is a strict upward crossing. To see this we first compute the derivatives of $z$ and $p$. Use $N^2/(r^4(N')^2)=wB/2$ and $p=2z-g$ to obtain

$$
\dot z=z(1-w/2)-z^2+wB/2,\qquad
\dot p=g^2/2-wp-p^2/2+wB .
$$

From $\dot w=-gq$ and (2),

$$
\dot q=-gq/2+\frac{3w}{2g}\dot p-\frac{3pq}{2g}.
$$

Substitution and collecting the powers of $\lambda$ give a positive remainder

$$
\begin{aligned}
C&=2q-\frac{w(1+q)}2-\dot q\\
&=\frac{w^2}4+\lambda+\frac{4-w}{3w}\lambda^2
 +\frac{3w}{2g}(2p-wB)>0 .
\end{aligned}
\tag{4}
$$

Every term has the indicated sign by (1) and (2). Now **at any zero** of $H$ we have $2j/x=1+q+(1-q)h$ and $\dot x/x=(q-1)(1-h)/2$. Differentiating the expression for $H$ in (3) before making these substitutions yields

$$
\begin{aligned}
\frac{\dot H}{x}
&=\bigl[1+q+(1-q)h\bigr]\, (q-w/2)-(1-h)\dot q\\
&\quad -\bigl[1+q-(1-q)h\bigr]\, (q-1)(1-h)/2\\
&=(1-h)\left[C+\frac{(1-h)(1-q)^2}2\right]+h(2q-w)>0 .
\end{aligned}
\tag{5}
$$

All roots are therefore isolated with a negative sign immediately to their left and a positive sign immediately to their right. There can be at most one. Otherwise, after the first chosen root the next zero in the compact interval up to a second chosen root would have to be approached with positive sign from the left.

## 3. Existence and the wing endpoint

For a strict right slope $s=b(1+\rho)<2$, $f$ tends to zero at both ends of the wing. Indeed $G_2$ vanishes at its finite endpoint, while $G_2\to0$ and $G_1\to(4-s^2)/16>0$ at infinity. Since $f$ is positive inside, it attains an interior maximum. By (3) and (5) the stationary point is unique, the derivative switches from positive to negative, and the second derivative there is strictly negative. The change from $\log N$ back to $l$ preserves that last sign at a stationary point.

For a saturated right slope $s=2$, (2) implies that $j$ strictly increases to 1. Thus $j<1$ and

$$
H=2(j-1)-\frac{(x-1)^2}{x}-q(x-1/x)<0.
$$

So $f$ strictly increases. Put $L=2N/N'-l-N/2$. Then $x=1+2(L-\mu)/N$ and

$$
f=\frac{g}{L-\mu}\frac{N}{N+L-\mu}.
$$

Here $N=2l+\alpha+O(1/l)$ and $N'=2+O(1/l^2)$, whence $L\to\alpha/2$. This proves the asserted limit. If one allowed $\mu=\alpha/2$ while maintaining positivity at finite points, the same expression would instead tend to infinity. Reflection in $l$ proves the left-wing formula.

## 4. Computation and scope

For a strict wing, a bracket for $H$ can be found by approaching the finite endpoint from inside and doubling the outer $l$ until the signs differ. On the left, first reflect the parameters. The sign change in (5) allows bisection even when the smile is highly skewed. For a saturated wing use the limit directly. The proof does not require a grid search. Near saturation, implementations need enough precision to resolve small differences in the slope and the Fukasawa factors.

Here are bounds from [CheckWings.py](CheckWings.py). Each row sets $\alpha=1$ and takes the larger wing threshold. The first three rows enclose the answer between two rational numbers. The last two use the exact endpoint value, with the other wing also checked.

| Shape | $b$ | $\rho$ | $\mu$ | Least $\sigma$ |
|---|---:|---:|---:|---:|
| Symmetric | 1 | 0 | 0 | $[0.12030771,0.12030772]$ |
| Skewed | $1/2$ | $-3/10$ | $1/10$ | $[0.05851066,0.05851067]$ |
| Near saturation | $1.333332$ | $1/2$ | $1/5$ | $[3.31074548,3.31074549]$ |
| Right saturated | $4/3$ | $1/2$ | $1/5$ | $10/3$ |
| Both saturated | 2 | 0 | $1/5$ | $10/3$ |

These examples satisfy $\alpha>2|\mu|$, which suffices because $N-(l+\mu)N'=\alpha+b/r-\mu N'>0$ and $|N'|\le2$. The script uses rational arithmetic with a rational parametrization of $r^2-l^2=1$. It checks the sign certificates and brackets the stationary points in explicit examples, including a strict wing very close to saturation. [Wings.lean](Wings.lean) verifies algebraic identities and sign implications in the derivative test. The differentiations, limiting arguments, general existence and uniqueness in real analysis, and SVI price interpretation remain written proofs.
