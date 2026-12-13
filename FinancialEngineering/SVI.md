# A quantitative gap for the SVI Fukasawa threshold

**金融工程 · 隐含波动率曲线的快速排错。** 用 SVI 拟合一组相同到期日的期权时，哪怕每个行权价的总方差都严格为正，曲线的最低点仍可能太低，以至于怎样平移都无法通过无套利的必要条件。我们给出一个可以直接代入参数的下界，回答 Martini 与 Mingone 在 Remark 5.8 中提出的猜想，并给出适用于偏斜曲线的双侧估计。通过这项筛查后，还需要检查其他无套利条件。

> **Proposed proof · partial formalization.** This AI-assisted note addresses [Claude Martini and Arianna Mingone, *No arbitrage SVI*, arXiv:2005.03340v2](https://arxiv.org/html/2005.03340v2), §5.2.3, Remark 5.8. See also the [journal article](https://doi.org/10.1137/20M1351060). The authors already treat the symmetric case in Appendix B. The ordered-field argument for the explicit bound and the strict inequality is in [SVI.lean](SVI.lean). The remaining arguments are written proofs. This note has not been peer reviewed and makes no claim of priority.

## The question

Write the raw SVI total variance as $w(k)=\sigma N(\ell)$, where $k$ is log-forward moneyness and

$$
\ell=k/\sigma-\mu,\qquad \mu=m/\sigma,\qquad \alpha=a/\sigma,\qquad
N(\ell)=\alpha+b\big(\rho\ell+\sqrt{1+\ell^2}\big).
$$

Assume $\sigma>0$, $b>0$, $|\rho|<1$, and $b(1\pm\rho)\le 2$. Define

$$
h=\sqrt{1-\rho^2},\qquad B=bh^2,\qquad T=B+2|\rho|.
$$

Then $0<B\le T\le 2$ since $B\le 2(1-|\rho|)$. The minimum of $N$ is $\alpha+bh$, attained at $\ell_0=-\rho/h$. With $N>0$, the two Fukasawa derivative tests in §4.1 of the cited preprint are

$$
G_{\pm}(\ell)=1-N'(\ell)
\left(\frac{\ell+\mu}{2N(\ell)}\pm\frac14\right)>0
\qquad\text{for all real }\ell.
\tag{1}
$$

Let $F$ denote the infimum of the normalized intercepts $\alpha$ for which some shift $\mu$ gives $N>0$ and passes (1). This infimum exists. Positivity gives a lower bound, and $\alpha=\mu=0$ works since $N-\ell N'=b/\sqrt{1+\ell^2}>0$ and $|N'|<2$ at every finite point. We verify the match with the paper's threshold below.

**Result.** The strict separation in Remark 5.8 holds. In fact,

$$
F(b,\rho)+bh\ \ge\
\frac{54 B^5}{h(64-9B^2)(64-3B^2)}>0 .
\tag{2}
$$

Every feasible $\alpha$ satisfies the first inequality strictly in place of $F$. There is also a uniform two-sided estimate that captures the effect of skew,

$$
\frac{T^4}{1152}\le \frac{F(b,\rho)+bh}{bh}
\le \frac{T^4}{8+T^3}.
\tag{3}
$$

For a symmetric smile we recover the small-slope asymptotic $F(b,0)+b\sim 27b^5/2048$ as $b\downarrow0$. The paper's conjecture concerns strict wing slopes. The bounds above also allow a slope equal to two.

**Example.** Set $b=1$, $\rho=0$ and $\alpha=-0.99$. The normalized minimum is $0.01$. Bound (2) requires more than $54/3355\approx0.016095$. Two specific points, $\ell=\pm48/55$, already give incompatible bounds on $\mu$. The upper bound minus the lower one is $-409/13200$. This test can reject a proposed fit without minimizing any functions. Passing it alone gives no guarantee of an arbitrage-free fit.

## Two points suffice for (2)

Use homogeneous coordinates $d>0$, $x=d\ell$, $y=d\sqrt{1+\ell^2}$. In these coordinates $y>0$, $y^2=d^2+x^2$ and the scaled variance is $W=dN=d\alpha+b(\rho x+y)$. Since $N'=b(\rho y+x)/y$, clearing positive denominators in (1) gives

$$
b(\rho y+x)\big[2(x+d\mu)\pm W\big]<4yW .
\tag{4}
$$

Choose

$$
C=64+9B^2,\qquad D=64-9B^2,\qquad S=48B,\qquad d=hD .
$$

Then $C^2=D^2+S^2$, with $C>S>0$ and $D>0$. At the two points

$$
x_{\pm}=\pm S-\rho C,\qquad y_{\pm}=C\mp\rho S
$$

we have $y_{\pm}>0$ and $y_{\pm}^2=d^2+x_{\pm}^2$. Both give precisely the same scaled variance $W=hD\alpha+BC$, while the coefficients $b(\rho y_{\pm}+x_{\pm})$ are $\pm BS$. Take the plus test in (4) at the plus point and the minus test at the minus point. Adding cancels the shift and yields

$$
2BS^2<(4C-BS)W .
$$

Writing $E=64-3B^2$, the last inequality gives

$$
1152 B^3<EW=E\big[hD(\alpha+bh)+18B^3\big],
\qquad
54B^5<hDE(\alpha+bh).
$$

All three factors $h,D,E$ are positive. Taking the infimum proves (2).

## An exact two-point formula

The opposite wings impose bounds on the same shift. Using the paper's Lemma 5.2 notation, define

$$
L_{\pm}(\ell)=2N(\ell)/N'(\ell)-\ell\mp N(\ell)/2 .
$$

The conditions are $\mu<L_+(\ell)$ to the right of $\ell_0$ and $\mu>L_-(\ell)$ to its left. At $\ell_0$ both tests automatically pass. In particular, feasibility forces every right bound to exceed every left bound. If the infimum of the right bounds strictly exceeds the supremum of the left ones, a shift in the open interval works.

This open interval is what the authors use to define $F$ in §5.2.2 and §5.2.5. The two definitions have the same infimum even when an endpoint is approached at infinity. Indeed, each increase of $\alpha$ by $\epsilon>0$ raises every right bound by at least $\epsilon/2$ and lowers every left bound by at least $\epsilon/2$, since $0<|N'|<2$ off the minimum. Thus even weak separation of the two families gives an open interval after any such increase.

For $v\in(0,1)$ put $c_v=(1+v^2)/(1-v^2)$ and $s_v=2v/(1-v^2)$. Use the right point $\ell_+(t)=(s_t-\rho c_t)/h$ and the left point $\ell_-(u)=(-s_u-\rho c_u)/h$. They cover the two open wings. Indeed the right coordinate increases from $\ell_0$ to infinity and the left one decreases from $\ell_0$ to negative infinity, by $s_v'>|c_v'|$.

At either point, with $v=t$ or $u$ respectively,

$$
\sqrt{1+\ell_{\pm}^2}=(c_v\mp\rho s_v)/h,\qquad
N=\alpha+bhc_v,\qquad N'=\frac{\pm B s_v}{c_v\mp\rho s_v}.
$$

Define the relative gap $z=(\alpha+bh)/(bh)$ and set

$$
A(t,u)=1/t+t+1/u+u-B,\qquad
J(t,u)=\frac{(B+2\rho-2t)t^2}{1-t^2}
      +\frac{(B-2\rho-2u)u^2}{1-u^2}.
$$

Direct substitution gives

$$
h\big[L_+(\ell_+(t))-L_-(\ell_-(u))\big]=zA(t,u)-J(t,u).
$$

Since $A\ge 4-B\ge 2$, choosing $z$ strictly larger than $\sup J/A$ gives uniform strict separation. Conversely a passing fit requires $z>J/A$ at each pair. The ratio is positive at $t=u=3B/8$, exactly the two points of (2). Consequently

$$
\frac{F+bh}{bh}=\sup_{0<t,u<1}\frac{J(t,u)}{A(t,u)}.
\tag{5}
$$

## A bound that also sees skew

By symmetry suppose $\rho\ge0$, so $T=B+2\rho$. Choose $t=T/4$ and $u=T/8$. The second coefficient $B-2\rho-2u$ is at least $-5T/4$. It follows that

$$
J\ge \frac{T^3}{32(1-t^2)}-\frac{5T^3}{256(1-u^2)}
\ge\frac{3T^3}{256},\qquad
A=\frac{12}{T}+\frac{3T}{8}-B\le\frac{27}{2T}.
$$

This yields the lower bound in (3). For the upper bound, divide each term of $J$ by the corresponding positive term $1/v+v-B/2$ of $A$. A nonpositive term is harmless. A positive term requires $v<T/2$, and its ratio is bounded by

$$
\frac{(T-2v)v^3}{(1-v^2)(1+v^2-Bv/2)}
\le \frac{T v^3}{1+v^3}
\le \frac{T^4}{8+T^3}.
$$

The first inequality uses $T-2v\le T(1-v)$ and $(1+v)(1+v^2-v)=1+v^3$. The ratio $J/A$ is a weighted average of the two individual ratios, proving (3). At $b=2,\rho=0$, the upper bound is tight by taking $t=u$ tending to one in (5).

When $\rho=0$ the two individual ratio functions coincide and choosing $t=u$ reaches each individual value. Thus

$$
\frac{F(b,0)+b}{b}=
\sup_{0<v<b/2}\frac{(b-2v)v^3}{(1-v^2)(1+v^2-bv/2)}.
$$

Substitute $v=by$. After dividing by $b^4$, the functions converge uniformly on $0\le y\le 1/2$ as $b\downarrow0$ to $(1-2y)y^3$. Its maximum is $27/2048$ at $y=3/8$, giving the stated asymptotic. This explains the choice of points for (2).

## Verification scope

[SVI.lean](SVI.lean) uses Lean 4.28.0 and Std. The predicate *Pass* requires positive scaled variance and both inequalities (4) at every homogeneous point. *Shape* encodes the parameter assumptions, $h$ and $B$. *Threshold* is the greatest-lower-bound property for the intercepts admitting a shift. In any linearly ordered field satisfying the stated type classes the file proves (2) in denominator-cleared form, including the construction of both points and the passage to the greatest lower bound. The existence of the real infimum, the connection to option prices, the equivalence to the original formulation, (3), (5) and the asymptotic are written arguments.

[CheckSVI.py](CheckSVI.py) evaluates the original $L_{\pm}$ at rational inputs with exact square roots. It checks both sides of the exclusion point, exact equality and the two-point formula. Finite checks illustrate the identities and do not establish the continuum result.