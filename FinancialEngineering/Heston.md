# Integrated Heston variance below the Feller threshold

**金融工程 · 方差期权**　Lucic 在定理 4.1 后问，低于 Feller 门槛时，累计方差的密度是否依然对数凹？答案取决于参数。固定任一低于门槛的正维度和到期日，初始方差足够小就会失败，初始方差足够大则成立。后者有显式充分条件，也给出一段可用 Heston 模型为其局部波动率投影下的方差看涨期权价格提供上界的期限。密度不对数凹本身不能推翻价格比较。

> **Proposed proof · partial formalization.** This AI-assisted note addresses the first open question immediately after Theorem 4.1 of [Vladimir Lucic, *(Convex) Order Restored: Gatheral’s Conjecture in Uncorrelated Models*, arXiv:2612.07824v2](https://arxiv.org/html/2612.07824v2). The spectral expansion and the implication from the conditional mean to option-price comparison are due to Lucic. We use an exponential tilt for the obstruction and group adjacent spectral modes for a sufficient condition. [CIRMean.md](CIRMean.md) treats the separate conditional-mean question. No priority or peer review is claimed.

## 1. Result and financial meaning

Use the CIR variance process under the pricing measure,

$$
dV_s=(cp-\kappa V_s)\,ds+\xi\sqrt{V_s}\,dB_s,\qquad
c=\xi^2/2,\quad p=\kappa\theta/c=d/2,\quad V_0=v_0,\qquad
I_t=\int_0^t V_s\,ds .
$$

Take $\kappa,\theta,\xi,v_0,t>0$. The Feller condition is $p\ge1$. The law of $I_t$ has a density. We study log-concavity of that density on the positive half-line.

**Theorem.** Fix $0<p<1$ and let

$$
m=\lceil1/p\rceil,\qquad L_p=1-p+\sqrt{1-p},\qquad
A_p=\frac{2}{3}(4m^2-1)L_p .
$$

* For every fixed $\kappa,c,t$, all sufficiently small **positive** $v_0$ give a law of $I_t$ with no log-concave density.
* For $v_0\ge A_p c t$ the law of $I_t$ has a log-concave density. This explicit condition is sufficient. No converse or single transition in $v_0$ is asserted.

The two conclusions apply at **every** positive sub-Feller dimension $d=2p$. Together with Lucic's Theorem 4.1, this identifies the exact parameter range $d\ge2$ for log-concavity uniformly over all positive initial variances. Also, $A_p\to0$ as $p\uparrow1$.

**Price comparison.** Assume zero rates and dividends, unit initial spot and independent Brownian motions driving the spot and variance as in Lucic. If $0<p<1$ and $v_0\ge A_p c T$, then for every $0<t\le T$ the function $i\mapsto\mathbb E[V_t\mid I_t=i]$ has a strictly increasing version. In particular, for all strikes $K\ge0$,

$$
\mathbb E\left[(I_T^{\mathrm{LV}}/T-K)^+\right]
\le \mathbb E\left[(I_T/T-K)^+\right].
$$

Here the local-volatility model is the projection matching the one-date spot marginals, with the marginal and solution assumptions of Lucic's Theorem 3.1. The claim concerns convex payoffs of **integrated variance**. The averages $I_T/T$ and $I_T^{\mathrm{LV}}/T$ have the same mean. Neither a general Gatheral conjecture nor dominance for arbitrary payoffs is claimed.

For example, take $p=3/4$, $\kappa=2$, $\xi=0.4$, $\theta=0.03$ and $v_0=0.04$. Then $c=0.08$, $A_p=7.5$, so $T\le1/15$ year suffices. Failure of this conservative test at a longer maturity gives no conclusion. The [companion analysis](CIRMean.md) gives another region, and explains how the conditional mean can be strictly increasing even where density log-concavity fails.

## 2. A counterexample using only two moments

If a nonnegative random variable $Y$ has a log-concave density, its survival function $S$ is log-concave by marginalization. Since $S(0)=1$, concavity of $\log S$ gives $S(x+y)\le S(x)S(y)$ for $x,y\ge0$, also when the left side is zero. Integrating over the quadrant gives

$$
\frac{\mathbb E Y^2}{2}=\int_0^\infty rS(r)\,dr
\le(\mathbb E Y)^2,\qquad
\operatorname{Var}(Y)\le(\mathbb E Y)^2 .
\tag{1}
$$

Set $c=\kappa=t=1$ and $\theta=v_0=p=1/5$. Then $\mathbb E V_s=1/5$. Solving the linear drift by an integrating factor and integrating in time gives

$$
I_1=\frac15+\int_0^1 (1-e^{-(1-s)})\sqrt{2V_s}\,dB_s .
$$

The integrability for stochastic Fubini and the Itô isometry follows from the constant finite first moment and bounded deterministic kernels. Therefore

$$
\operatorname{Var}(I_1)=\frac25\int_0^1(1-e^{-u})^2\,du
=\frac{-1+4e^{-1}-e^{-2}}5>\frac1{25}=(\mathbb E I_1)^2 .
$$

Indeed $1/3<e^{-1}<1$, and $-1+4r-r^2$ is increasing on this interval with value $2/9>1/5$ at $r=1/3$. This contradicts (1) without requiring a density plot or a simulation.

## 3. Spectral factors

Put $h=\kappa/2$ and let $\omega_j t\in((j-1/2)\pi,j\pi)$ solve $\omega_j\cot(\omega_j t)=-h$ for $j\ge1$. Define

$$
N_j^2=\frac{2}{t+h/(\omega_j^2+h^2)},\qquad
\beta_j=\frac{\omega_j^2+h^2}{c},\qquad
\ell_j=\frac{v_0 N_j^2\omega_j^2}{c^2}.
$$

We will also use the continuous extensions $v_0=0$ and $h=0$ at fixed $p$ with $\omega_j t=(j-1/2)\pi$ for $h=0$. With $s\ge0$ the independent terms of Lucic's equation (11) have Laplace transforms

$$
L_j(s)=\left(\frac{\beta_j}{s+\beta_j}\right)^p
\exp\left\{\ell_j\left(\frac1{s+\beta_j}-\frac1{\beta_j}\right)\right\},
\qquad \mathbb E e^{-sI_t}=\prod_{j\ge1}L_j(s).
\tag{2}
$$

To verify the constants, the covariance operator of the Ornstein–Uhlenbeck process used in that equation is $c/2$ times the inverse of $-\partial_{rr}+h^2$ on $[0,t]$ with boundary conditions $u(0)=0$ and $u'(t)+hu(t)=0$. The normalized eigenfunctions are $N_j\sin(\omega_j r)$ with covariance eigenvalues $1/(2\beta_j)$. Integration of $\sqrt{v_0}e^{-hr}$ against the eigenfunction gives $\zeta_j=\sqrt{v_0}N_j\omega_j/(\omega_j^2+h^2)$. Hence $\beta_j^2\zeta_j^2=\ell_j$. This proves (2) first for $p=1/2$. In the affine Laplace transform, the log transform is linear in $p$ and $v_0$ separately, so changing $p$ only changes the central gamma powers, as in Lucic's equations (10)–(11).

Each factor is a positive gamma variable of shape $p$ and rate $\beta_j$ plus a compound Poisson sum with mean count $\ell_j/\beta_j$ and exponential jumps of rate $\beta_j$, all independent. The sum of expectations is finite since $\beta_j$ grows quadratically and $\ell_j=O(j^2)$. The sum has a density by convolution with the first term, and full support on $[0,\infty)$ by independence, full support of the finite partial sums and convergence of the tails in mean.

## 4. Failure for small positive initial variance

A finite exponential tilt preserves log-concavity. Thus if the original density were log-concave, (1) would imply $K''(z)\le K'(z)^2$ for $K(z)=\log\mathbb E e^{zI_t}$ at every $0<z<\beta_1$. By (2) and monotone convergence for the partial sums, the moment generating function is finite on this interval. Termwise differentiation gives

$$
K'(z)=\sum_j\left(\frac p{\beta_j-z}+\frac{\ell_j}{(\beta_j-z)^2}\right),
\quad
K''(z)=\sum_j\left(\frac p{(\beta_j-z)^2}+\frac{2\ell_j}{(\beta_j-z)^3}\right).
$$

The series are locally uniformly convergent there, also for $v_0$ in bounded sets. At $v_0=0$, the first terms dominate as $z\uparrow\beta_1$ and the other terms stay bounded. Hence $K''/K'^2\to1/p>1$. **Fix** an interior $z$ for which the inequality is already violated. By continuity in $v_0$ the violation persists on a positive interval starting at zero. This establishes the first claim for genuinely positive starts. Taking $z\uparrow\beta_1$ at fixed positive $v_0$ would give a different limit.

## 5. Positive result via blocks of spectral modes

The individual factors in (2) are not log-concave in density for $p<1$. We work with blocks of $m$ terms. For related classifications for two noncentral gamma variables see [Gaunt and Ouimet, Theorem 2.4](https://arxiv.org/html/2607.09499v1). Here the rates within a block are unequal and the noncentrality of the slower terms is essential to this sufficient condition.

### 5.1 A coefficient test

For $x\ge0$ consider the usual generalized Laguerre generating function

$$
(1-z)^{-p}\exp\left(\frac{xz}{1-z}\right)
=\sum_{n\ge0} b_n z^n .
$$

Its coefficients are positive. Logarithmic differentiation gives $b_0=1$, $b_1=p+x$ and, for $n\ge1$,

$$
(n+1)b_{n+1}=(2n+p+x)b_n-(n+p-1)b_{n-1}.
$$

Put $\Delta_n=b_n^2-b_{n-1}b_{n+1}$. The recurrence at two consecutive indices gives

$$
2\Delta_1=(p+x-1)^2-(1-p),\qquad
(n+2)\Delta_{n+1}=(b_{n+1}-b_n)^2+(n+p-1)\Delta_n .
\tag{3}
$$

Thus all Turán differences are nonnegative exactly when the first is. For $0<p<1$ and $x\ge0$ this is equivalent to $x\ge L_p$, since $1-p<\sqrt{1-p}$. This criterion concerns a sequence of coefficients, not the density of $I_t$ itself.

### 5.2 From a block to a log-concave density

Partition the indices consecutively into blocks of $m$. For a block ending at $e$, put $w=(s+\beta_e)^{-1}$ and $\delta_j=\beta_e-\beta_j$ for its earlier indices. Up to a positive constant its Laplace transform is

$$
w^{mp}\exp(\ell_e w)
\prod_{e-m<j<e}
(1-\delta_j w)^{-p}\exp\left(\frac{\ell_j w}{1-\delta_j w}\right)
= w^{mp}\sum_{n\ge0} a_n w^n .
$$

If $\ell_j/\delta_j\ge L_p$ for every earlier $j$ in the block, (3) implies that each factor after $w^{mp}$ has log-concave coefficients. This also holds for $\exp(\ell_e w)$ by the factorial formula. Geometric rescaling preserves log-concavity. So does discrete convolution of positive sequences. Indeed for such a sequence $b$, log-concavity gives nonincreasing consecutive ratios, hence nonnegative order-two minors of the lower triangular matrix $(b_{i-j})$ with negative indices set to zero. Products correspond to convolution, and the order-two Cauchy–Binet formula on each finite truncation preserves this property. Consecutive minors give the desired coefficient inequalities for $a_n$.

Write $r=mp\ge1$. Up to normalization the block density on $y>0$ is

$$
e^{-\beta_e y}F(y),\qquad F(y)=\sum_{n\ge0}\frac{a_n y^{r+n-1}}{\Gamma(r+n)} .
$$

This follows by a gamma integral and nonnegative termwise integration. The coefficient series has positive radius and converges at $w=1/\beta_e$, so the gamma denominators give locally uniform convergence of the density series and its derivatives on the positive half-line. With $u_n(y)=a_n y^n/\Gamma(r+n)$,

$$
\frac{F'(y)}{F(y)}
=\frac{\sum_n (a_{n+1}/a_n)u_n(y)}{\sum_n u_n(y)}
+\frac{(r-1)a_0}{y\Gamma(r)\sum_n u_n(y)} .
\tag{4}
$$

The first term is nonincreasing. For $y_2>y_1>0$ the weights change by $(y_2/y_1)^n$, increasing in $n$, whereas $a_{n+1}/a_n$ decreases weakly. Pairing the terms with indices $i<j$ after cross multiplication proves this for every common finite truncation and hence in the limit. The last term is also nonincreasing since $r\ge1$. Therefore the density has nonincreasing logarithmic derivative. Extending it by zero outside the open half-line preserves log-concavity.

### 5.3 A bound valid for every block

Since $h/(\omega_j^2+h^2)\le1/(2\omega_j)\le t/\pi<t/3$, we have $N_j^2>3/(2t)$. Also $\omega_e/\omega_j\le e/(j-1/2)\le2m$ because $e\le j+m-1$. Thus

$$
\frac{\ell_j}{\delta_j}
=\frac{v_0N_j^2}{c}\frac{1}{(\omega_e/\omega_j)^2-1}
\ \ge\ \frac{3v_0}{2ct(4m^2-1)} .
$$

Under the stated sufficient condition this is at least $L_p$ for every block. All finite sums of the independent blocks are log-concave. The weak limit is log-concave and full dimensional, so it has a log-concave density, positive and continuous in the interior of its support. We use the standard convolution, weak-limit and density facts reviewed by [Saumard and Wellner](https://doi.org/10.1214/14-SS107). This proves the second claim.

## 6. From the density to variance calls

For any time satisfying the block test, write $f_t$ for the log-concave density extended by zero to nonpositive arguments. The transform identity in Lucic's equations (12)–(13) gives

$$
\mathbb E[V_t\mid I_t=i]=\int_{[0,\infty)}
\frac{f_t(i-y)}{f_t(i)}\,\nu_t(dy),\qquad
\nu_t=v_0e^{-\kappa t}Q_t+cp\int_0^t e^{-\kappa s}Q_s\,ds ,
$$

where $Q_s$ is the integrated variance law with $p=2,v_0=0$ and the same $\kappa,c$. The transform calculation does not require $p\ge1$. The ratio is nondecreasing in $i>0$ for every $y\ge0$ by log-concavity. When $i_1<i_2$, the ratio is zero at $i_1$ and positive at $i_2$ for $y\in(i_1,i_2)$. This interval has positive $\nu_t$ mass by (2), proving strict increase. The test at $T$ implies the test at every earlier time. Lucic's Lemma 4.2 supplies regularity for every $p>0$ with $v_0>0$. Theorem 3.1 then gives $I_T^{\mathrm{LV}}\preceq_{\mathrm{cx}} I_T$, proving the call comparison.

## What was checked

[Heston.lean](Heston.lean) proves the algebra of the moment counterexample given the moment formulas, the full induction and equivalence in (3) from the coefficient recurrence, and the coefficient threshold implication. It also checks the finite weighted comparison in (4) and the last step of the uniform spectral bound. The companion [CIRMean.lean](CIRMean.lean) checks five more identities and implications. [CheckHeston.py](CheckHeston.py) tests the example, the recurrence, the spectral normalization and selected groups. It samples the inverse transforms in [CIRUniform.md](CIRUniform.md) by two numerical quadratures. Those inversions use floating point and give no rigorous error bound. The stochastic calculus, transform and density arguments, convergence and financial interpretation are written proofs. The full Heston comparison has not been formalized in Lean.
