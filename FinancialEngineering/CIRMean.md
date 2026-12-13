# The conditional mean of terminal variance can increase even without a log-concave area density

**中文摘要**　固定任一低于 Feller 门槛的正维度和一个到期日。当无量纲的均值回复速度和初始方差同时足够小时，累计方差的密度不对数凹，给定累计方差的期末方差均值却处处严格递增。证明控制了两端的导数，避免把紧区间上的数值观察外推到整个正半轴。

This note addresses the second open question following Theorem 4.1 of [Lucic, arXiv:2612.07824v2](https://arxiv.org/html/2612.07824v2). See [Heston.md](Heston.md) for the first question and a distinct sufficient condition. The analysis here is a proposed **written proof**. No priority or peer review is claimed.

[CIRMean.lean](CIRMean.lean) checks the algebra of the variance bound in Section 3.2 given the moment identities. It does not formalize the distribution, transforms, limiting arguments or price comparison. Section 5 gives a result uniform over bounded maturity ranges. [CIRUniform.md](CIRUniform.md) removes the maturity bound near the Feller threshold.

## Result and normalization

In the CIR model $dV_s=(\kappa\theta-\kappa V_s)\,ds+\xi\sqrt{V_s}\,dB_s$, let $c=\xi^2/2$, $p=\kappa\theta/c=d/2$ and $I_t=\int_0^t V_s\,ds$. Fix $t>0$. Define

$$
h=\kappa t/2,\qquad v=V_0/(ct),\qquad U_s=V_{ts}/(ct),\qquad X=\int_0^1 U_s\,ds=I_t/(ct^2).
$$

Then $U$ starts at $v$ and satisfies $dU_s=(p-2hU_s)\,ds+\sqrt{2U_s}\,dW_s$. Allow $h=0$ or $v=0$ in this normalized family by continuity, keeping $p>0$ fixed. Write $m(x)=\mathbb E[U_1\mid X=x]$.

**Theorem.** For every fixed $0<p<1$ there exists $\varepsilon_p>0$ such that for $0<h,v<\varepsilon_p$, the law of $X$ lacks a log-concave density, yet $m$ has a continuously differentiable version with $m'(x)>1$ for every $x>0$. Equivalently the conditional mean of $V_t$ as a function of $I_t$ has derivative greater than $1/t$. More precisely,

$$
\lim_{(h,v)\to(0,0),\ h,v\ge 0}\ \sup_{x>0}|m'(x)-2|=0.
$$

The limit holds for every fixed $p>0$. This gives U-shaped local volatility at the chosen maturity for all positive rescalings in the independent-driver model by Lucic's Theorem 2.1. The condition is maturity specific. It does not settle monotonicity for all parameters or on an entire time interval down to zero.

## 1. Transform and the exactly linear case

Let $q\ge0$, $z=\sqrt{q+h^2}$, $S=\sinh(z)/z$ and $D=\cosh z+hS$. With primes on $D$ denoting $q$ derivatives, the transforms of the density $f$ of $X$ and the density $n$ of $\mathbb E[U_1\mathbf 1_{\{X\in dx\}}]$ are

$$
L(q)=e^{ph} D^{-p} \exp(-v q S/D),\qquad
N(q)=L(q)B(q),\qquad B(q)=pS/D+v/D^2.
\tag{1}
$$

These follow from the affine transform in Lucic's equations (10) and (12). In fact, the Riccati solution at time 1 is $qS/D$, and its time derivative divided by $q$ is $D^{-2}$. The formulas extend to the boundary parameters by the same Riccati argument. The functions $D,S$ are entire in $q$ with removable values at $z=0$.

At $h=v=0$ we have $N=-2L'$, so $m(x)=2x$. We prove convergence of derivatives uniformly over all $x>0$. All bounds in Sections 1–3 can be taken uniformly on any fixed box $0\le h,v\le H$, $0<p_0\le p\le p_1<\infty$. Indeed the transform decay uses only the lower bound on $p$, while the series estimates use bounded $p$ and integrability of $s^{p_0-1}$ at zero.

On a vertical inversion line $\Re q=1$, both transforms and their products with any fixed power of $q$ decay at least as fast as a polynomial times $\exp(-p\Re z)$ as $|\Im q|\to\infty$, directly from (1). Fourier inversion and dominated convergence give smooth densities with derivatives jointly continuous in the parameters and $x$. Positivity of $f$ on the open half-line follows from the independent noncentral gamma expansion in [Heston.md](Heston.md). In detail, the first term has a positive continuous density on $(0,\infty)$, and the rest has positive probability in every interval $[0,\delta]$ by independence, finite total expectation and support at zero of each term. Convolution gives a positive local lower bound almost everywhere, hence everywhere by continuity. Thus $m=n/f$ and $m'$ vary continuously on compact subintervals of $(0,\infty)$.

## 2. The lower end

As $x\downarrow0$ we claim

$$
m'(x)=\frac{2p}{p+v}+O(\sqrt{x}).
\tag{2}
$$

Put $A=p+v$, $C=2^p e^{(p+v)h}$, $Q=q+h^2$. For $|Q|$ large in the right half-plane, (1) gives

$$
L/C=e^{-A\sqrt Q}(1+O(|Q|^{-1/2})),\qquad
N/C=e^{-A\sqrt Q}(p/\sqrt Q+O(|Q|^{-1})).
$$

Indeed $qS/D=z-h+O((1+|z|)e^{-2\Re z})$ and $D=e^z(1+h/z)(1+O(e^{-2\Re z}))/2$. In the variable $Q$ the inverse transforms of $e^{-A\sqrt Q}$ and $e^{-A\sqrt Q}/\sqrt Q$ are respectively

$$
j_A(x)=\frac{A}{2\sqrt{\pi}x^{3/2}} e^{-A^2/(4x)},\qquad (2x/A)j_A(x),
$$

as follows from the Gaussian integral. Passing back to $q$ adds the same factor $e^{-h^2x}$ to both densities.

For clarity, for a remainder $e^{-A\sqrt Q}O(|Q|^{-k/2})$ with $k=1,2$, its inverse divided by $j_A$ is $O(x^k)$ with derivative $O(x^{k-3/2})$. To see this, invert on $Q=R+i y$ with $R=A^2/(4x^2)$, setting $u=x^{3/2}y$. After dividing by $j_A$, the exponential modulus becomes

$$
\exp\{-A(\Re\sqrt{R+iy}-\sqrt R)\}
\le \exp\{-c_0\min(u^2,\sqrt{|u|})\}
$$

for $x\le 1$ and a constant $c_0>0$. This follows from $\Re\sqrt{1+i r}-1\ge c_1\min(r^2,\sqrt{|r|})$ by the limits at zero and infinity and compactness in between. The Jacobian cancels the power in $j_A$, and $|Q|^{-k/2}=O(x^k)$. Differentiate on a fixed vertical line through the chosen value of $R$ at the evaluation point. The extra factor $Q-j_A'/j_A=iy+3/(2x)$ gives the asserted derivative bound. Consequently the normalized denominator is $1+O(x)$ with derivative $O(x^{-1/2})$, and the normalized numerator is $2px/A+O(x^2)$ with derivative $2p/A+O(\sqrt{x})$. The quotient proves (2).

## 3. The upper end, uniformly through zero noncentrality

Let $\omega\in[\pi/2,\pi)$ solve $\omega\cot\omega=-h$, and put

$$
\beta=\omega^2+h^2,\qquad W=\frac{2\omega^2}{\omega^2+h^2+h},\qquad \ell=v\beta W.
$$

We prove the estimate

$$
m'(x)=W+O(x^{-1/2})\qquad (x\to\infty).
\tag{3}
$$

A fixed positive noncentrality asymptotic would not justify this step when $v\downarrow0$.

### 3.1 Removing the first mode

The zeros of $D$ are the simple negative numbers $-\beta_j=-(\omega_j^2+h^2)$ from the sine eigenfunctions with Dirichlet boundary at zero and Robin boundary at one. Indeed a zero yields a nonzero solution of $-u''=-(q+h^2)u$ with these boundary conditions, forcing the eigenvalue to be real and positive by integration by parts. The roots lie in $[(j-1/2)\pi,j\pi)$, with the first equal to $\omega$. In particular the gap $\beta_2-\beta$ is uniformly positive. At $q=-\beta$ one has $S^2=1/\beta$ and $D'=S/W$, proving simplicity there, with the same calculation at each root.

In $y=q+\beta$, remove the singular factors by writing

$$
L(q)=y^{-p}e^{\ell/y} H(y),\qquad
B(q)=W(p/y+\ell/y^2)+v C_1/y+J(y),
\tag{4}
$$

where $C_1=-D''(-\beta)/D'(-\beta)^3$. These expressions follow by Taylor expansion using $1/D'(-\beta)^2=\beta W^2$. The functions $H,J$ are analytic on $\Re y> -2\delta$ for a uniform $\delta>0$ smaller than half the gap. For $H$, use the analytic logarithm of $D/y$ that is real for $y>0$, and remove the principal part of $-vqS/D$. This gives $H(0)>0$, uniformly bounded away from zero by continuity and compactness.

Both $H$ and $HJ$ decay faster than every power of $|y|$ as $|y|\to\infty$ on $\Re y\ge-\delta$, by (1) and (4), since $\Re z$ grows at least like a positive multiple of $\sqrt{|y|}$. Thus they are Laplace transforms in $y$ of smooth functions $u,b$ supported in $[0,\infty)$ with $u,b$ and their first derivatives bounded by $C_2 e^{-\delta x}$ for $x\ge0$. Indeed, take inverse Fourier transforms along a vertical line. Cauchy's theorem permits moving the line to the right for negative $x$, giving zero there, and to $\Re y=-\delta$ for the asserted bounds. Fourier inversion recovers the transforms.

The inverse transform of $y^{-p}e^{\ell/y}$ is

$$
g(x)=x^{p-1}\sum_{k\ge0}\frac{(\ell x)^k}{k!\,\Gamma(p+k)},\qquad G(x)=\int_0^x g(r)\,dr.
$$

Termwise integration verifies this identity on $y>0$. Multiply (4) and use the Laplace differentiation rule, noting that the transform of $xg(x)$ is $(p/y+\ell/y^2)y^{-p}e^{\ell/y}$. Thus, with half-line convolution and $r(s)=b(s)-W s u(s)$,

$$
e^{\beta x}f(x)=(g\ast u)(x),\qquad
m(x)=Wx+\frac{C_1(vG\ast u)(x)+(g\ast r)(x)}{(g\ast u)(x)}.
\tag{5}
$$

### 3.2 Uniform elementary bounds on the first mode

Normalize the summands defining $g(x)$ to a probability distribution on nonnegative integers $K$, and set $\mu=\mathbb E K$. Direct index shifts and differentiation of the series yield

$$
\mathbb E[K(K+p-1)]=\ell x,\qquad
\mu=\ell x\,\mathbb E[1/(p+K)],\qquad
\mu'=\operatorname{Var}(K)/x.
$$

The first identity bounds $\mu$ by $|1-p|+\sqrt{\ell x}$, and Jensen in the second gives $\ell x\le\mu(p+\mu)$. Together they give $\operatorname{Var}(K)\le\mu$. Explicitly, let $J=\mathbb E[(K-\mu)^2/(p+K)]\ge0$. Expanding the square yields $(p+\mu)^2\mu=\ell x(p+\mu+J)$, hence $(p+\mu)(\mu-\operatorname{Var}(K))=\ell x J$. These algebraic steps are the content of the Lean certificate. In particular, writing $A_g=g'/g$ and $T=vG/g$,

$$
A_g=\frac{p-1+\mu}{x},\qquad
T=\frac{\mu}{\beta W}.
$$

The second identity follows by integration of the series and also holds at $v=0$. Hence for $x\ge1$,

$$
|A_g|\le C_3 x^{-1/2},\qquad |A_g'|\le C_3 x^{-3/2},
\qquad 0\le T\le C_3\sqrt{x},\qquad |T'|\le C_3 x^{-1/2}.
$$

### 3.3 Differentiating the convolution quotients

For $a=u$ or $a=r$, let $F_a=(g\ast a)/g$ and $P_a=(vG\ast a)/g$. We need only

$$
F_a=\int_0^\infty a(s)\,ds+O(x^{-1/2}),\qquad
F_a'=O(x^{-3/2}),\qquad P_a=O(\sqrt{x}),\qquad P_a'=O(x^{-1/2}).
$$

On $0\le s\le x/2$, the ratio $R(x,s)=g(x-s)/g(x)$ is bounded by $2^{|p-1|}$ since the power series has nonnegative coefficients. The bounds on $A_g,A_g'$ give $|R-1|\le C_4 s/\sqrt{x}$ by integration and $|\partial_x R|\le C_4s/x^{3/2}$ by subtracting the two scores. The integrands of the normalized convolutions are $Ra(s)$ and $R T(x-s)a(s)$, so the estimates follow on this part using the exponential decay of $a$ and its finite first absolute moment. Boundary terms at $s=x/2$ are exponentially small up to polynomial factors.

On $x/2\le s\le x$, change variables to $w=x-s$, so differentiation acts on $a(x-w)$ and the denominator $g(x)$. The bound $g(w)/g(x)\le(w/x)^{p-1}$ is integrable in $w$ on $(0,x/2)$ with integral $O(x)$. Also $T(w)=O(1+\sqrt{w})$. Exponential decay of $a$ and $a'$ now bounds this part and its derivative by an exponentially small term times a polynomial. This proves all four estimates. Since $\int u=H(0)$ is bounded away from zero, differentiating (5) proves (3).

## 4. Conclusion

At $(h,v)=(0,0)$ both endpoint slopes in (2) and (3) are 2. Uniform control at both ends and compact-interval continuity in Section 1 give the asserted uniform convergence.

For $0<p<1$, non-log-concavity in the same neighborhood follows by the exponential tilt test of [Heston.md](Heston.md). Indeed, at $h=v=0$, weighting the density by $e^{(\beta-\eta)x}$ and renormalizing produces a distribution whose squared coefficient of variation tends to $1/p>1$ as $\eta\downarrow0$, by (4) with $\ell=0$. Fix a sufficiently small positive $\eta$ and the same tilt exponent. The strict inequality persists for sufficiently small $h,v$ by continuity of the transform and its first two derivatives at that interior point. A nonnegative log-concave law, including any integrable exponential tilt of one, has squared coefficient of variation at most one. Shrinking $\varepsilon_p$ gives both conclusions at once.

## 5. A neighborhood below the Feller threshold, uniform in the initial value

**Corollary.** Given $H<\infty$, there is $\delta_H>0$ such that $1-\delta_H<p\le1$, $0\le h\le H$ and any $v\ge0$ imply $m'(x)>0$ at every $x>0$. In particular for a fixed horizon $T$ take $H=\kappa T/2$. The conditional mean criterion then holds at every $0<t\le T$, for every initial variance. In the uncorrelated Heston setting of Lucic's Theorem 3.1 and Lemma 4.2 with $V_0>0$, this yields the convex-order comparison for integrated variance against its local-volatility projection.

First take $p=1$, $0\le v\le1$. The density $f$ is log-concave by the noncentral gamma decomposition, including $v=0$ and $h=0$. At $h=0$ the eigenfrequencies are $(j-1/2)\pi$ and the same expansion holds, or one may take the weak limit as $h\downarrow0$. The measure with Laplace transform $B$ is

$$
\nu=v e^{-2h}Q_1+p\int_0^1 e^{-2hs}Q_s\,ds,
$$

where $Q_s$ is the integrated variance law up to $s$ for the normalized process with the same $h$ and parameters $p=2,v=0$. This follows by integrating the Riccati derivative as in Lucic's equation (12), also at $h=0$. Each $Q_s$ for $s>0$ has full support on $[0,\infty)$ by the positive independent gamma representation. Thus $\nu$ charges every open positive interval even at $v=0$.

The Fourier estimates in Section 1 give a smooth extension of $f$ by zero on $(-\infty,0]$. Differentiating $m=(f\ast \nu)/f$ at a positive $x$ is legitimate since $f,f'$ are locally bounded and $\nu$ is finite. With $A_f=f'/f$,

$$
m'(x)=\int_{(0,x)} \frac{f(x-y)}{f(x)}(A_f(x-y)-A_f(x))\,\nu(dy)>0.
$$

Log-concavity makes the integrand nonnegative. It is positive on a nonempty open subinterval, since a constant score on $(0,x)$ would make $f(0+)>0$.

Now let $1/2\le p\le1$, $0\le h\le H$, $0\le v\le1$. Both leading slopes in (2) and (3) have a strictly positive minimum on this compact box. Thus outside some compact positive $x$ interval the derivative is uniformly positive. On that interval, positivity at $p=1$, joint continuity and compactness give the assertion for $p$ sufficiently close to 1.

Finally, for $v>1$ and $1/2<p<1$ the block size in [Heston.md](Heston.md) is two. Its sufficient condition is met as soon as $1-p+\sqrt{1-p}\le 1/10$, since $3v/[2(4\cdot2^2-1)]>1/10$. For $p=1$ the individual terms already suffice. Log-concavity implies the same derivative test for these initial values. This proves the corollary without a lower bound on the horizon or any dependence of $\delta_H$ on $V_0$.
