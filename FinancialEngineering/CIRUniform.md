# A dimension interval below the Feller boundary for every horizon

**中文摘要**　在股价与方差的布朗驱动相互独立的 Heston 模型中，存在一个紧邻 Feller 门槛下方的维度区间，使条件均值判据在所有期限和初值下都成立。这个区间无需预先固定最大期限。论证给出存在性，暂未给出区间宽度的有效数值下界。

This supplement to [CIRMean.md](CIRMean.md) concerns the conditional-mean question following Theorem 4.1 of [Lucic, arXiv:2612.07824v2](https://arxiv.org/html/2612.07824v2). It uses the estimates and notation there and the block bound of [Heston.md](Heston.md). This is a proposed written proof. It has no claim of priority, peer review or full formal verification.

[CIRMean.lean](CIRMean.lean) checks the polynomial identities for the rescaled multiplier in Section 1 and the phase and three-term multiplier in Section 4, with denominators cleared. The Laplace inversion, domination, uniformity and probabilistic interpretation remain written arguments.

**Theorem.** There exists a constant $\delta>0$ such that for $1-\delta<p\le1$, every $h,v\ge0$ and every $x>0$, the conditional mean $m$ in [CIRMean.md](CIRMean.md) has $m'(x)>0$. In the original notation $d=2p=4\kappa\theta/\xi^2$, this extends the conditional-mean criterion to $2-2\delta<d<2$ with no restriction on $\kappa t$ or $V_0/(ct)$. For $V_0>0$ and independent drivers this gives the integrated-variance convex order in Lucic's Theorem 3.1 by his Lemma 4.2, at all positive horizons. The remaining range below the Feller boundary is unresolved here.

## 1. A compact family of transforms

As in Section 5 of [CIRMean.md](CIRMean.md), $v>1$ is covered by log-concavity when $p$ is sufficiently close to one. Throughout this note take

$$
1/2\le p\le 1,\qquad 0\le v\le1,\qquad 0\le\lambda\le1,\qquad
\lambda=(1+h)^{-1}\ \text{when }\lambda>0 .
$$

Set $u=q+h^2$, $z=\sqrt{u}$, $S=\sinh(z)/z$, $C=\cosh z$. Introduce

$$
D_\lambda=\lambda C+(1-\lambda)S,\qquad
A_\lambda=\lambda z\sinh z+(1-\lambda)C,\qquad
F=D_\lambda^{-p}e^{-v A_\lambda/D_\lambda},\qquad
B_\lambda=\frac{p(S-C)}{D_\lambda}+\frac{v}{D_\lambda^2}.
$$

Let $f_\lambda,n_\lambda$ denote inverse Laplace transforms in $u$ of $F,FB_\lambda$ and put $M_\lambda=n_\lambda/f_\lambda$. For $\lambda>0$, $D_\lambda=\lambda D$ and $A_\lambda/D_\lambda=h+qS/D$ using (1) of [CIRMean.md](CIRMean.md). Thus $F$ differs from $L(u-h^2)$ by a positive constant factor, and $B_\lambda=(1+h)^2(B-p/(1+h))$. The same exponential tilt and constant cancel between the densities, giving

$$
M_\lambda(x)=(1+h)^2(m(x)-p/(1+h)).
\tag{1}
$$

The zeros of $D_\lambda$ in $u$ are $-\omega_j^2$, with $\omega_j\in[(j-1/2)\pi,j\pi]$ solving $\omega_j\cot\omega_j=-h$ when $\lambda>0$. For $\lambda=0$ use $\omega_j=j\pi$. As in Section 3.1 of [CIRMean.md](CIRMean.md) these zeros are simple, vary continuously and have a uniform gap between the first two. We use the real branch for powers at positive $u$.

On every half-plane $\Re u\ge -b$ with $b$ fixed, for large $|u|$ the transforms $F,FB_\lambda$ decay faster than every power, uniformly. Indeed

$$
D_\lambda=\tfrac12 e^z(\lambda+(1-\lambda)/z)(1+\rho e^{-2z}),\qquad
A_\lambda/D_\lambda=z(1-\rho e^{-2z})/(1+\rho e^{-2z}),\qquad
\rho=\frac{\lambda z-(1-\lambda)}{\lambda z+(1-\lambda)}.
$$

Here $|\rho|\le1$, $\Re z$ is at least a positive multiple of $\sqrt{|u|}$ and $|\lambda+(1-\lambda)/z|$ is bounded below by a constant times $1/|z|$. In particular inversion on $\Re u=0$ gives smooth functions with bounded derivatives of all orders, jointly continuous with the parameters. The densities vanish on $x\le0$ by moving the line to the right. The denominator is positive for $x>0$ by Section 1 of [CIRMean.md](CIRMean.md) for $\lambda>0$, and by the expansion below at $\lambda=0$.

## 2. The limiting derivative at $p=1$

For $\lambda=0$ put $a_j=j^2\pi^2$. The classical Euler product for $\sinh z/z$ and its logarithmic derivative give

$$
S=\prod_{j\ge1}(1+u/a_j),\qquad z\coth z-1=2\sum_{j\ge1}\frac{u}{u+a_j}.
$$

Thus $e^v F$ is the Laplace transform of a sum of independent gamma variables with rate $a_j$ and random shape $p+K_j$, where $K_j$ are independent Poisson variables of mean $2v$. The sum has finite mean since $\sum_j 1/a_j<\infty$. Its density is positive throughout the open half-line by the first-mode argument of [CIRMean.md](CIRMean.md). At $p=1$, the density is log-concave by log-concavity of each noncentral gamma density and closure under convolutions and weak limits, as used in Lucic's Theorem 4.1.

Let $Q$ be the probability law with transform $S^{-2}$, a sum of independent gamma variables of shape 2 and rates $a_j$. Write $f=f_0$. Since $B_0=p(1-z\coth z)+v S^{-2}$,

$$
n_0(x)=2p\sum_{j\ge1}\int_0^\infty
[f(x-s)-f(x)]a_j e^{-a_js}\,ds+v(f*Q)(x).
$$

The terms and their first derivatives converge absolutely and uniformly by boundedness of $f',f''$ and summability of $1/a_j$. This also justifies taking the transform to verify the identity. Divide by $f(x)$ and differentiate at $x>0$. When $p=1$, each ratio $f(x-s)/f(x)$ has nonnegative derivative by log-concavity and smoothness at zero. For $s$ in some open subinterval of $(0,x)$ that derivative is strictly positive, since $f'/f$ cannot be constant on $(0,x)$ while $f(0+)=0$. The exponential kernels give this interval positive mass. Thus $M_0'(x)>0$ for every $x>0$, including at $v=0$.

## 3. The estimate at infinity

The proof of (3) in [CIRMean.md](CIRMean.md) applies to $M_\lambda$ with compactified coefficients. Here are the details of uniformity at $\lambda=0$. Put $\omega=\omega_1$, $y=u+\omega^2$, and for $\lambda>0$ put

$$
W_\lambda=\frac{2\omega^2(1+h)^2}{\omega^2+h^2+h},\qquad
L_\lambda=\frac{2\omega^2(\omega^2+h^2)}{\omega^2+h^2+h},\qquad
\ell=v L_\lambda .
$$

Both coefficients extend continuously to $2\pi^2$ at $\lambda=0$ and are bounded above and away from zero. At the first pole write

$$
F=y^{-p}e^{\ell/y} H(y),\qquad
B_\lambda=W_\lambda(p/y+\ell/y^2)+v C_\lambda/y+J(y).
$$

For $\lambda>0$ these singular terms follow from (1) and (4) in [CIRMean.md](CIRMean.md). The same identities hold at $\lambda=0$ by continuous dependence of the Taylor coefficients at a simple zero, with $C_\lambda=-D_\lambda''(-\omega^2)/D_\lambda'(-\omega^2)^3$ using $u$ derivatives. The functions $H,J$ are analytic on a common half-plane $\Re y>-2b_0$ with $b_0>0$ less than half the uniform gap. The values $H(0)>0$ have a positive uniform lower bound by continuity, factoring out the zero of $D_\lambda$ as in Section 3.1 of that note. Both $H$ and $HJ$ decay faster than any power on $\Re y\ge-b_0$ by Section 1 above. Consequently the inverse transforms and first derivatives obey the same exponential bounds as in that proof.

Sections 3.2 and 3.3 there now apply verbatim with $W_\lambda$ in place of $W$ and $L_\lambda$ in place of $\beta W$. In particular the identity for the integrated first mode is $vG/g=\mu/L_\lambda$. We obtain

$$
M_\lambda'(x)=W_\lambda+O(x^{-1/2}),
$$

uniformly, so $M_\lambda'$ is positive for all sufficiently large $x$.

## 4. The estimate near zero with unbounded mean reversion

Take $\lambda>0$. We prove uniformly for all $h\ge0$ that

$$
m'(x)=\frac{2p(p+v)}{(p+v+2hx)^2}\bigl(1+O(\sqrt{x})\bigr).
\tag{2}
$$

Set $A=p+v$, $r=\sqrt{x}$, $z_0=A/(2x)$, $d_0=z_0/(z_0+h)$. Invert the transforms in (1) of [CIRMean.md](CIRMean.md) using the shifted variable $u$. On the vertical line $u=z_0^2(1+i r y)$, $y\in\mathbb R$, set

$$
Z=\sqrt{1+i r y},\qquad z=z_0 Z,\qquad
E=e^{-2z},\qquad D_0^{\rm aux}=1+d_0(Z-1),\qquad
\rho=\frac{d_0 Z-(1-d_0)}{D_0^{\rm aux}}.
$$

For brevity write $D_a=D_0^{\rm aux}$. After dropping factors independent of $y$, the denominator inversion integral has integrand

$$
P=\exp\!\left(-\frac{A^2 y^2}{4(1+Z)^2}\right)
  (Z/D_a)^p(1+\rho E)^{-p}
  \exp\!\left(\frac{2v z\rho E}{1+\rho E}\right).
$$

Indeed $xu-Az=A^2((Z-1)^2-1)/(4x)=-A^2/(4x)-A^2 y^2/(4(1+Z)^2)$ by $(Z-1)(Z+1)=i r y$. The remaining factors follow from the exponential form of the transform in Section 1. The power branches agree by continuity from $y=0$. The multiplier in the numerator integral is $B=pS/D+v/D^2$, with $D=C+hS$. Write $D=e^z(z+h)(1+\rho E)/(2z)$ and $z+h=(z_0+h)D_a$. Subtracting the leading constant gives the exact identity

$$
B-\frac{p}{z_0+h}=\frac{z_0}{(z_0+h)^2}\,R,\qquad
R=-\frac{p(Z-1)}{D_a}
-\frac{2p Z E}{D_a^2(1+\rho E)}
+\frac{4v z_0 Z^2 E}{D_a^2(1+\rho E)^2}.
$$

Consequently

$$
m(x)=\frac{p}{z_0+h}+\frac{z_0}{(z_0+h)^2}T(r,d_0),\qquad
T(r,d_0)=\frac{\int_{\mathbb R}P R\,dy}{\int_{\mathbb R}P\,dy}.
\tag{3}
$$

To justify differentiation, treat $r,d_0$ as independent with $0\le d_0\le1$ and $r$ sufficiently small. The integrals and all partial derivatives up to order two extend continuously to $r=0$, uniformly bounded. In detail, $\Re Z\ge1$, $\Re D_a\ge1$, $|\rho|\le1$, and $|E|\le e^{-A/r^2}$. Any fixed number of negative powers of $r$ multiplying $E$ can therefore be absorbed in this decay. The factors outside the first exponential and their derivatives through order two are bounded by polynomials in $1+|y|$ with uniform coefficients. The first exponential and its derivatives are bounded by such polynomials times

$$
\exp\{-c_0\min(y^2,\sqrt{|y|})\}.
$$

For its modulus use $-A z_0(\Re Z-1)$ as the logarithm and the square-root estimate of Section 2 in [CIRMean.md](CIRMean.md). For derivatives use the displayed expression in $P$ with no singular powers of $r$. These bounds justify differentiation and limits by dominated convergence. At $r=0$ we get $P=e^{-A^2 y^2/16}$ and $R=0$. In particular the denominator is uniformly bounded away from zero for sufficiently small $r$. Hence $T=O(r)$, $\partial_r T=O(1)$ and $\partial_{d_0}T=O(r)$, the last because $T(0,d_0)$ vanishes identically.

Along the original parameter curve $x r'=r/2$, $x d_0'=-d_0(1-d_0)$, so $x\,dT/dx=O(r)$. The logarithmic derivative of $z_0/(z_0+h)^2$ has absolute value at most $1/x$. Differentiation of (3) now proves (2). For small $x$ we have $z_0\ge1$, so $(1+h)/(z_0+h)\ge 1/z_0$. Multiplication by $(1+h)^2$ in (2) yields a strictly positive uniform lower bound for $M_\lambda'$ near zero, passing to $\lambda=0$ by continuity at each fixed $x$.

## 5. A single interval for all horizons

Sections 3 and 4 give uniform positivity outside a compact subinterval of the positive $x$ axis. On that subinterval at $p=1$, the derivative is positive for $\lambda>0$ by Section 5 of [CIRMean.md](CIRMean.md) applied at each finite $h$, and at $\lambda=0$ by Section 2 above. Joint continuity and compactness in $x,v,\lambda$ give positivity for $p$ in a single left neighborhood of one. Equation (1) transfers this sign to $m'$. Intersect this neighborhood with the one used for $v>1$ to finish the proof.
