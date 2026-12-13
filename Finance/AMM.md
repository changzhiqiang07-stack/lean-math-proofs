# 谁能改变做市规则？连续出资人的投票与交易函数的拓扑

一个自动做市商以储备量和权重决定报价。如果每位出资人都能申报自己偏好的权重，怎样合并这些意见，才能既公平又让大家愿意如实申报？

在下述至少三种资产、等额出资、连续人群模型中，公平性条件迫使机制在对数比坐标中取平均。单个零质量出资人无法影响结果。但**无论占比多小，只要联盟占比严格介于零和一之间，就存在让全体成员通过共同改报而严格受益的偏好组合**。若真实偏好与改报都在半径 $B$ 内，占比 $t$ 的联盟能让所有成员共同获得的最大距离改善恰为 $2t(1-t)B$。它度量设计偏好的满足程度，不是货币利润。

另一个结论涉及更广的交易函数空间。在本文明确的 $C^2$ 紧开商拓扑下，该空间可缩。因而原问题中设想的非可缩性不能在这一拓扑下作为障碍。

> **Research note · partial formalization.** The proofs below concern an abstract governance model. They make no claim of empirical validation, priority or peer review. [AMM.lean](AMM.lean) verifies the two-bloc midpoint identity, the scalar bounds and attaining examples, and the tangent-form implication. The functional, measure-theoretic and topological arguments are written proofs.

## 1. Questions and modeling choices

Frank M. V. Feys, [*Fairness and Strategy-Proofness in Automated Market Makers*, arXiv:2606.04959v1](https://arxiv.org/abs/2606.04959v1), establishes a finite-provider characterization and impossibility in Theorems 4.1 and 5.1. On [page 45](https://arxiv.org/pdf/2606.04959v1#page=45), §10.1 conjectures that the obstruction persists in a continuum, suggesting positive-mass coalitions. Section 10.2, Q1, asks about possible topological obstructions on the full space of trading functions. Both questions leave elements of the formulation open. We specify the population, deviation and topology below.

Consider the weighted product $f_\alpha(I)=\prod_{i=1}^n I_i^{\alpha_i}$ for $n\ge3$, with positive weights of sum one and positive reserves. Its marginal price ratio for assets $i,j$ is $(\alpha_i/\alpha_j)(I_j/I_i)$. Write

$$
x_i=\log\alpha_i-\frac{1}{n}\sum_k\log\alpha_k,\qquad
H=\left\{x\in\mathbb R^n:\sum_i x_i=0\right\}.
$$

Every $x\in H$ is attained by $\alpha_i=\exp(x_i)/\sum_k\exp(x_k)$. Thus the structural log price ratio is $x_i-x_j$. The distance in Definition 2.5 of the paper is Euclidean distance in $H$.

Use Lebesgue probability on $[0,1)$, with equal deposit density. A profile $X$ is a bounded measurable $H$-valued map modulo almost-everywhere equality. One can choose any essential bound for each profile. A rule $M$ returns a point in $H$. Each provider prefers outcomes closer to their own true point. We impose the following versions of the paper's axioms.

1. **Full domain.** All such profiles are admissible.
2. **Weak Pareto.** No fixed alternative is strictly closer to almost every provider than the outcome is.
3. **Pair independence.** The difference $M_i(X)-M_j(X)$ depends only on the report function $X_i-X_j$. The equal deposits are held fixed.
4. **Anonymity.** Equal distributions of reports give the same output. For the proof it suffices to require this on finite-valued profiles. Equivalently there, one may require invariance under measure-preserving relabelings modulo null sets. Corresponding level sets of the same mass can be matched by measure-preserving isomorphisms of atomless standard probability spaces.

A coalition of mass $t>0$ can replace its reports while outsiders keep theirs fixed. A successful deviation strictly improves distance for almost every coalition member. This extends individual strategy-proofness to groups. An individual of measure zero cannot change the output under our conventions. An impossibility for single null agents would be false.

## 2. Equal deposits force the mean

**Theorem 1.** These assumptions force $M(X)=\int X$. The mean itself satisfies all four assumptions. No separate continuity hypothesis is needed.

For any ordered pair let $F_{ij}(u)$ be the output difference for input difference $u\in L^\infty([0,1))$. Pareto forces unanimity on constant profiles, so $F_{ij}(c)=c$ for a constant function. For three distinct indices, arbitrary bounded functions $u,v$ can occur together as the $ij$ and $jk$ differences. Give coordinates $i,j,k$ the values $u+v,v,0$, set remaining coordinates to zero and subtract the pointwise coordinate mean. Consequently

$$
F_{ij}(u)+F_{jk}(v)=F_{ik}(u+v).
$$

Setting $v=0$ or $u=0$ identifies all three maps. Permuting the triple and using overlapping triples gives one additive map $F$ for all pairs.

For the profile realizing $u$, the outcome difference must lie between the essential infimum and supremum of $u$. Otherwise orthogonally project the outcome onto the closed slab in $H$ between these bounds. The slab contains almost every true point. The projection strictly reduces squared distance to every such point by at least the squared displacement, contradicting Pareto. This proves positivity of $F$, and additivity gives

$$
|F(u)-F(v)|\le\Vert u-v\Vert_\infty .
$$

It follows by rational approximation that $F$ is real linear. By anonymity, $F(\mathbf1_E)$ depends only on the mass of the measurable set $E$. To see this, use the two-point profile with coordinates $\mathbf1_E/2,-\mathbf1_E/2$ and zeros elsewhere. Equal partitions and additivity give $F(\mathbf1_E)=|E|$ for rational masses. For arbitrary masses, monotonicity and bounds by nested intervals of rational length give the same result. Hence $F(u)=\int u$ for simple functions and, by uniform approximation, all bounded measurable functions. The output and the integral have the same pairwise differences and both sum to zero, proving equality.

Conversely the mean has pair independence and anonymity. If $\bar X=\int X$, then for any fixed alternative $a$,

$$
\int \Vert X-a\Vert^2
=\int \Vert X-\bar X\Vert^2+\Vert a-\bar X\Vert^2.
$$

A strict improvement almost everywhere would contradict this identity. This also shows that the axioms are jointly feasible before imposing group incentives.

The result on this equal-deposit slice suffices to rule out a universally coalition-proof rule on any larger domain containing the slice and retaining these conditions there. It does not characterize weights at unequal deposits.

## 3. How much can a coalition gain?

**Theorem 2.** Fix $0<t<1$ and $B>0$. Bound the norm of every true point and every submitted point by $B$ when evaluating deviations of the rule in Theorem 1. The largest possible essential infimum of the members' distance improvements, over all profiles and deviations of a coalition of mass $t$, is

$$
G_1=2t(1-t)B .
$$

If improvement is instead measured by the reduction in squared distance, the corresponding sharp value is

$$
G_2=\frac{4t(1-t)^2 B^2}{2-t}.
$$

The bounds allow heterogeneous coalition members. The cap applies to the profiles used in this optimization, after the rule has been characterized on the full domain.

**Upper bounds.** Let $a,b$ be the honest and altered means. For $a=b$ both gains are zero. Otherwise put $h=\Vert b-a\Vert$ and $e=(b-a)/h$. Write $x,y,z$ for the projections onto $e$ of the coalition's average true point, its average altered report and the outsiders' average true point respectively. Then

$$
h=t(y-x),\qquad y\le B,\quad z\ge-B,\qquad
\langle a,e\rangle=tx+(1-t)z .
$$

Let $g\ge0$ be a common lower bound on distance improvement. Negative lower bounds need no analysis. For almost every member with true point $p$, put $d=\Vert p-a\Vert$ and $d'=\Vert p-b\Vert$. The triangle inequality gives $g\le d-d'\le h$ and $d+d'\ge h$. Thus

$$
2h\langle p-a,e\rangle-h^2=d^2-(d')^2\ge gh .
$$

In particular $\langle p-a,e\rangle\ge(h+g)/2\ge g$. Averaging gives $g\le(1-t)(x-z)$. Combine this with $g\le h$ to obtain

$$
g=tg+(1-t)g\le t(1-t)(x-z)+(1-t)t(y-x)
=t(1-t)(y-z)\le G_1 .
$$

For a common squared gain $s$, the same squared-distance identity, averaged directly, gives

$$
s\le2h(1-t)(x-z)-h^2
\le4h(1-t)B-\frac{2-t}{t}h^2
=G_2-\frac{2-t}{t}\left(h-\frac{2t(1-t)B}{2-t}\right)^2 .
$$

**Attainment.** Fix a unit vector $e$ in $H$. Give all outsiders the true point $-Be$ and let the coalition report $Be$. For distance gain give every member the true point $(2t-1)Be$. The altered mean is exactly this point, and the honest mean is $G_1$ away. For squared gain use true point $tBe/(2-t)$ instead. The shift is then $2t(1-t)B/(2-t)$ and both inequalities for $s$ are equalities. Both examples obey the cap.

For example, with two equal blocs and three assets, let one bloc prefer equal weights and the other prefer $(1,4,2)/7$. The honest mean in centered logs corresponds to weights proportional to $(1/\sqrt2,\sqrt2,1)$. If the first bloc instead reports $(4,1,2)/7$, the two centered log vectors cancel and its true equal-weight peak is attained. No one in that bloc can accomplish this alone. As $t$ tends to zero the bounded gain vanishes, even though every positive share below one admits strict improvement.

## 4. Full trading-function space under a specified topology

We now consider Feys §10.2 Q1 separately. Use exactly the representative conditions of [§2.1, pages 5–6](https://arxiv.org/pdf/2606.04959v1#page=6). On the positive orthant $U$ require a twice continuously differentiable function $f$, positive first partials, nonpositive Hessian quadratic form on $\ker Df(I)$ and degree-one homogeneity. Two such representatives are equivalent when related by an increasing smooth reparametrization of the range with positive derivative as in the paper. Both must satisfy homogeneity.

Give representatives the topology of uniform convergence of derivatives through order two on every compact subset of $U$. Give the set of equivalence classes the quotient topology.

**Theorem 3.** The quotient is homeomorphic to a convex set and is contractible. It admits continuous, anonymous, unanimous aggregation of any finite number of submitted trading functions.

**Proof.** Euler's identity and its derivative give

$$
Df(I)I=f(I)>0,\qquad D^2 f(I) I=0 .
$$

Positivity uses the strict positivity of the partials and all reserves. For any direction $v$ put $w=v-I\,Df(I)v/f(I)$. Then $Df(I)w=0$. The radial cancellation shows that $v$ and $w$ have the same Hessian quadratic value, which is nonpositive by the tangent condition. Hence $f$ is concave on the convex open orthant. Conversely concavity implies the tangent condition. It follows that convex combinations of representatives remain admissible, including at the constant-sum endpoint.

Write $\mathbf1$ for the all-ones vector. On the ray $\lambda\mathbf1$ the function $f$ takes every positive value. If $g=\Phi\circ f$ and both functions are admissible, homogeneity forces

$$
\Phi(\lambda f(\mathbf1))=\lambda g(\mathbf1)\quad(\lambda>0).
$$

Thus $\Phi$ is multiplication by a positive constant on the range. Conversely every positive rescaling is equivalent. A general increasing transformation need not preserve degree one.

Normalization $f\mapsto f/f(\mathbf1)$ is continuous and constant on classes. By the quotient topology it induces a continuous bijection onto the convex section $f(\mathbf1)=1$. Its inverse is the restriction of the quotient map, hence continuous. Contract this section to $\sum_i I_i/n$ by straight-line interpolation. The arithmetic mean of normalized representatives, followed by passage to the class, gives the announced aggregation rule. It need not satisfy pair independence or coalition-proofness.

**Observable formulation.** The same topology results if one observes the marginal price ratios $p_i=\partial_i f/\partial_1 f$ with the compact-open $C^1$ topology. The forward map is continuous since the denominators stay positive on compact sets. Conversely Euler's identity gives

$$
\nabla\log f(I)=\frac{p(I)}{I\cdot p(I)} .
$$

For the normalized representative, integrate this vector field along the segment from $\mathbf1$ to $I$ to recover $\log f(I)$. As $I$ ranges over a compact set, all the segments lie in a compact subset of the orthant. Thus convergence of price ratios through order one gives uniform convergence of the logarithms and their derivatives through order two on compact sets. Exponentiation recovers the same convergence for $f$. This inversion is on the image of admissible functions.

These statements rule out a noncontractibility argument for these two natural choices of topology. They leave open stronger economic requirements on aggregation and questions involving other spaces or topologies. For prior context on homogeneous concave representations see Angeris, Chitra, Diamandis, Evans and Kulkarni, [*The Geometry of Constant Function Market Makers*](https://angeris.github.io/papers/cfmm-geometry.pdf). Their framework and acceptance conventions differ from Feys's. The argument above starts directly from Feys's four conditions.

## 5. Verification scope

Run `lean -DwarningAsError=true AMM.lean` with Lean 4.28.0 and its standard library. The checks have the following scope.

- `midpoint` proves the two-equal-bloc form of the pairwise argument for one triple.
- `distance_bound` and `square_bound` prove the two scalar bounds after the geometric reduction. `distance_witness` and `square_witness` verify the scalar examples attaining them.
- `tangent_form` proves the tangent-to-full sign implication given the radial and projection identities.

The [finite checker](CheckAMM.py) uses exact rational arithmetic for the collinear examples and a small heterogeneous grid. It also checks the three-asset example via ratios. It does not certify the continuum limit or the function-space theorem.
