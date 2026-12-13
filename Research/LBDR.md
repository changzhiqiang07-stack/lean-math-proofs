# The price of anarchy of LBDR scheduling with lower bounds on job lengths

**中文摘要**　任务自行选择机器，越晚开始，所需工时就越短，直到达到下限。所有机器都按同一张优先级表执行。若每项任务都只追求自己尽早完成，最后全部做完要多等多久？在论文的 LBDR 排序下，当工时下限相同时，最坏均衡耗时与最优耗时之比的上确界为 $2-1/m$，其中 $m$ 是机器数。三台机器对应 $5/3$。本文还给出允许工时下限不同的精确公式。

**验证范围**　[三机七任务反例](LBDR.lean)和[一般证明中的区间估计与代数不等式](LBDREstimates.lean)已用 Lean 核验。完整上界及逼近上界的构造为手写证明。本文针对所引预印本第 4 版的表述，未经过同行评议。

**Research note · partial formalization.** The general theorem and limiting constructions are proposed mathematical arguments open to review. Lean checks the finite counterexample and selected estimates in Case 2.

Ido Borenstein and Tami Tamir, [*Coordination Mechanisms with Time-Dependent Processing Times*, arXiv:2604.25301v4](https://arxiv.org/html/2604.25301v4), §5.1, specify a common threshold. Section 5.1.2 and the end of the appendix proof of Theorem 5.4 ask whether the bound extends to a job determining the makespan that reaches this threshold. There is also a numerical discrepancy in v4. The abstract uses the maximum of $e/(e-1)$ and $2-1/m$, whereas the statement of Theorem 5.4 uses $e/(e-1)$ through $m=3$. At $m=3$ the maximum is $5/3$.

**Proposed answer.** For every $m\ge 2$ the exact supremum with a common threshold is $H=2-1/m$. This value holds separately for equilibria whose last finishing job reaches the threshold and for those in which it stays strictly above it. It improves the abstract's bound at $m=2$. A seven-job example contradicts the smaller value printed for $m=3$ even when all jobs stay above threshold.

We also give an extension for job-dependent thresholds, motivated by the question in the paper's concluding section.

## Model and theorem

There are $m$ identical unit-speed machines. A job chooses a machine and minimizes its own completion time. Each machine runs the jobs assigned to it without idle time in the same fixed priority order. At start time $t\ge 0$, job $i$ has length and completion time

$$
p_i(t)=\max\{\tau_i,b_i-a_it\},\qquad
c_i(t)=t+p_i(t)=\max\{t+\tau_i,b_i+(1-a_i)t\}.
$$

Assume $\tau_i>0$, $b_i\ge 0$ and $0\le a_i\le 1$. The examples all satisfy $b_i>\tau_i$. Length is nonincreasing and completion time is nondecreasing. Largest Basic-Deterioration Ratio (LBDR) orders jobs by nonincreasing $R_i=b_i/a_i$, taking $R_i=+\infty$ at rate zero and resolving ties by a fixed common order. All examples use strictly positive rates less than one. In particular, the results for strictly positive rates do not depend on the convention at zero.

A pure Nash equilibrium (NE) is an assignment in which no single job can lower its completion time by changing machines. A tie in completion time can optionally be resolved in favor of the longer processing time as in the paper. This can only restrict the set of equilibria, and the examples have strictly increasing completion times as functions of start time. Write $C$ for its makespan, and $T=\mathrm{OPT}$ for the minimum makespan over assignments under the same order. We assume a finite nonempty job set. The price of anarchy of a class is the supremum of $C/T$ over its instances and pure equilibria.

**Theorem.** Fix $m\ge2$ and $0\le\rho\le1$. Among instances with $(\max_i \tau_i-\min_i\tau_i)/T\le\rho$, the price of anarchy is

$$
H+(1-1/m)\rho,\qquad H=2-1/m.
$$

The common-threshold case is $\rho=0$. Since $T\ge\max\{b_i,\tau_i\}$ for each job, $\rho=1$ allows arbitrary thresholds and gives $3-2/m$. If a makespan-determining job has length strictly above its threshold in the NE, the sharp bound is $H$ for every $\rho$.

## A finite check on the three-machine statement

Take three machines, common threshold $1/2$, six short jobs with $(b,a)=(1,1/100)$ and then one long job with $(b,a)=(3,1/20)$. The ratios are 100 and 60. Give the short jobs in order to machines $1,2,3,1,2,3$ and the long job to machine 1. Every job selects a minimum prior load, so by monotonicity this is a NE. All machines start the final step with load $199/100$. The makespan is

$$
3+\frac{19}{20}\frac{199}{100}=\frac{9781}{2000}.
$$

Three short jobs on each of two machines and the long job alone on the third give $T\le 3$. The long job cannot finish before time 3, hence $T=3$. All NE lengths exceed $1/2$. The resulting ratio $9781/6000$ exceeds $8/5$, which exceeds $e/(e-1)$ because $e>1+1+1/2+1/6=8/3$.

## Proof of the upper bound

Scale time by $T$ so that $\mathrm{OPT}=1$. This scales lengths, thresholds and finite ratios by the same factor and preserves the priority order. For job $i$ write $s_i,p_i,C_i$ for its NE start, actual length and finish, and $s_i^{\ast},p_i^{\ast},C_i^{\ast}$ for the corresponding optimal quantities. In particular, $\max\{b_i,\tau_i\}=c_i(0)\le C_i^{\ast}\le1$. Put $\alpha=\min_i\tau_i$.

Choose a job $k$ with $C_k=C$. The case $C\le1$ is immediate. Suppose $C>1$ and let $S=s_k$, $q=p_k$, $q^{\ast}=p_k^{\ast}$. Then $S$ is the minimum, over all machines, of their loads due to jobs preceding $k$ in the order. Indeed, starting earlier would strictly improve its finish if $a_k<1$. If $a_k=1$ then $c_k(t)=\max\{t+\tau_k,b_k\}$ and $C>b_k$, so every earlier start still strictly improves the finish. A unilateral move leaves higher-priority jobs unchanged. This argument allows indifference among other jobs.

Let $P$ consist of the jobs preceding $k$. The minimum property gives

$$
mS\le\sum_{i\in P}p_i,\qquad
\sum_{i\in P}p_i^{\ast}\le m-q^{\ast}.
$$

### Case 1. The critical job reaches its threshold

The next estimate works for **any** common priority order. Let $D=\sum_i(p_i-p_i^{\ast})$. On each NE machine with a job having $p_i>p_i^{\ast}$, choose the last such job $j$ and take the prefix ending at $j$, inclusive. Write $J$ for these endpoints and $B$ for the union of the selected prefixes. Every omitted difference is nonpositive. At every endpoint $s_j<s_j^{\ast}$, hence $C_j\le C_j^{\ast}\le1$. Thus

$$
D\le \sum_{j\in J} C_j-\sum_{i\in B}p_i^{\ast}.
$$

If $|J|\le m-1$, each prefix contributes at least $\alpha$ to the second sum, so $D\le(m-1)(1-\alpha)$. If $|J|=m$, choose the highest-priority endpoint $h\in J$. Every job preceding $h$ is in $B$ because each NE machine has an endpoint no earlier than $h$. Consequently $B$ includes the entire optimal machine prefix ending at $h$, along with the other $m-1$ endpoints, none of which can be in this optimal prefix. Therefore

$$
\sum_{i\in B}p_i^{\ast}\ge C_h^{\ast}+(m-1)\alpha\ge C_h+(m-1)\alpha.
$$

This again gives $D\le(m-1)(1-\alpha)$. Now $q=\tau_k$, and the total NE work is at least $mS+q$. It follows that

$$
mC\le\sum_i p_i+(m-1)\tau_k
\le m+(m-1)(1-\alpha)+(m-1)\tau_k.
$$

Since $\tau_k-\alpha\le\rho$, this gives the claimed bound. Equality at the threshold breakpoint belongs to this case.

### Case 2. The critical job is above its threshold

If $a_k=0$, all jobs in $P$ have zero rate. The two minimum-load inequalities and $q=q^{\ast}=b_k\le1$ give $C\le H$. Otherwise put $R=R_k$. We prove $C\le H$ by contradiction. Suppose $C>H$. Then $a_k<1$, since at $a_k=1$ the linear branch would give $C=b_k\le1$. Since $q=b_k-a_k S>0$ and $C=b_k+(1-a_k)S$, we have $R>C>H$.

For $i\in P$ with $D_i=p_i-p_i^{\ast}>0$, we have $s_i<s_i^{\ast}$, $C_i\le C_i^{\ast}\le1$, and $p_i=b_i-a_i s_i$ because $p_i>p_i^{\ast}\ge\tau_i$. LBDR gives $a_i R\le b_i$, hence $a_i(R-s_i)\le p_i$. The length function is $a_i$-Lipschitz, so

$$
D_i(R-s_i)\le p_i(s_i^{\ast}-s_i)=p_i(C_i^{\ast}-C_i+D_i).
$$

Using $s_i+p_i=C_i$ and $R>1$ gives

$$
D_i\le p_i f(C_i),\qquad f(x)=\frac{1-x}{R-x},\quad 0\le x\le1.
$$

On a fixed NE machine, the intervals $[s_i,C_i]$ for these jobs have disjoint interiors in $[0,1]$. The function $f$ is nonnegative, decreasing and concave there, as $f'(x)=(1-R)/(R-x)^2$ and $f''(x)=2(1-R)/(R-x)^3$. The right-endpoint sum is bounded by the integral, which is bounded by the integral of the tangent at $1/2$. Thus on each machine

$$
\sum_{i\in P\text{ on this machine},\ D_i>0} D_i
\le\int_0^1 f(x)\,dx\le f(1/2)=\frac1{2R-1}=:d.
$$

**Algebraic version of the same estimate.** The Lean proof avoids integration. Put $F(x)=(2R-1)x+2(R-1)x(1-x)$. For $0\le s\le t\le1$ the difference $F(t)-F(s)=(t-s)(1+2(R-1)(2-t-s))$ is nonnegative. Also

$$
\begin{aligned}
&(R-t)(F(t)-F(s))-(2R-1)^2(t-s)(1-t)\\
&\qquad=(R-1)(t-s)\left((1-2t)^2+2(t-s)(R-t)\right)\ge0 .
\end{aligned}
$$

For $s=s_i$ and $t=C_i$ this bounds $(2R-1)^2D_i$ by $F(t)-F(s)$. Summing over the ordered intervals and allowing gaps gives at most $F(1)-F(0)=2R-1$. This proves the same per-machine bound $d$.

It follows that $C=S+q\le 1+d+q-q^{\ast}/m$. Since $C>C_k^{\ast}$, we have $S>s_k^{\ast}$ and job $k$ is also above its threshold in the optimum. On the linear branch $p_k(t)=a_k(R-c_k(t))/(1-a_k)$, so

$$
\frac{q}{q^{\ast}}=\frac{R-C}{R-C_k^{\ast}}\le\frac{R-H}{R-1}.
$$

Therefore

$$
C\le 1+d+q^{\ast}\left(\frac{R-H}{R-1}-\frac1m\right).
$$

This affine upper bound in $q^{\ast}\in[0,1]$ is at most $H$ at both ends. At zero, use $d\le 1/2\le H-1$ since $R>H\ge3/2$. At one, the expression equals $H+d-(H-1)/(R-1)$, which is at most $H$ since $(R-1)/(2R-1)<1/2\le H-1$. This contradicts $C>H$ and proves the upper bound.

## Sharp examples

In both constructions, give successive jobs in the specified order to a currently least-loaded machine. Each selected start is minimal given the assignments of earlier jobs. Later assignments cannot affect the job, so the resulting profile is a NE.

### Staying strictly above threshold

For $0<\epsilon<1/4$ and common threshold $1/(2m)$, use $m(m-1)$ identical jobs with $(b,a)=(1/m,\epsilon/m)$ followed by one with $(b,a)=(1,2\epsilon)$. Their ratios are $1/\epsilon$ and $1/(2\epsilon)$. In the comparison assignment put the final job alone and $m$ short jobs on each other machine. The makespan is 1 and the final job gives a matching lower bound.

In the NE each machine receives $m-1$ short jobs by round-robin. The common load $x_{m-1}$ satisfies $x_0=0$ and $x_{j+1}=x_j+(1-\epsilon x_j)/m$ because $x_j\le j/m$ and the floor is inactive. The final job remains above threshold. The makespan $1+(1-2\epsilon)x_{m-1}$ tends to $1+(m-1)/m=H$ as $\epsilon\downarrow0$.

### Reaching the threshold, including job-dependent thresholds

Fix $\rho\in[0,1]$ and an integer $N\ge3$. Set

$$
u=1/N,\qquad K=\min\{\lfloor\rho N\rfloor,N-2\},\qquad
w=(K+1)u,\qquad L=(m-1)N-K-1.
$$

Use the following jobs, in the indicated order.

| Type | Count | $b$ | $a$ | Threshold |
| --- | ---: | ---: | ---: | ---: |
| V | $m$ | $1$ | $1-u$ | $u$ |
| U | $L$ | $u(1+u^2)$ | $u(1+u^2)(1-u/2)$ | $u$ |
| W | $1$ | $w(1+u^2)$ | $w(1+u^2)$ | $w$ |

All rates are in $(0,1)$ because $w\le1-u$. The ratios $1/(1-u)>1/(1-u/2)>1$ impose the stated order. Since $T\ge1$, the normalized threshold spread is $(w-u)/T\le K/N\le\rho$. In particular $\rho=0$ makes all thresholds identical.

The NE puts one V per machine, ending at time 1. All U jobs now have length $u$ and are assigned in rounds, and W has length $w$. W is a last finishing job because $w\ge u$. Thus

$$
C=1+\lfloor L/m\rfloor u+w.
$$

For comparison, put all V jobs on one machine, where the first takes 1 and the others each take $u$. Put $N$ U jobs on each of $m-2$ machines. On the remaining machine put $N-K-1\ge1$ U jobs followed by W. Every U after the first on its machine has length $u$, and W has length $w$. Indeed, from time $u$ onward a U has reached its threshold because $u^2\le (1+u^2)(1-u/2)u$, and W has also reached its threshold because $u^2\le(1+u^2)u$. Each machine carrying U jobs finishes at $1+u^3$, while the V machine finishes at $1+(m-1)u$. Hence $1\le T\le1+(m-1)u$. Sending $N$ to infinity gives

$$
\frac{C}{T}\longrightarrow 1+\frac{m-1-\rho}{m}+\rho=H+(1-1/m)\rho.
$$

Together the two constructions prove the stated suprema. A supremum need not occur in any one finite instance.

## Reproduction and scope

- Run **lean LBDR.lean** with Lean 4.28.0. The kernel checks the three-machine priority order and parameter restrictions, every unilateral move, strict non-clipping at equilibrium, both makespans and a rational comparison with $8/5$.
- Run **python CheckLBDR.py** with Python 3.10 or later. The script uses exact fractions, enumerates all $3^7$ profiles of the small instance and tests samples of the general constructions.
- Run **lean LBDREstimates.lean** for the local inequality, the sum over ordered intervals and the final affine estimate. The reduction from scheduling to those hypotheses, Case 1 and the limiting constructions are written proofs. No claim about publication priority is intended.
