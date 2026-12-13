# 等系数多项式不等式与四次因子

这份补充证明处理 [Barackouda 在 Math StackExchange 提出的等系数情形](https://math.stackexchange.com/a/4871725)。原帖允许任意正且单调不增的系数，那个更广的版本[已有反例](https://math.stackexchange.com/a/5145473)。这里所有系数都取 1。

## 结论

设 $x,y>0$， $f_n(z)=1+z+\cdots+z^n$。令

$$
p=\frac{x+y}{2},\quad d=\frac{x-y}{2},\quad
q=\frac{x^2+y^2}{x+y},\quad e=q-p,
$$

并记

$$
D_n=(x+y)f_n(q)\bigl(f_n(x)+f_n(y)\bigr)
-2\bigl(xf_n(x)+yf_n(y)\bigr)f_n(p).
$$

对任意 $n\ge0$ 都有 $D_n\ge0$。当 $n=0,1$ 时恒为零。当 $n\ge2$ 时有更强的下界

$$
\boxed{\displaystyle D_n\ge\frac{(x-y)^4}{2(x+y)}.}
$$

所以对于 $n\ge2$，原不等式取等当且仅当 $x=y$。还可以构造非负系数多项式 $P_n$ 使得

$$
D_n=\frac{(x-y)^4 P_n(x,y)}{4(x+y)^{n-1}}.
$$

## 为什么出现四次幂

关键关系为 $pe=d^2$。我们将在展开后找出两次因子 $e$，从而得到四次因子 $(x-y)^4$。整个推导不除以 $x-y$，适用于 $x=y$。

设 $M_j=x^j+y^j$。引入两组递推

$$
G_0=L_0=0,\qquad G_{j+1}=M_j+pG_j,\qquad L_{i+1}=q^i+pL_i.
$$

由归纳和 $x=p+d,\ y=p-d$ 可得

$$
dG_j=x^j-y^j,\quad eL_i=q^i-p^i,\quad M_{j+1}=pM_j+peG_j.
$$

令 $F_{ij}=L_iM_j-p^i G_j$。将 $D_n$ 展开为双重和后，第一层因子出现了。

$$
D_n=2pe\sum_{0\le i,j\le n}F_{ij}.
$$

单个 $F_{ij}$ 可以为负，所以要把它们分组求和。

### 先处理完整的斜线

记 $T_r=\sum_{i+j=r}F_{ij}$， $B_r=\sum_{i+j=r}q^iM_j$。这里两下标都为非负整数。把 $i=0$ 的一项单独取出，可得

$$
B_{r+1}=M_{r+1}+q B_r,\qquad T_{r+1}=pT_r+B_r-G_{r+1}.
$$

取 $K_0=J_0=0$，定义

$$
K_{r+1}=pK_r+B_r,\qquad J_{r+1}=pJ_r+K_r.
$$

由于 $B_0=G_1=2$，归纳得到 $B_r-G_{r+1}=e K_r$，进而 $T_r=eJ_r$。这里 $J_r\ge0$ 且 $J_2=2$。

### 再处理正方形剩下的部分

直接展开递推关系，有

$$
F_{i+1,j+1}=p^2 F_{ij}+eR_{ij},\qquad
R_{ij}=p\bigl(L_iM_j+L_{i+1}G_j\bigr)\ge0.
$$

记 $H_n(U)=\sum_{0\le i,j\le n,\ i+j\ge n}U_{ij}$。在 $H_{n+1}(F)$ 中取出整条斜线 $i+j=n+1$，剩下的点将两个下标各减一，就得到 $H_n$ 的下标集合。因此 $H_n(F)=eV_n$，其中

$$
V_0=0,\qquad V_{n+1}=J_{n+1}+p^2 V_n+H_n(R).
$$

于是整个双重和是 $eW_n$，且

$$
W_n=\sum_{0\le r<n}J_r+V_n,\qquad
4(x+y)D_n=(x-y)^4 W_n.
$$

所有构造 $W_n$ 的项都非负。 $n=2$ 时 $V_2$ 包含 $J_2=2$， $n>2$ 时前面的和包含 $J_2$。所以 $n\ge2$ 时 $W_n\ge2$，所需的下界立即成立。

### 消去分母

当 $n\ge2$， $p^{n-2}W_n$ 只需用 $0,1,x,y,p,pq$ 的加法和乘法就能表示。具体地， $M_j,G_j$ 不含 $q$， $L_i$ 至多需要 $i-1$ 个 $p$ 因子来抵消 $q$ 中的分母， $B_r,K_r,J_r$ 分别至多需要 $r,r-1,r-2$ 个，负数按零算。 $R_{ij}$ 自带一个 $p$，所以当 $i\le n-1$ 时至多需要 $n-2$ 个。对 $V_n$ 的递推作归纳即可。再代入 $p=(x+y)/2$ 和 $pq=(x^2+y^2)/2$，得到非负系数表达式。取

$$
P_n=2^{n-2}p^{n-2} W_n
$$

即得文首的分解。 $\square$

## 机器核验范围

[Geometric.lean](Geometric.lean) 使用 Lean 4.28.0 标准库的线性有序域接口，证明对任意满足这些公理的域成立。`equal_coefficients`、`factorization`、`sharp_bound`、`equality_iff` 分别对应不等式、四次因子恒等式、下界与等号条件。`polynomial_certificate` 和 `sharp_certificate` 用归纳谓词记录乘以 $p^{n-2}$ 后， $W_n$ 和 $W_n-2$ 都可由上述六个量仅用加法和乘法构成。源码没有调用多项式库逐项列出系数。验证命令与公理清单见[验证记录](Verification.txt)。

这项补充结论只针对原作者点出的等系数情形。对它的文献优先权没有作出判断。
