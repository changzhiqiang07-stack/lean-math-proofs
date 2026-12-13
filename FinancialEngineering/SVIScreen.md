# SVI 单到期日凸性筛查工具

用 [SVIScreen.py](SVIScreen.py) 检查一组给定的 SVI 参数。只依赖 Python 3.10 或以上的标准库。输入和计算均用有理数。程序先核实 [Fukasawa 开区间条件](SVI.md)，再分别给出左右两翼的阈值区间。算法直接包围整个连续区间上的目标函数，可以独立检查[两翼单峰性证明](Wings.md)里的算例。

## 复算

设总方差为 $w(k)=\sigma N(k/\sigma-\mu)$，其中 $N(l)=\alpha+b(\rho l+\sqrt{1+l^2})$。用原始 SVI 参数时，先取 $\alpha=a/\sigma$ 和 $\mu=m/\sigma$。保持归一化参数不变而改变 $\sigma$ 时，原始参数 $a,m$ 会一起改变。这里的 $\sigma$ 是 SVI 尺度参数。

```sh
python SVIScreen.py --self-test
python SVIScreen.py --alpha 0.1 --b 0.5 --rho -0.3 --mu 0.1 --sigma 0.124
```

第二条命令得到以下结果。

```text
Open Fukasawa interval: certified.
Left sigma bound [0.1235539051, 0.1235539052]
Right sigma bound [0.0472766613, 0.0472766614]
Required sigma bound [0.1235539051, 0.1235539052]
Single-slice convexity: PASS at sigma = 31/250
```

把最后一个参数改为 `0.12355390515`，默认精度下会得到 `UNDECIDED`。在同一命令末尾加 `--digits 18`，整体阈值落在 $[0.123553905161434207,0.123553905161434209]$，因而得到 `FAIL`。

参数支持整数、普通小数和分数。负分数可写成 `--rho=-3/10`。`--digits` 可选 1 到 24，默认 10。内部区间宽度最多为 $10^{-d}$，其中 $d$ 为该参数。显示时上下界分别向下、向上舍入，判定使用舍入前的精确分数。

## 结果含义

| 输出 | 含义 |
|---|---|
| `PASS` | 给定尺度不小于阈值上界，单到期日的看涨期权价格关于行权价为凸。 |
| `FAIL` | 给定尺度小于阈值下界，凸性检验失败。 |
| `PRECONDITION FAILED` | 参数不在工具范围内，或有前提不成立。此时程序没有给出凸性判断。 |
| `UNDECIDED` | 阈值区间不足以区分，或细分预算已用尽。 |

仅检查单个到期日的凸性。跨期限套利、无穷远价格边界、市场报价、交易费用和可执行性都需另外评估。工具不访问账户，不发出交易指令。

## 区间为何有效

程序要求 $b>0$， $|\rho|<1$， $b(1\pm\rho)\le 2$， $\sigma>0$ 且 $N$ 的最小值为正。当 $\alpha<0$ 时用 $\alpha^2<b^2(1-\rho^2)$ 检验最后一项。右翼斜率饱和时还要求 $\alpha>2\mu$，左翼饱和时要求 $\alpha>-2\mu$。

令 $-1<v<1$， $D=1-v^2$， $R=1+v^2$， $l=2v/D$。此时 $\sqrt{1+l^2}=R/D$。写成多项式

$$
n=\alpha D+b(2\rho v+R),\qquad d=b(\rho R+2v),\qquad e=2v+\mu D,
\qquad P_{\pm}=4nR-d(2e\pm n).
$$

两项 Fukasawa 因子为 $P_{\pm}/(4nR)$。代入 $N=n/D$， $N'=d/R$， $N''=bD^3/R^3$，用 [Wings.md](Wings.md) 中的 $G_1,G_2$ 得到

$$
f(v)=-\frac{G_2}{2G_1}
=\frac{4nD(d^2R-2bnD^2)}{R P_+P_-}.
$$

若右侧饱和，从 $P_+$ 和分子的 $D$ 中同时约去 $1-v$。左侧饱和时对 $P_-$ 约去 $1+v$。程序精确检查余数，并验证约分后两个因子在整个闭区间严格为正。由此可把端点极限纳入最大值计算。左右两翼分别取 $v=-t$ 和 $v=t$， $0\le t\le1$。中间 $G_2\ge0$ 的部分给出非正的 $f$，不影响正的上确界。

在每个子区间把分子和分母写成同次数的 Bernstein 基，系数为 $p_i,q_i$。若每个 $q_i>0$，函数值就是各 $p_i/q_i$ 的加权平均，权重与 Bernstein 基函数乘 $q_i$ 成正比。因此，最大系数比给出上界，两端实际函数值给出下界。程序用 de Casteljau 中点细分，优先细分上界最大的区间。Fukasawa 因子的正性也用同类系数检验。若无法在预算内完成认证，工具返回未判定。此算法本身未做 Lean 形式化。