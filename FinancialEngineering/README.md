# 金融工程 · 期权定价与波动率曲线

> [!IMPORTANT]
> **部分形式化 / Partial formalization**  
> 本目录给出两组文献问题的书面证明方案和一个可复算的工具。4 份 Lean 文件验证了下表列出的数学环节。随机分析、微积分和金融解释仍由文字证明承担。成果由 AI 辅助完成，尚未经同行评议，不主张首创或实际投资表现。

## 给同一批期权定价，换模型会怎样？

即使两个模型给所有普通欧式期权报出一样的价格，它们对方差期权的报价仍可能不同。原因是欧式期权只看到到期那一刻的价格，方差期权还要看一路上的波动。

[Lucic 的预印本](https://arxiv.org/html/2612.07824v2)在定理 4.1 后留下两个相关问题。令 $p=2\kappa\theta/\xi^2=d/2$，Feller 门槛为 $p=1$。这里的 Heston 定价结论假设股价与方差的布朗驱动相互独立。

| 问题 | 书面证明得到的范围 |
|---|---|
| [累计方差的密度是否总是对数凹？](Heston.md) | 否。固定任意 $0<p<1$ 和到期日，初始方差足够小时失败。也给出一个保证成立的显式充分条件，并由此比较方差看涨期权的价格。 |
| [失去对数凹性，条件均值还能递增吗？](CIRMean.md) | 可以。对每个 $0<p<1$ 都给出一个两者分离的参数区域。这里的条件均值指给定累计方差后，期末瞬时方差的期望。 |
| [能否对所有期限同时比较价格？](CIRUniform.md) | 在紧邻门槛下方的某段 $1-\delta<p<1$，所有正初始方差和期限都适用。与 Heston 匹配相同单期股价分布的局部波动率模型，对累计方差的凸支付给出的价格不高于 Heston。 |

第三项只证明存在统一的 $\delta>0$，尚未算出可用的区间宽度。**一般的 $0<p<1$ 条件均值单调性仍未解决。** 第一项的反例只推翻密度形状的一般性，不能据此推翻价格比较。对于给定参数，可先用[显式期限界](Heston.md)判断是否落在已证明范围内。

## 怎么检查一条期权波动率曲线？

[Martini 与 Mingone](https://arxiv.org/html/2005.03340v2)提出了两个与 SVI 校准有关的问题。SVI 用少量参数描述同一到期日、不同执行价的总隐含方差。

- [曲线最低点的下界](SVI.md)回答 Remark 5.8。若最低点太低，即使每个点的方差都为正，怎样平移曲线也无法通过 Fukasawa 必要条件。
- [两翼最大值](Wings.md)分析第 6.2.1 节的猜想。在文中给定的可行条件下，绝对斜率小于 2 的翼有唯一有限最大点。斜率绝对值等于 2 时，上确界只在无穷远逼近。对称曲线等特例已有研究，文中列明出处。
- [SVI 筛查工具](SVIScreen.md)按有理数计算上下界，用 Bernstein 多项式细分整个区间，无需预先假设函数单峰。它只检测单个到期日的看涨期权价格凸性，不覆盖跨期限套利和所有价格边界。

例如，归一化参数 $\alpha=0.1$， $b=0.5$， $\rho=-0.3$， $\mu=0.1$。运行下列命令可以核对阈值。

```sh
python SVIScreen.py --alpha 0.1 --b 0.5 --rho -0.3 --mu 0.1 --sigma 0.124 --digits 18
```

程序把最低可行尺度 $\sigma$ 夹在 **0.123553905161434207 与 0.123553905161434209** 之间。取 0.124 通过凸性检验，取 0.12355390515 则失败。这个尺度是 SVI 参数，不能解释为资产年化波动率。全部算例使用模型数据。

## 验证范围

| Lean 4.28.0 文件 | 验证内容 |
|---|---|
| [Heston.lean](Heston.lean) | 反例的矩不等式、从系数递推到所有阶的 Turán 判据、有限加权平均比较、谱界的代数步骤 |
| [CIRMean.lean](CIRMean.lean) | 方差不等式、变量代换、鞍点积分的相位和乘子恒等式 |
| [SVI.lean](SVI.lean) | 从齐次坐标表示的 Fukasawa 条件构造两个点，推出阈值的严格正间隔 |
| [Wings.lean](Wings.lean) | 导数判别式中的代数恒等式和符号推论 |

[复跑日志](Verification.txt)包含 8 个源文件的 SHA-256、12 次命令的输出和 30 项公理依赖检查。Python 检验中，[SVI 下界](CheckSVI.py)、[翼部计算](CheckWings.py)和[区间工具](SVIScreen.py)使用精确有理数。[Heston 复算](CheckHeston.py)将有理数检查与浮点谱计算、变换反演分列。浮点算例只供诊断。

在本目录用 Lean 4.28.0 和 Python 3.10 或以上复跑。只需标准库。

```sh
lean -DwarningAsError=true Heston.lean
lean -DwarningAsError=true CIRMean.lean
lean -DwarningAsError=true SVI.lean
lean -DwarningAsError=true Wings.lean
python CheckHeston.py
python CheckSVI.py
python CheckWings.py
python SVIScreen.py --self-test
```
