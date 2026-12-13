# 金融研究笔记 · Insurance, portfolios and market design

> [!IMPORTANT]
> **`部分形式化 / PARTIAL FORMALIZATION`**
>
> These AI-assisted research notes propose mathematical proofs for specific models. Lean checks the statements listed below. The analytical arguments have not been peer reviewed. No historical priority or empirical investment performance is claimed.

## 保险 · 为什么愿意替别人付钱？

[Shneer 在 2026 年 12 月 5 日公开的预印本](https://arxiv.org/html/2612.09081v1)研究一种极端安排。谁当期损失最大，谁就付全组的账。其他人都付零。**第 6.4 节的猜想 1** 问，在损失彼此独立、服从特定帕累托分布时，参与者规模各不相同，是否仍然人人受益？

[主文的证明](Insurance.md)给出肯定答案。固定某个人，再暂时固定其他老成员的损失。如果总额门槛已经足够低，新成员只会降低这个人当选付款人的机会。如果门槛还很高，忽略部分竞争者就能用论文已经证明的两人结论给出上界。逐个加人，就覆盖了任意有限人数。

我们进一步证明，在各人尾指数都属于 $(0,1/2]$ 时，即使尾指数不同，每扩一次池，老成员的账单超过任一固定有限非负门槛的概率都严格降低。模型中的损失均值是无穷大，不能把这个结论解释为平均损失有限，或每次都少付钱。

[另一条证明及精确例子](Mixtures.md)从面积出发，允许通过随机尺度引入共同风险因子。对尺度为 1、4、9，尾指数均为 $1/2$ 的独立损失，第一人的账单超过 25 的概率，独自承担时为 **20%**，与第三人合池时为 **16%**，三人合池时介于 **12.8687% 和 13.0212%**。文中也构造了只改变相关结构就使结论失效的例子。

## 投资组合 · 多久调一次仓？

[主文](Kelly.md)比较同一组资产在不同持有期的最优每期预期对数增长率。每段开始时按固定权重配置，段内持有，不收交易费，不做空，不靠历史信息择时。

- 各期收益向量独立同分布时，持有期从 $n$ 增到 $n+1$ 不会提高最优增长率。只要一次打平，就存在所有期限都最优的单一资产。
- 相同的单期收益分布可以产生两种完全相反的排序。我们给出时间依赖能带来的增长率上界，以及所有期限同时取到这个上界的例子。
- [马尔可夫例子](Markov.md)只用一只股票和现金。即使前后两期的相关系数只是略高于零，也能让两期调仓在这个例子里胜过每期调仓。

下表是主文第 5 节两个理论市场的每期预期对数增长率，使用自然对数。两列的单期收益分布相同。数值来自枚举符号路径，并非历史回测。

| 每次持有的期数 | 各期相互独立 | 各期共享一个隐藏状态 |
|---:|---:|---:|
| 1 | 0.182322 | 0.182322 |
| 2 | 0.166187 | 0.198114 |
| 5 | 0.144125 | 0.227951 |
| 10 | 0.126026 | 0.255131 |

## 市场设计 · 自动做市商的投票能防止联合改报吗？

[做市机制笔记](AMM.md)讨论 Feys 第 10 节提出的连续出资人和交易函数空间问题。我们明确规定了人群模型及拓扑。等额出资时，单个零质量参与者无法影响结果，但任意占比介于零和一之间的联盟都存在共同获益的情形。文中算出了偏好距离改善的精确上限。这里的获益仅指结果更接近成员理想的设计参数。交易函数空间在文中选定的拓扑下可以连续收缩到一点。

## 核验边界

| 源码 | Lean 4.28.0 核验内容 | 仍由手写证明承担 |
|---|---|---|
| [Insurance.lean](Insurance.lean) | 从成对条件到扩池不增的归纳、指数不等式 | 概率解释、严格性和积分 |
| [ParetoArea.lean](ParetoArea.lean) | 任意有限下矩形和的界、由面积表示推出严格比较 | 面积与概率的对应、随机尺度表示 |
| [Kelly.lean](Kelly.lean) | 期限差分恒等式及给定信息增量条件下的界 | 信息链式法则的应用、最优化、等号条件与精确取界 |
| [Markov.lean](Markov.lean) | 在两条对数不等式假设下验证翻转、组合权重和财富恒等式 | 对数性质、模型解释及相对熵论证 |
| [AMM.lean](AMM.lean) | 两群体取平均、标量界和取等例、切空间推论 | 连续人群、几何与拓扑论证 |

复算程序分别检查[保险概率区间](CheckInsurance.py)、[调仓模型](CheckKelly.py)和[做市规则](CheckAMM.py)。[完整日志](Verification.txt)包含代码 SHA-256、工具版本、标准输出和 26 项公理检查。

在本目录用 Lean 4.28.0 和 Python 3.10 或以上运行。均只依赖标准库。

```sh
lean -DwarningAsError=true Insurance.lean
lean -DwarningAsError=true ParetoArea.lean
lean -DwarningAsError=true Kelly.lean
lean -DwarningAsError=true Markov.lean
lean -DwarningAsError=true AMM.lean
python CheckInsurance.py
python CheckKelly.py
python CheckAMM.py
```
