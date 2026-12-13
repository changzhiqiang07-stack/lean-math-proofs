# 数学、调度博弈与量子输运

> [!NOTE]
> **`按结论分别核验 / PARTIAL FORMALIZATION`**
>
> These AI-assisted research notes include Lean proofs, written arguments and reproducible numerical checks. The scheduling and transport theorems are only partially formalized. The notes have not been peer reviewed and make no claim of priority.

## 四项结果

**[三台机器，七个任务](LBDR.md)**　七个任务各自选择机器，谁也不愿单独换机时，全部做完可能要 4.8905 个时间单位。统一安排只要 3 个。这个例子与 [Borenstein 和 Tamir 第 4 版](https://arxiv.org/abs/2604.25301v4)定理 5.4 中三机情形的数字冲突，但符合其摘要给出的较大上界。手稿给出统一最低工时下的精确上确界 $2-1/m$，并推导最低工时随任务变化时的公式。即使决定总耗时的任务已降至最低工时，上界也能逼近。

**[不等强度噪声下的量子输运](Transport.md)**　周期为 $d$ 的环上，各条键的噪声强度通过调和平均数决定慢模扩散系数。文中对照 [Alba 的预印本](https://arxiv.org/abs/2612.16447v1)式 (12) 和附录，证明固定有限周期及固定关联阶数下的算符极限，处理多个动量中心和一般连通图。无限周期情形仍未解决。

**[卢卡斯数乘积](A357520.md)**　[OEIS A357520](https://oeis.org/A357520) 所列的五个值都会出现无穷多次。原上界可由已有定理推出。这里进一步给出所有正整数初值的精确分类和计数递推。手写推导还表明，越往后看，非零项的比例趋向零，同一绝对值的正负号比例趋向各半。

**[元胞自动机 Rule 79](Rule79.md)**　对任意双向无限的初始行，每个位置最终固定，或者从第 1 步起每步翻转。文中给出初始图样判据和任意非空有限初态的亮格计数公式。已有解答的单点种子只是一个特例。

## 哪些结论经过了形式化检查

| 方向 | Lean 4.28.0 已核验 | 手写论证或独立计算 |
|---|---|---|
| 调度 | [反例的全部单方偏离](LBDR.lean)、[区间求和与仿射上界](LBDREstimates.lean) | 一般定理和紧性构造见手稿。[精确枚举](CheckLBDR.py)检查了全部 2,187 种分配 |
| 输运 | [环的能量恒等式及下界、加权消去和 Gaudin 系数](Flux.lean) | 李代数、谱极限和图推广见手稿。[14 组数值对照](CheckTransport.py)直接从原始生成元构造 |
| 卢卡斯数 | [稳定性、精确取值、前缀复现、零段与计数递推](A357520.lean) | 频率指数和符号比例见手稿。[复算](CheckLucas.py)可与 OEIS 逐项比对 |
| Rule 79 | [任意初态分类、冻结时间与窗口计数](Rule79.lean) | [有限种子和周期字模拟](Check79.py)核查实现和边界 |

## 复现

在本目录下运行。Lean 仅使用标准库。Python 要求 3.10 或以上，只有输运脚本需要 NumPy。可选的 `--oeis` 参数会联网读取公开数表，省略它就可以离线运行。

```sh
lean -DwarningAsError=true A357520.lean
lean -DwarningAsError=true Rule79.lean
lean -DwarningAsError=true LBDR.lean
lean -DwarningAsError=true LBDREstimates.lean
lean -DwarningAsError=true Flux.lean
python CheckLucas.py --oeis
python Check79.py
python CheckLBDR.py
python CheckTransport.py
```

[核验记录](Verification.txt)列出源文件 SHA-256、版本、实际执行输出和主要定理的公理依赖。浮点计算的末位可能随线性代数库略有变化。各篇均保留原始问题、已有结果和适用条件的链接或说明。
