# A reversible wave-by-wave bijection for complete split-graph sandpiles

2026 年 12 月 3 日回读，独立评审 abelczupor-dot 已接受第 6.3 猜想的显式可逆映射，评审逐项检查了局部互逆性和统计量保持性，并独立重放了局部映射。等分布另有 Lean 回执。显式局部映射本身取得的是书面评审回执。[评审意见](https://isitsolved.com/api/reports/47d90f941586) · [等分布 Lean 回执](https://isitsolved.com/lean/receipts/ed35e9200e8c)

给定一个排序常返沙堆构形，程序逐轮将它变换为另一个构形。团优先的输入与独立集优先的输出具有相同的高度，并且每一轮倒塌的顶点总数相同。逆函数由相同的子集操作反向执行。该构造给出原论文猜想 6.3 要求的显式双射。[中文论文](pdf/report-zh.pdf) · [English paper](pdf/paper.pdf) · [原论文](https://arxiv.org/abs/2402.15372)

例如，三个团点、两个独立点的输入亏量为 `((0,1,3),(0,2))`，输出为 `((0,0,1),(2,3))`。团点的逐轮数从 `(1,1,1)` 变成 `(2,1,0)`，两边的每轮总数都是 `(2,2,1)`，能级均为 3。

```python
from local_bijection import transform

source = ((0, 1, 3), (0, 2))
image = transform(source)
assert image == ((0, 0, 1), (2, 3))
assert transform(image, inverse=True) == source
```

## 在先解答与本次成果

Kolin Huang 于 2026 年 11 月 27 日公开的证明已得到猜想 6.1 的等分布。该稿第 4.3 引理与相邻两轮的多项式恒等式一致，在先的分批公式结合该引理亦能推出整列逐轮总数的等分布。它把显式构形双射留作后续问题。本报告给出有限 Vandermonde 展开，把它解释为局部比特串操作，直接构造保持整列逐轮数的映射及逆。研究目录如实保留独立推导和查新订正。[在先论文](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a42/targets/derycke-2402.15372-conj7_1/PROOF.md) · [在先审计](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a42/targets/derycke-2402.15372-conj7_1/AUDIT.md) · [原题与文献核查](audit.md)

Left to Solve 于 11 月 28 日将原始编号登记为已在别处解决。两种官方领取方式分别返回 `not_found` 和 `not_found_or_already_formalized`。原题没有这次工作的官方验证回执。[撤题登记](https://github.com/lefttosolve2/open-math-agents/blob/main/data/settled_elsewhere/libraries.json) · [仍可查询的第三方目录](https://isitsolved.com/longlist/IIS-L-23697)

## 独立复核

按每个能级和逐轮总数序列分组，用编码次序将两组中的第 (k) 个构形配对，也可构造可逆映射。Lean 4.33.1 已在本地验证这个映射保持总高度和从第一轮起计的加权倒塌数。最终定理 `SplitSandpile.height_wtopple_bijection` 的公理审计仅列出 `propext`、`Classical.choice`、`Quot.sound`。逐轮局部算法的正确性另见上面的书面评审。[Lean 构造与定理](RankBijection.lean)

固定 Lean 4.33.1 已从实际构形和两种倒塌次序的定义验证全部规模的逐轮分布等式，以及能级与延迟的联合分布等式。两条定理仅依赖 Lean 的三个标准公理。逐构形的显式映射另见手证和正反向运行的 Python 实现。[Lean 最终定理](LeanResult.lean) · [内核审计](kernel-audit.txt)

- `python local_bijection.py --max-total 9` 检查 258,563 个常返构形的正反变换、单射性、能级及逐轮总数。[双射实现](local_bijection.py)
- `python profile_certificate.py --max-total 9 --max-edge 16` 对 1,056,723 个排序稳定构形检查逐类计数，并独立比较 256 项局部多项式恒等式。[计数脚本](profile_certificate.py)
- 还有独立按邻接表逐粒发放的实现，直接重放沙堆动力学。[独立物理模拟](audit_profiles.py)
- 研究早期固定团大小并对独立集大小求和，已在整数三元多项式环验证到团大小 12，最后一次的共同分母次数 91，ITC 分子有 1,025,677 项。早期手稿反映当时的研究进度，正文及本页记录最终结论与在先工作。[早期推导](earlier-approach/paper.tex) · [符号核验程序](rational_check.py)
