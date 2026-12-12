# 从图论命题读到 Lean 证明

[主文件](HobbsSolution.lean) 从 `Local.of_assembly Line.assemble` 得到 `Hobbs.hobbs`，再把它写成直接量化顶点、邻点和简单环的 `Hobbs.claw_free_power_cycle`。字母 A 到 I 沿用早期中文研究稿的分节。下面按推理顺序给出可在源码中搜索的定理名。

## 先看最后的矛盾

反设没有二幂长简单环。A 把图压缩成非空带权三次图，记顶点数为 \(N\)，边数恰好是 \(3N/2\)。在同一顶点集上逐层删边，始终保留权为 1 的边。每层的目标是让所有剩下的环都比本层阈值重。最后阈值达到 \(2N\)，图中已经没有环。

设初始两步删边数分别由 \(s,r\) 控制。E、F、G 给出

\[
  12s\le N,\qquad 17r+6s\le 3N,\qquad
  s+r\le\frac{47}{204}N .
\]

剩下的层从 \(p=32\) 开始。C、D、H 给出从 \(p\) 过渡到 \(2p\) 的删边数 \(d_p\) 满足 \((p-2)d_p\le4N\)。在 [Deletion.lean](Hobbs/Deletion.lean) 中，`finite_tail` 用有限归纳估计余项，`tail_to_forest` 单列前两项，得到后续总删边数严格小于 \(2614N/10000\)。由于

\[
   \frac{47}{204}+\frac{2614}{10000}<\frac12 ,
\]

所得森林还有超过 \(N\) 条边，矛盾。这就是 `obstruction` 的计数依据。Lean 对所有这些不等式使用整数运算。

## A、B　原图与带权图

四环本身已给出 \(k=2\)，所以只需在没有四环时压缩。无爪和最小度限制了每个邻域的结构。一个压缩顶点代表一个三角形。两三角形共享一个顶点时给它们之间的边赋权 1，借助三角形外的一条边连接时赋权 2。每个三角形的三个角对应三条关联边。

- [Triangles.lean](Hobbs/Triangles.lean) 与 [Ports.lean](Hobbs/Ports.lean) 建立这个图。`Tri.cubic` 给出三次性。
- [Lifting.lean](Hobbs/Lifting.lean) 中的 `Tri.Lift.interval` 把带权图中的环提升为原图中的简单环。设环的权长为 \(m\)，边数为 \(h\)，权一弦数为 \(q\)。在各三角形上改走两条边可以增加长度。两个位置若争用同一个第三角，只保留一个位置。可实现的原图环长包含 \([m,m+h-q]\) 中的所有整数。`Tri.avoids` 把反设转化为这些区间避开二幂。
- [Layers.lean](Hobbs/Layers.lean) 的 `Keeps` 同时要求取子图并保留全部权一边。这样幸存环的权一弦不变。`High G w p` 表示每个环的权长都严格大于 \(p\)。[FirstGap.lean](Hobbs/FirstGap.lean) 和 [SecondGap.lean](Hobbs/SecondGap.lean) 给出随后要用的两个禁区间。

A 的压缩与提升思路沿用早期研究稿注明的来源 [erdos-sweep 与 Sanjay Keerthan 的预印本 iis:2612.00779v3，定理 3](https://isitsolved.com/journal/2612.00779/power-of-two-cycles-in-claw-free-graphs-cubic)。在此项目中，压缩、三次性与提升区间均有本地 Lean 证明。

## C　从短环并集控制全部环

取 \(p=2^k\)，其中 \(k\ge3\)，并设当前图满足 `High` 和 `Keeps`。权长 \(m\) 满足
\[
 m\le2p\Longrightarrow 3m<4p,\qquad
 m\le4p\Longrightarrow 3m<8p.
\]
[ShortForest.lean](Hobbs/ShortForest.lean) 中的 `shortPart` 取所有权长至多 \(2p\) 的环的边并集，保留孤立点。并集里还可能出现由多个短环拼出的其他环，对这些环也必须给出上界。

[VerifiedMiddle.lean](Hobbs/R2/VerifiedMiddle.lean) 中，`Cluster.build_connected` 构造每个非平凡连通分支的生成过程。`Cluster.kept_ring` 证明整个并集中的每个环都满足 \(3m<8p\)。紧随其后的 `Cluster.generated` 用模 2 标号给出生成性质的对偶表述。`Local.of_component` 把这些结果打包为后续局部证明使用的 `Piece`。

## E、F、G　初始两层

1. **E 的标记计数。** [MarkedCut.lean](Hobbs/MarkedCut.lean) 按顶点集给权长至多 16 的环编号，排除重复计数。这些环是五环或六环。在 [VerifiedMiddle.lean](Hobbs/R2/VerifiedMiddle.lean) 中，`Expansion.weighted_few_marks` 给出 \(12s_5+14s_6\le N\)，`Expansion.few_marks` 给出全局所需的 \(12s\le N\)。这里 \(s=s_5+s_6\)。
2. **F 的删边选择与相交。** `Forks.select` 选取实际要删的权二边。`Forks.middle_local` 把删边后权长至多 32 的环并集与标记的接触，化成对局部连通图中互不相交顶点集的计数。
3. **G 的局部估计。** `MiddleGraph.History.recognized` 由初始的三条路径和逐次添耳的过程归纳，检查同一条路径上出现两个分割点及路径方向等情形。符号模板把许多路径长度同时处理。[TMachine.lean](Hobbs/R2/TMachine.lean) 列出 12 个模板，`TVerify00` 至 `TVerify09` 核查 157 项扩展。[TSafe.lean](Hobbs/R2/TSafe.lean) 的 `recognized_safe` 把模板转成所需上界。再由 `MiddleGraph.table_budget`、`Local.middle_complete` 和 `Local.of_large` 接回全图。这里采用符号归纳，早期单独枚举的 6,443 类图没有作为公理输入。

## D　直接证明经过各端点的闭走上界

手稿 D 用平面嵌入研究最长环外的分支。最终推理需要的是长度与圈秩之间的不等式。本项目直接构造满足该不等式的闭走，**没有单独证明手稿 D 的平面嵌入命题**。

在 [VerifiedLast.lean](Hobbs/R2/VerifiedLast.lean) 中，`RimRules.line_rules` 从最长加权环删去环边后得到 `Line.Rules`。环上的顶点成为端点。对一个连通分支 \(F\)，设端点集为 \(T\)，其大小至多 4，\(p\) 为偶数。还需要 `Rules` 列出的次三次、端点度数、单边删除后的可达性、路径权长上界和环长条件。`Line.Rules.budget` 证明存在访问所有端点的闭走 \(Q\)，满足

\[
  2\,\operatorname{length}(Q)
   +(p+2)(|E(F)|+1-|V(F)|)\ \le\ 4|E(F)|.
\]

这里 `length` 数走过的边，重走也计数。选取最长路时用的 `route` 才是权长。这个辅助闭走允许重复顶点。原题最后仍由 A 的提升定理给出简单环。

- `Line.Assemble.budget` 对边数归纳。取权长最大的端点间简单路 \(P\)，删去路边。`Step.contact_bound` 证明每个子分支至多有三个接触点。若它含有 \(P\) 外的旧端点，至多有两个接触点。子问题仍然至多有四个端点。
- `Step.colours` 把子分支分成两组，使同组接触点不交错，并阻止含有外部旧端点的分支被同组分支严格包围。
- `Step.ticket` 把递归得到的闭走分段。`Step.journey` 在每组沿 \(P\) 拼接。用 [VerifiedRim.lean](Hobbs/R2/VerifiedRim.lean) 中的 `Boundary.ring_of_once` 从某条边恰走一次的闭走中抽出简单环，再利用环长下界控制计数。
- `Line.path_edges` 和 `Line.path_rank` 逐项核算边数与圈秩。`Step.unite` 与 `Step.budget` 合并两个方向的走法，`Line.assemble` 完成归纳步骤。`RimRules.higher_tours` 把结果交给 H。

## H　任意大尺度的圈秩

[VerifiedRim.lean](Hobbs/R2/VerifiedRim.lean) 处理最长环以及各分支在环上的接触次序。`RimWord.Encoding.phase_ring` 构造所需的环。`RimWord.Encoding.realized` 证明从图中读出的量满足 [HRules.lean](Hobbs/R2/HRules.lean) 定义的十类约束。

[WTable.lean](Hobbs/R2/WTable.lean) 有 840 行。标记为 `false` 的 447 行仅凭必要条件就被排除。标记为 `true` 的 393 行要在完整布局违反目标不等式时才能用来推出矛盾。删去一些分支做投影时不允许任意沿用后一种假设。`WData0` 至 `WData6` 和 `RimWord.represented`、`RimWord.coverage` 核查任意合法圆周次序的覆盖性。`HBatch00` 至 `HBatch20` 中的反证由 [HVerified.lean](Hobbs/R2/HVerified.lean) 的 `Model.refuted` 汇总。

对顶点数为 \(v\)、边数为 \(e\) 的非平凡连通分支，上述证明得到 \((p+2)(e+1-v)\le4e\)。用 \(r=e+1-v\) 表示圈秩，就有 \((p-2)r\le4(v-1)\)。把各分支相加，即得这一层的删边上界。

`Local.displays_complete`、`Local.large_of_tours` 和 `Local.of_tours` 把 H 与其余各节连接。`Local.of_assembly` 在 [VerifiedLast.lean](Hobbs/R2/VerifiedLast.lean) 中用 D 的结果消去最后的条件。有限表约束的是局部结构或圆周次序，图的阶数和二幂指数均无预设上限。

## I　把局部估计用于实际删边

[ShortForest.lean](Hobbs/ShortForest.lean) 的 `actual_layer` 从短环并集的生成森林构造下一层子图。`Local.of_local` 把初始和后续局部估计带回 [Deletion.lean](Hobbs/Deletion.lean) 的 `reduction`，排除开头给出的删边计数矛盾。最终的 [HobbsSolution.lean](HobbsSolution.lean) 没有保留任何关于压缩、计数、覆盖或闭走的额外假设。
