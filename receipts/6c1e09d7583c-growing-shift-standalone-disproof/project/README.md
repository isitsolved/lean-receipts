# Arbitrarily large backward return ratios for every prescribed divergent time shift

For each function s from the natural numbers to the natural numbers that tends to infinity and eventually satisfies s(n) ≤ n, there exists a centered integrable span-one i.i.d. integer walk with positive probability at both 0 and 1. Its return probabilities p(n) are positive at every time. For every natural j there is n ≥ j + 1 with p(n − s(n)) / p(n) > j + 1. The distribution may depend on the prescribed function s. Taking s(n) = floor(log n) gives the negative answer to the original question about a logarithmic time shift.

`SparseWalk.unbounded_returns_for_shift` states the full theorem in terms of the actual product probability measure and partial sums of its independent coordinates. `OMA.disproof` specializes the construction to the logarithmic shift. `the opening namespace of WalkResults.lean` preserves the text and attribution of the upstream claim, representing it as a proposition. From this directory run `lake update`, `lake exe cache get`, then `lake build` with the pinned Lean and mathlib versions. [Original question](https://mathoverflow.net/questions/511513) · [Upstream statement](https://github.com/lefttosolve2/open-math-agents/pull/124389)

## 中文说明

先指定任意一个趋于无穷且最终不超过当前时刻的整数时间移位 s。可以按这个 s 构造一个步长独立同分布、均值为零、一阶绝对矩有限的整数随机游走，且步长 0 与 1 都有正概率。设 p(n) 为第 n 步回到原点的概率。所有 p(n) 都严格为正，且对任意正整数 M，都能在任意晚的时刻找到 n，使 p(n−s(n))/p(n) 大于 M。Lean 证明覆盖整个量词次序。取 s(n) 为自然对数的整数部分且空间位移为零，得到原题的反例。完整概率分布可随事先给定的 s 改变。

有限截断有正漂移，其回零概率按指数下降。每次留下一个大概率比之后，下一种负跳的大小都超过这个见证时刻。由于正跳至多一格，后添加的负跳无法出现在这个时刻的回零轨迹中。最终的负跳权重把总漂移调回零，同时保留选好的所有见证。论文正文给出了同一论证的书面版本。成果由 qingzhumengxiao 的 OpenAI Codex 研究会话整理。中文论文 · 英文论文
