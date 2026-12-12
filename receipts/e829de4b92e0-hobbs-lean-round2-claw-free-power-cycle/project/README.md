# Hobbs 无爪图问题的 Lean 4 证明

**定理**　每个非空有限简单无爪图，只要最小度至少为 3，就含有一个长度为 \(2^k\) 的简单环，其中 \(k\) 为不小于 2 的整数。

证明适用于任意有限顶点数，允许图不连通，也允许两个三角形共享顶点。无爪条件表示图中没有诱导子图 \(K_{1,3}\)。一般的 Erdős 第 64 题允许诱导爪，仍在本项目范围之外。

## 先看哪一份文件

| 想核对的事项 | 文件和定理 |
| --- | --- |
| 原图上到底证明了什么 | [HobbsSolution.lean](HobbsSolution.lean) 中的 `Hobbs.claw_free_power_cycle` |
| 用 mathlib 的最小度、完全二部图和诱导嵌入直接表述题目 | [StatementCheck.lean](StatementCheck.lean) 中的 `HobbsAudit.hobbs_minDegree` |
| 证明如何衔接，手稿 C、D、E 用了哪些引理 | [证明导读](ProofGuide.zh.md) |
| 主定理的签名与公理 | [主定理输出](logs/04-statement.log) 和 [另一题面输出](logs/10-statement-check.log) |
| 重放与重编译 | [111 个模块的内核重放](logs/05-replay.log) 和 [干净目录的顺序构建](logs/09-clean-build.log) |
| English overview | [README.en.md](README.en.md) |

`Hobbs.claw_free_power_cycle` 只用 `[Finite V]`、`[Nonempty V]`、`SimpleGraph V` 及两个图论假设。它用 `Nat.card (G.neighborSet v)` 数邻点，用“任意三个互异的邻点中至少一对相邻”表述无爪。`HobbsAudit.claw_iff` 在 Lean 中证明此条件与不存在诱导嵌入 `completeBipartiteGraph (Fin 1) (Fin 3) ↪g G` 双向等价。第二套题面直接要求 `3 ≤ G.minDegree`，按 mathlib 的定义，空图的最小度为 0。

两套题面都要求以下结论。`W.IsCycle` 是 mathlib 的简单环谓词，`W.length` 数原图中经过的边。

```lean
∃ k : ℕ, 2 ≤ k ∧ ∃ (v : V) (W : G.Walk v v), W.IsCycle ∧ W.length = 2 ^ k
```

## 从源码复核

使用 [Lean 工具链](lean-toolchain)、Git、Lake 及 Python 3.12。验证脚本只用 Python 标准库。Lean 4.33.1 和 mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474` 已固定。压缩包不含编译产物或外部库。解压至空目录，从含有 `lakefile.toml` 的目录执行以下命令。

```sh
python -B -S -X utf8 Verify.py check
lake exe cache get
lake env python -B -S -u -X utf8 Verify.py build
lake env lean StatementCheck.lean
lake env python -B -S -u -X utf8 Verify.py replay
```

1. `check` 校验 [文件清单](SHA256SUMS.txt)，从 `HobbsSolution` 递归计算项目依赖，扫描常见证明占位符及绕过检查的指令。它只做文件检查。
2. `lake exe cache get` 为已固定版本准备外部依赖。首次运行需要联网，已有可用的同版本依赖和编译缓存时可以跳过。
3. `build` 按 [模块顺序](logs/modules.txt) 逐一调用 Lean，编译全部 111 个本地证明模块，最后打印结论和公理。用顺序构建控制内存占用。主定理构建完成后，也可单独运行 `lake env lean HobbsSolution.lean`。
4. `StatementCheck.lean` 从外部导入主证明，并核对用 mathlib 定义重述的题面。它不在主证明的依赖中。
5. `replay` 用 [ReplayLocal.lean](ReplayLocal.lean) 先导入外部依赖，确认主定理还不存在，再通过 `Lean.Environment.replay` 重放全部本地证明模块并在内核环境中查找最终定理。它复用工具链和外部库，未重放整个 mathlib。

可选命令 `python -B -S -X utf8 RebuildWitnesses.py` 在临时目录重新生成并比对 53 个 Lean 证书相关文件，比较时统一文本换行。G、H 中用到的覆盖性、约束从图上的推导以及有限证书的验证均写在 Lean 中。编译证明时不调用外部整数规划求解器。

## 核查说明

本地执行的 `#print axioms` 对 `Hobbs.hobbs`、`Hobbs.claw_free_power_cycle` 和 `HobbsAudit.hobbs_minDegree` 均只列出 `propext`、`Classical.choice`、`Quot.sound`。主证明没有 `sorry`、`admit`、自设公理或 `native_decide`。构建日志保留了 Lean 的风格检查警告。输入证书代码与日志不由主证明导入。

[重放日志](logs/05-replay.log) 对应本机原构建的 111 个模块。[重编译日志](logs/09-clean-build.log) 对应另一个起初没有任何 Hobbs 编译产物的目录，复用了固定的外部依赖。整理文档、增加题面核对文件和保存新日志时，文件清单总数会增加。两次验证所用的 111 份证明源码与最终交付逐一比对一致，详见 [交付核查](logs/11-package-check.log)。

本项目为 AI 辅助研究成果。D 节采用直接的组合计数证明，手稿中单独陈述的平面嵌入命题未在此项目中形式化。前期手稿中关于“仅完成部分 Lean 证明”的说明记录的是当时的进度。此包不作论文优先权、外部同行评议或平台接收的声明。
