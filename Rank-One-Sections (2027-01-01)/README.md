# A sharp parameter bound for rank-one sections of linear matrix families

线性矩阵族的低秩截面与最优参数界

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 1 January 2027

Independent AI-generated preprint. This work has not undergone peer review. The Annals of Mathematics header comes from the typesetting template.

本文为 AI 生成的独立预印稿，尚未经同行评审。页眉来自《数学年刊》的排版模板，本稿未在该刊发表。

| English | 中文 |
|---|---|
| [Standard · 5 pp.](./Rank-One-Sections_Std_en.pdf)<br>[Short · 4 pp.](./Rank-One-Sections_Short_en.pdf) | [Standard · 4 pp.](./Rank-One-Sections_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Rank-One-Sections_Short_zh-cn.pdf) |


## Result and assumptions · 结论与条件

Over an algebraically closed field, every linear family of $(m+1)\times(n+1)$ matrices in $p$ parameters admits a **nonzero parameter** giving rank at most one exactly when $p>mn$. A zero matrix at a nonzero parameter counts. For $3\times3$ matrices, five parameters suffice and four can fail.

在代数闭域上，每个含 $p$ 个参数的 $(m+1)\times(n+1)$ 线性矩阵族都能在某个**非零参数**处达到秩至多一，当且仅当 $p>mn$。允许该参数处的矩阵为零。对于三阶矩阵，五个参数足够，四个参数可能不够。

For the upper bound a parametrization $z_{ij}=x_i y_j$ produces a chain of prime ideals of length $p+m+n+1$. If the origin were the only solution, the Nullstellensatz and Krull’s height theorem would bound that length by $(m+1)(n+1)$. Below the threshold, take adjacent differences $E_{i,j+1}-E_{i+1,j}$ on distinct cells. The two endpoints of the first active antidiagonal give a nonzero minor of order two over any field.

对上界，参数化 $z_{ij}=x_i y_j$ 给出长度为 $p+m+n+1$ 的素理想链。若原点是唯一解，零点定理与克鲁尔高度定理会给出链长上界 $(m+1)(n+1)$。当参数数目不足时，在不同格点选取相邻差 $E_{i,j+1}-E_{i+1,j}$。第一条有非零参数的副对角线的两个端点给出非零二阶子式，这一步对任意域成立。

The complex dimension bound is the two-factor case of [Parthasarathy, Theorem 1.5](https://arxiv.org/abs/quant-ph/0405077). The example uses the two-factor version of [Bhat’s difference construction](https://arxiv.org/abs/quant-ph/0409032). The ring-theoretic ingredients are [the Nullstellensatz](https://stacks.math.columbia.edu/tag/00FV) and [Krull’s height theorem](https://stacks.math.columbia.edu/tag/0BBZ).

复数域上的界来自 Parthasarathy 定理的双因子特例。反例采用 Bhat 差分构造的双因子形式。上述链接给出文献与所用的两个交换代数定理。

## Proof files · 证明文件

The proof uses vanishing minors for the rank condition. The general equivalence and the five-variable adjugate conclusion are both formalized.

用二阶子式消失表述低秩条件。一般充要条件与原题五变量的伴随矩阵结论均已形式化。

| Level 2 task · 二级题 | Lean file · 文件 | Original declaration · 原题定理 |
|---|---|---|
| [f7abfb5106db](https://opengoat.com/desk?cause=pnp&task=f7abfb5106db2acccd65b4a9f0faa48ecb1f810b0618d87dfdd8b6ca7d3ccfee) | [RankOneSections.lean](./RankOneSections.lean) | `OG.S7f6edb2e21f7f94b44213baf8bc77eb1` |

## Local verification · 本地复核

The linked statements were archived on 29 December 2026. These independent solutions compiled without warnings on 1 January 2027 in the offline OpenGoat judge image. They have no official task-pack check, submission, platform verdict or credit. Other solutions to a question may have their own platform status.

题面取自 2026 年 12 月 29 日的公开记录。本目录为独立解答，2027 年 1 月 1 日在离线的 OpenGoat 判题镜像中零警告编译通过。本批没有正式题包判题、平台提交、审核结论或积分。同题其他解答的状态与本目录无关。

Lean 4.36.0 · [Mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

`images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`

Run the following in this directory with the compiled Mathlib libraries on `LEAN_PATH`. Each file is checked in a fresh Lean process.

将已编译的 Mathlib 库加入 `LEAN_PATH` 后，在此目录分别运行以下命令。每份证明使用独立的 Lean 进程。

~~~sh
lean -j2 RankOneSections.lean
~~~

To inspect dependencies, append the corresponding commands to a copy of each file. Each listed declaration reported only `propext`, `Classical.choice` and `Quot.sound`.

将下列指令附在相应文件副本末尾即可复核公理依赖。所列声明均只依赖上述三项标准公理。

**RankOneSections.lean**

~~~lean
#print axioms RankOneSection.chain_bound
#print axioms RankOneSection.prime_step
#print axioms RankOneSection.small_solution
#print axioms RankOneSection.exists_small
#print axioms RankOneSection.differences_avoid
#print axioms RankOneSection.threshold
#print axioms OG.S7f6edb2e21f7f94b44213baf8bc77eb1
~~~

[AI4Math](../README.md) · [中文目录](../README.zh-CN.md)
