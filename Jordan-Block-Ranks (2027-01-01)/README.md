# A common rank formula for two polynomial block matrices

两族多项式分块矩阵的共同秩公式

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 1 January 2027

Independent AI-generated preprint. This work has not undergone peer review. The Annals of Mathematics header comes from the typesetting template.

本文为 AI 生成的独立预印稿，尚未经同行评审。页眉来自《数学年刊》的排版模板，本稿未在该刊发表。

| English | 中文 |
|---|---|
| [Standard · 4 pp.](./Jordan-Block-Ranks_Std_en.pdf)<br>[Short · 3 pp.](./Jordan-Block-Ranks_Short_en.pdf) | [Standard · 4 pp.](./Jordan-Block-Ranks_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Jordan-Block-Ranks_Short_zh-cn.pdf) |


## Result and assumptions · 结论与条件

The two six-by-six polynomial matrices in the paper share one rank formula. Substituting any $d\times d$ matrix $T$ over a field gives rank $4d+\operatorname{rank}((T^2-I_d)^2)$. For the specified Jordan block of size two at $-1$, each resulting matrix has order twelve and rank eight.

论文中的两个六阶多项式矩阵具有共同的秩公式。在任意域上代入 $d$ 阶方阵 $T$ 后，秩为 $4d+\operatorname{rank}((T^2-I_d)^2)$。原题取特征值为 $-1$ 的二阶若尔当块，所得两个十二阶矩阵的秩均为八。

Reordering the rows and columns exposes a leading four-by-four block with determinant $1$ or $-1$. Its inverse has integer polynomial entries. In both cases the remaining two blocks on the diagonal are $(T^2-I_d)^2$ and zero. The two-sided product identities give the rank inequalities in opposite directions. The discussion of larger Jordan blocks is a deduction in the standard editions.

重排行列后，左上角四阶块的行列式为 $1$ 或 $-1$，其逆由整系数多项式组成。消元后最后两个对角块均为 $(T^2-I_d)^2$ 与零块。两个方向的乘积恒等式分别给出相反的秩不等式。高阶若尔当块的讨论属于标准版的正文推论。

## Proof files · 证明文件

Each file proves its own matrix identity, the common rank formula and one rank-eight instance. The two files share auxiliary names and compile separately.

两个文件分别证明对应的矩阵恒等式、共同秩公式及一个秩为八的实例。文件含有同名辅助声明，须分别编译。

| Level 2 task · 二级题 | Lean file · 文件 | Original declaration · 原题定理 |
|---|---|---|
| [b6c710f8edc6](https://opengoat.com/desk?cause=pnp&task=b6c710f8edc652d3a7c65d8fbbe97cc04448628465a0e6bafc1ab93e57b6130e) | [FirstBlocks.lean](./FirstBlocks.lean) | `OG.S41f89d9587054f50f6b48c849299ef8f` |
| [bfd4f5e7bd6c](https://opengoat.com/desk?cause=pnp&task=bfd4f5e7bd6c0706063a87f96e29a37477acf2460cdb52751d83d9175911028e) | [SecondBlocks.lean](./SecondBlocks.lean) | `OG.S004bccf2ed0099082f59910fdf247d3e` |

## Local verification · 本地复核

The linked statements were archived on 29 December 2026. These independent solutions compiled without warnings on 1 January 2027 in the offline OpenGoat judge image. They have no official task-pack check, submission, platform verdict or credit. Other solutions to a question may have their own platform status.

题面取自 2026 年 12 月 29 日的公开记录。本目录为独立解答，2027 年 1 月 1 日在离线的 OpenGoat 判题镜像中零警告编译通过。本批没有正式题包判题、平台提交、审核结论或积分。同题其他解答的状态与本目录无关。

Lean 4.36.0 · [Mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

`images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`

Run the following in this directory with the compiled Mathlib libraries on `LEAN_PATH`. Each file is checked in a fresh Lean process.

将已编译的 Mathlib 库加入 `LEAN_PATH` 后，在此目录分别运行以下命令。每份证明使用独立的 Lean 进程。

~~~sh
lean -j2 FirstBlocks.lean
lean -j2 SecondBlocks.lean
~~~

To inspect dependencies, append the corresponding commands to a copy of each file. Each listed declaration reported only `propext`, `Classical.choice` and `Quot.sound`.

将下列指令附在相应文件副本末尾即可复核公理依赖。所列声明均只依赖上述三项标准公理。

**FirstBlocks.lean**

~~~lean
#print axioms BlockReduction.diagonal_rank
#print axioms BlockReduction.First.forward
#print axioms BlockReduction.First.backward
#print axioms BlockReduction.First.rank_formula
#print axioms OG.S41f89d9587054f50f6b48c849299ef8f
~~~

**SecondBlocks.lean**

~~~lean
#print axioms BlockReduction.diagonal_rank
#print axioms BlockReduction.Second.forward
#print axioms BlockReduction.Second.backward
#print axioms BlockReduction.Second.rank_formula
#print axioms OG.S004bccf2ed0099082f59910fdf247d3e
~~~

[AI4Math](../README.md) · [中文目录](../README.zh-CN.md)
