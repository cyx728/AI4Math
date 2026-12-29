# Adjugates of outer products over commutative rings

交换环上外积矩阵的伴随矩阵

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. This work has not undergone peer review. The Annals of Mathematics header comes from the typesetting template.

本文为 AI 生成的独立预印稿，尚未经同行评审。页眉来自《数学年刊》的排版模板，本稿未在该刊发表。

| English | 中文 |
|---|---|
| [Standard · 3 pp.](./Outer-Product-Adjugates_Std_en.pdf)<br>[Short · 2 pp.](./Outer-Product-Adjugates_Short_en.pdf) | [Standard · 3 pp.](./Outer-Product-Adjugates_Std_zh-cn.pdf)<br>[Short · 2 pp.](./Outer-Product-Adjugates_Short_zh-cn.pdf) |

## Result and assumptions · 结论与假设

Every cofactor of an outer product of order at least three vanishes over a commutative ring. Each complementary submatrix is itself an outer product. In order two the adjugate is an outer product of two rotated vectors in reverse order and can be nonzero.

在含幺交换环上，三阶及以上外积矩阵的代数余子式全部为零。删去一行一列所得子矩阵仍是外积。二阶时，将两个向量分别旋转四分之一圈并交换次序便给出伴随矩阵的外积分解，此时伴随矩阵可以非零。

## Proofs · 证明

OpenGoat accepted `Adjugate.lean` for order three over any field. The supplementary `HigherOrder.lean` proves the ring version and the order-two formula. The perturbation identity is proved in the standard editions.

平台通过了 `Adjugate.lean` 中任意域上的三阶结论。补充文件 `HigherOrder.lean` 验证交换环上的推广与二阶公式。扰动恒等式的纸笔证明见标准版。

| Problem · 题目 | File · 文件 | Declaration · 定理 | Check · 验证 |
|---|---|---|---|
| [88a55dda5047](https://opengoat.com/desk?cause=pnp&task=88a55dda5047967aacfed93a566f728273f03ad4afd5f3ed6ec45ce39a342fca)<br>Order three over a field · 域上三阶情形 | [Adjugate.lean](./Adjugate.lean) | `OG.S7b283db131c58d3fcc3cec6172c1dcd3` | Accepted proof · 证明通过 |
| Supplement · 补充 | [HigherOrder.lean](./HigherOrder.lean) | `OuterCofactors.vanish`<br>`OuterCofactors.orderTwo` | Local · 本地 |

The main file matches the OpenGoat task receipt from 29 December 2026. Its SHA-256 is `a0c902577778802165a15ba6942e482b8ca63a7157389a2f3ff33d6c1d2ae0f3`. The verdict `proved` concerns the specified Lean statement only. The supplement was verified separately.

主文件的内容与 2026 年 12 月 29 日 OpenGoat 的回执一致。平台裁定只覆盖原题的 Lean 声明。补充文件在本地单独验证，未提交平台。

## Reproduction · 复核

Use the OpenGoat P vs NP judge image with Lean 4.36.0 and Mathlib. Run the two checks independently from this directory. The image digest is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

使用含 Lean 4.36.0 和 Mathlib 的 OpenGoat 判题镜像，在本目录逐个复核。

~~~sh
og lean Adjugate.lean --hub pnp --warnings
og lean HigherOrder.lean --hub pnp --warnings
~~~

The listed declarations use only standard Lean axioms. 所列声明的公理依赖均限于 `propext`、`Classical.choice` 和 `Quot.sound`。
