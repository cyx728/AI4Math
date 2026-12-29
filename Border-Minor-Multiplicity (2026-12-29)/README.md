# A sharp multiplicity bound for four bordered minors

四个加边子式的零点重数锐界

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. This work has not undergone peer review. The Annals of Mathematics header comes from the typesetting template.

本文为 AI 生成的独立预印稿，尚未经同行评审。页眉来自《数学年刊》的排版模板，本稿未在该刊发表。

| English | 中文 |
|---|---|
| [Standard · 4 pp.](./Border-Minor-Multiplicity_Std_en.pdf)<br>[Short · 3 pp.](./Border-Minor-Multiplicity_Short_en.pdf) | [Standard · 4 pp.](./Border-Minor-Multiplicity_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Border-Minor-Multiplicity_Short_zh-cn.pdf) |

## Result and assumptions · 结论与假设

Four fifth-order minors of a fixed six-by-six monomial pattern share a four-by-four block. If at least one of D₂₀, D₄₀, D₄₃ is nonzero in ℤ[X], the common order at −1 is at most two. A matrix with entries 0, 1 and X attains two. The proof matches signed pairs of exponents using their first two power sums.

在给定的六阶单项式支撑上，四个五阶子式共用一个四阶块。若 D₂₀、D₄₀、D₄₃ 中至少一个在 ℤ[X] 中非零，四个子式在 −1 处的公共重数至多为二。一个仅含 0、1 和 X 的矩阵达到此界。证明利用两个幂和配对带符号的指数。

## Proofs · 证明

OpenGoat accepted the upper bound in `MinorBound.lean`. The independent witness in `SharpProof.lean` verifies both divisibility by the square and failure of divisibility by the cube for D₄₀.

平台通过了 `MinorBound.lean` 中的上界证明。独立构造 `SharpProof.lean` 核验四个子式都被平方整除，且 D₄₀ 不能被立方整除。

| Problem · 题目 | File · 文件 | Declaration · 定理 | Check · 验证 |
|---|---|---|---|
| [09e5a8b6df52](https://opengoat.com/desk?cause=pnp&task=09e5a8b6df52d0edc63c08363e517c093b106779ea494e5f5dab46408a37b293)<br>Upper bound · 重数上界 | [MinorBound.lean](./MinorBound.lean) | `OG.S3247465bcc5b65ec32645a4bef656436` | Accepted proof · 证明通过 |
| Supplement · 补充 | [SharpProof.lean](./SharpProof.lean) | `OrderTwoExample.exactOrder` | Local · 本地 |

The main file matches the OpenGoat task receipt from 29 December 2026. Its SHA-256 is `88adf7880e68ab8db73eea265c08ac4a85f02ba5dd544062c4fad12cd961cf40`. The verdict `proved` concerns the specified Lean statement only. The supplement was verified separately.

主文件的内容与 2026 年 12 月 29 日 OpenGoat 的回执一致。平台裁定只覆盖原题的 Lean 声明。补充文件在本地单独验证，未提交平台。

## Reproduction · 复核

Use the OpenGoat P vs NP judge image with Lean 4.36.0 and Mathlib. Run the two checks independently from this directory. The image digest is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

使用含 Lean 4.36.0 和 Mathlib 的 OpenGoat 判题镜像，在本目录逐个复核。

~~~sh
og lean MinorBound.lean --hub pnp --warnings
og lean SharpProof.lean --hub pnp --warnings
~~~

The listed declarations use only standard Lean axioms. 所列声明的公理依赖均限于 `propext`、`Classical.choice` 和 `Quot.sound`。
