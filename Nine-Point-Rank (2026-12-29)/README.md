# The minimum rank of a nine-point incidence matrix

九点关联矩阵的最小秩

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. This work has not undergone peer review. The Annals of Mathematics header comes from the typesetting template.

本文为 AI 生成的独立预印稿，尚未经同行评审。页眉来自《数学年刊》的排版模板，本稿未在该刊发表。

| English | 中文 |
|---|---|
| [Standard · 4 pp.](./Nine-Point-Rank_Std_en.pdf)<br>[Short · 2 pp.](./Nine-Point-Rank_Short_en.pdf) | [Standard · 4 pp.](./Nine-Point-Rank_Std_zh-cn.pdf)<br>[Short · 2 pp.](./Nine-Point-Rank_Short_zh-cn.pdf) |

## Result and assumptions · 结论与假设

A binary matrix of order nine with row and column sums three and distinct row intersections of size at most one has rational rank at least seven. Three parallel classes in the affine plane of order three give equality. The standard editions characterize equality using the graph of disjoint triples.

九阶零一矩阵的行列和均为三且任意两条不同行的支撑交集至多含一个元素时，有理秩至少为七。三阶仿射平面中的三组平行线达到下界。标准版还利用三元组不相交图刻画了取等条件。

## Proofs · 证明

`Nine.lean` refutes the proposed existence of a rank-six matrix. OpenGoat accepted the refutation. `RankSeven.lean` verifies a rank-seven example separately. The graph characterization is a paper proof.

`Nine.lean` 排除了秩为六的可能，平台已通过这一反证。`RankSeven.lean` 单独核验秩为七的实例。图论刻画为纸笔证明。

| Problem · 题目 | File · 文件 | Declaration · 定理 | Check · 验证 |
|---|---|---|---|
| [abbf20f26441](https://opengoat.com/desk?cause=pnp&task=abbf20f26441c10708f719af11a9f167c2b81b8c76b288fd033fef0571463d32)<br>Exclusion of rank six · 排除秩六 | [Nine.lean](./Nine.lean) | `OG.S95c8bc771f34d1ad38123302da7512c4` | Accepted refutation · 反证通过 |
| Supplement · 补充 | [RankSeven.lean](./RankSeven.lean) | `CubicIncidence.attainable` | Local · 本地 |

The main file matches the OpenGoat task receipt from 29 December 2026. Its SHA-256 is `fd78fefdc7834fa99e49e0699b5af543a7dd7d7832bff02f39438cec11d89710`. The verdict `refuted` concerns the specified Lean statement only. The supplement was verified separately.

主文件的内容与 2026 年 12 月 29 日 OpenGoat 的回执一致。平台裁定只覆盖原题的 Lean 声明。补充文件在本地单独验证，未提交平台。

## Reproduction · 复核

Use the OpenGoat P vs NP judge image with Lean 4.36.0 and Mathlib. Run the two checks independently from this directory. The image digest is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

使用含 Lean 4.36.0 和 Mathlib 的 OpenGoat 判题镜像，在本目录逐个复核。

~~~sh
og lean Nine.lean --hub pnp --warnings
og lean RankSeven.lean --hub pnp --warnings
~~~

The listed declarations use only standard Lean axioms. 所列声明的公理依赖均限于 `propext`、`Classical.choice` 和 `Quot.sound`。
