# Six single-variable tests for a determinant of order five

五阶行列式的六种单变量置零检验

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. This work has not undergone peer review. The Annals of Mathematics header comes from the typesetting template.

本文为 AI 生成的独立预印稿，尚未经同行评审。页眉来自《数学年刊》的排版模板，本稿未在该刊发表。

| English | 中文 |
|---|---|
| [Standard · 3 pp.](./Single-Variable-Masks_Std_en.pdf)<br>[Short · 2 pp.](./Single-Variable-Masks_Short_en.pdf) | [Standard · 3 pp.](./Single-Variable-Masks_Std_zh-cn.pdf)<br>[Short · 2 pp.](./Single-Variable-Masks_Short_zh-cn.pdf) |

## Result and assumptions · 结论与假设

Set all occurrences of one letter to zero in the specified five-by-five matrix, and all other letters to one. In order a, b, c, d, e, f the six determinants are −1, −1, 0, 0, 1, 0. A common quadratic factor in a, b and e explains the three singular cases.

在指定五阶矩阵中，把同一个字母的全部出现位置同时置零，其余字母取一。按 a、b、c、d、e、f 的顺序，六个行列式依次为 −1、−1、0、0、1、0。只含 a、b、e 的公共二次因子解释了三种奇异情形。

## Proofs · 证明

OpenGoat accepted the six rational tests in `SixValues.lean`. The separate `Factorization.lean` proves the determinant factorization and an identity for twice its quadratic factor over commutative rings.

平台通过了 `SixValues.lean` 对六种有理数特化的验证。补充文件 `Factorization.lean` 在含幺交换环上证明行列式分解，并把二次因子的两倍写成平方和。

| Problem · 题目 | File · 文件 | Declaration · 定理 | Check · 验证 |
|---|---|---|---|
| [5e087532594a](https://opengoat.com/desk?cause=pnp&task=5e087532594aa50fa92733e72d60fc5c130a5a7600f74188ceda034ff4237a03)<br>Rational specializations · 有理数特化 | [SixValues.lean](./SixValues.lean) | `OG.S404b788c5782b0c815ba70a83991109e` | Accepted proof · 证明通过 |
| Supplement · 补充 | [Factorization.lean](./Factorization.lean) | `MaskPolynomial.determinant`<br>`MaskPolynomial.squares` | Local · 本地 |

The main file matches the OpenGoat task receipt from 29 December 2026. Its SHA-256 is `61ac93bb3e69a8eafc5bc48e5465de2a755a4c50fded4dcf730540cc4bee7943`. The verdict `proved` concerns the specified Lean statement only. The supplement was verified separately.

主文件的内容与 2026 年 12 月 29 日 OpenGoat 的回执一致。平台裁定只覆盖原题的 Lean 声明。补充文件在本地单独验证，未提交平台。

## Reproduction · 复核

Use the OpenGoat P vs NP judge image with Lean 4.36.0 and Mathlib. Run the two checks independently from this directory. The image digest is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.

使用含 Lean 4.36.0 和 Mathlib 的 OpenGoat 判题镜像，在本目录逐个复核。

~~~sh
og lean SixValues.lean --hub pnp --warnings
og lean Factorization.lean --hub pnp --warnings
~~~

The listed declarations use only standard Lean axioms. 所列声明的公理依赖均限于 `propext`、`Classical.choice` 和 `Quot.sound`。
