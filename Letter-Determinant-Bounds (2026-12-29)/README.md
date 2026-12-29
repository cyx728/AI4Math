# Coefficient mass and signs in letter determinants

字母行列式的系数总量与符号

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 3 pp.](./Letter-Determinant-Bounds_Std_en.pdf)<br>[Short · 3 pp.](./Letter-Determinant-Bounds_Short_en.pdf) | [Standard · 3 pp.](./Letter-Determinant-Bounds_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Letter-Determinant-Bounds_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

For a determinant with variables or zero as entries, the sum of the absolute coefficients is at most the number of supported permutations and has the same parity. Separately, the specified six-letter factorization and rowwise sign condition imply vanishing modulo the given prime.

矩阵元素取变量或零时，行列式的系数绝对值之和至多为非零置换对角线的条数，二者奇偶性相同。另在指定的六个字母分解和行内符号条件下，行列式的符号取值模给定素数为零。

## Verification · 验证范围

`CoefficientMass.lean` checks the six-letter bound. `MassParity.lean` verifies the congruence for arbitrary alphabets. `RowParity.lean` verifies the nonunit conclusion under the factorization and evaluation hypotheses. The note proves the cancellation formula by counting.

`CoefficientMass.lean` 验证六个字母下的上界。`MassParity.lean` 对任意字母集合验证奇偶性。`RowParity.lean` 在分解和求值假设下证明对应剩余类不是单位。文中另以计数证明抵消量公式。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [04eb645e1113](https://opengoat.com/desk?cause=pnp&task=04eb645e1113cf777d9c728be9aeac3bf306923474c48933236ba914dc013e8e)<br>字母行列式的系数绝对值之和受非零置换对角线数控制 | [CoefficientMass.lean](./CoefficientMass.lean) | `OG.Sfb11a35f7292215129f4a479887c8842` |
| [a0331170509a](https://opengoat.com/desk?cause=pnp&task=a0331170509a969d69a41ac6012ff13ce4b302f54fd066312267d8e5b279674f)<br>行内符号一致时行列式在模素数下为零 | [RowParity.lean](./RowParity.lean) | `OG.S5c56bbd3a306e35fcd269f912c9fefa3` |
| Supplement · 补充 | [MassParity.lean](./MassParity.lean) | `LetterParity.evalOnes`<br>`LetterParity.parity` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `CoefficientMass.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean CoefficientMass.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
