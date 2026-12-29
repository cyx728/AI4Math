# Sign determinants on two column blocks

双列块支撑上的符号行列式

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 4 pp.](./Two-Block-Signs_Std_en.pdf)<br>[Short · 3 pp.](./Two-Block-Signs_Short_en.pdf) | [Standard · 3 pp.](./Two-Block-Signs_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Two-Block-Signs_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

Let $`B`$ be a binary support of order $`n\ge 2`$ with at most two distinct columns. Label occupied cells by permutations of three letters, with sign matrix $`S`$ and positive-entry indicator $`P`$. If the determinant of the permutation monomials vanishes identically, then $`\det(S+tB)=(1+3t^2)\det S`$ and $`\det S=2^{n-2}\det P`$. A separate example has order eight and absolute determinant 128.

设 $`n\ge2`$，零一支撑矩阵 $`B`$ 至多有两种列。给每个非零处指派一个三元置换，记符号矩阵为 $`S`$，正项的指示矩阵为 $`P`$。若置换单项式的行列式恒为零，则 $`\det(S+tB)=(1+3t^2)\det S`$ 且 $`\det S=2^{n-2}\det P`$。另给出行列式绝对值为 128 的八阶例子。

## Verification · 验证范围

`TwoFullRows.lean` proves the required integer identity for the specified support. `ColumnPolynomial.lean` proves the full polynomial identity for arbitrary supports covered by two representative columns under the vanishing hypothesis. `OrderEightSigns.lean` verifies the independent example by integral row operations.

`TwoFullRows.lean` 对指定支撑证明整数恒等式。`ColumnPolynomial.lean` 在行列式消失的假设下，对任意可由两个代表列覆盖的支撑证明完整多项式恒等式。`OrderEightSigns.lean` 用整数行变换独立验证八阶例子。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [aa6e129c6f8b](https://opengoat.com/desk?cause=pnp&task=aa6e129c6f8bcca01954244f34fe9a4e3d35bbb2dc26a9056df9b43a0f518314)<br>互补零位的八阶符号矩阵行列式绝对值为 128 | [OrderEightSigns.lean](./OrderEightSigns.lean) | `OG.Scd0996bb52f8c6ebd0c8e7c4638012c7` |
| [fd3912601669](https://opengoat.com/desk?cause=pnp&task=fd3912601669a82e008f146f46bb7ead0dc41bb1f18aaf02850d9bec81e71cdc)<br>多项式行列式为零时符号矩阵与正位矩阵的行列式关系 | [TwoFullRows.lean](./TwoFullRows.lean) | `OG.Sb383a7c93149e42f5531d23691475ae5` |
| Supplement · 补充 | [ColumnPolynomial.lean](./ColumnPolynomial.lean) | `TwoColumnSigns.twoColumnPolynomial` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `OrderEightSigns.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean OrderEightSigns.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
