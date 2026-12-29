# Signed maximal minors and three boundary rows

带符号最大子式与三个边界行

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 5 pp.](./Signed-Boundary-Minors_Std_en.pdf)<br>[Short · 4 pp.](./Signed-Boundary-Minors_Short_en.pdf) | [Standard · 4 pp.](./Signed-Boundary-Minors_Std_zh-cn.pdf)<br>[Short · 4 pp.](./Signed-Boundary-Minors_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

A common divisor of the column sums divides all differences of signed maximal minors of an integer matrix with one more row than column. For column sum three and boundary triple $`s(m,-1-m,1)`$ with $`s=\pm1`$, the stated degree conditions force $`m\equiv1`$ and $`n\equiv2`$ modulo three. Examples for 4, 7 and 10 use 8, 11 and 11 columns. A separate fifteen-column example has triple (1,1,1).

对行数比列数多一的整数矩阵，所有列和的公因子都整除任意两个带符号最大子式之差。若列和为三、三个边界行的和为二、其余行为三，边界三元组为 $`s(m,-1-m,1)`$，其中 $`s=\pm1`$，则模三有 $`m\equiv1`$、列数 $`n\equiv2`$。参数 4、7、10 的构造分别用 8、11、11 列。另一个十五列构造的边界三元组为 (1,1,1)。

## Verification · 验证范围

Three proofs give the divisibility and boundary conditions. Four proofs check explicit integer inverse certificates. The supplementary proof derives the signed sum and the restriction on the width. Minimal widths are open here.

三份证明给出整除及边界条件，四份证明核对显式整数逆矩阵。补充证明推导带符号子式求和公式及列数的同余限制。各参数下的最小列数仍待确定。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [cd6b36f438b9](https://opengoat.com/desk?cause=pnp&task=cd6b36f438b90b6e49779a76eed3d8aaaacfece814d478033735734ab5b5c2d1)<br>列和公因子整除带符号最大子式之差 | [ColumnDivisibility.lean](./ColumnDivisibility.lean) | `OG.Se128860fabadb17bd9a85c79d1fc5c98` |
| [030ba22608dd](https://opengoat.com/desk?cause=pnp&task=030ba22608dd9bbb63f8197afb9237986c7ef7df4da3d6d6ad5a07445018fe78)<br>三正则列条件给出的必要同余式 | [BoundaryNecessity.lean](./BoundaryNecessity.lean) | `OG.S910a0927789301d605e57d2774c2d1a6` |
| [daea6a2a1d5b](https://opengoat.com/desk?cause=pnp&task=daea6a2a1d5b16f75cd13e77ba956da0ceb93c3ec1cb134518fdabbfb8d1f1cc)<br>给定三个边界行时的模 3 条件 | [FixedBoundary.lean](./FixedBoundary.lean) | `OG.S2d002a7d4f00fc11d38ae6c42f90a98b` |
| [60c78c998e92](https://opengoat.com/desk?cause=pnp&task=60c78c998e92fe5dcba5f0cb4db1c05b226e90767ee0da7020f22c8a895026d9)<br>参数 4 的八列构造 | [ExampleFour.lean](./ExampleFour.lean) | `OG.Sa0dee0109dcc603a989b2e6087a05abb` |
| [a7254eb30e78](https://opengoat.com/desk?cause=pnp&task=a7254eb30e7812011cb91cc0c7af22bef0d08b42b81ab2388e1c9f6ed5d6f4d7)<br>参数 7 的十一列构造 | [ExampleSeven.lean](./ExampleSeven.lean) | `OG.Sd3ea33cf5726a10482c38a66b297242c` |
| [4f5a1a53d85e](https://opengoat.com/desk?cause=pnp&task=4f5a1a53d85eedbe05d165bc4e2dd9b952b7892a3d5307394561564e400016fa)<br>参数 10 的十一列构造 | [ExampleTen.lean](./ExampleTen.lean) | `OG.S1a36ea85c58d5ce7b5a29f17adf0d64b` |
| [50abf7b43d85](https://opengoat.com/desk?cause=pnp&task=50abf7b43d85f9a00279d9f1d748e3da3f1205119453d45859d1870f7cc4970b)<br>带交集约束的十五列构造及三个单位子式 | [FifteenColumns.lean](./FifteenColumns.lean) | `OG.S8c3fbd48acd269279ee236ad0c82e549` |
| Supplement · 补充 | [BoundarySum.lean](./BoundarySum.lean) | `SignedBoundary.annihilates`<br>`SignedBoundary.total`<br>`SignedBoundary.width` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `ColumnDivisibility.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean ColumnDivisibility.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
