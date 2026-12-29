# Products of linear forms for elementary symmetric polynomials

初等对称多项式的线性式乘积分解

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 4 pp.](./Symmetric-Polynomial-Products_Std_en.pdf)<br>[Short · 3 pp.](./Symmetric-Polynomial-Products_Short_en.pdf) | [Standard · 3 pp.](./Symmetric-Polynomial-Products_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Symmetric-Polynomial-Products_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

Over the rationals, the second elementary symmetric polynomial in $`n\ge1`$ variables needs exactly $`n-1`$ products of affine forms. The upper bound groups terms by their larger index. A common kernel gives the lower bound even with arbitrary constants. Mixed finite differences exclude a single product of three affine forms for the four-variable cubic.

在有理数域上，$`n\ge1`$ 个变量的二阶初等对称多项式恰需 $`n-1`$ 个仿射式乘积。按较大下标分组给出上界，公共核向量给出允许任意常数项时的下界。混合有限差分还排除了四变量三阶初等对称多项式的单项三因子仿射分解。

## Verification · 验证范围

Nine problem files cover dimensions four through six, including the cubic obstruction and a rank-three counterexample with six nonzero columns and zero diagonal. `OptimalCount.lean` proves the square identity, the upper formula and the affine lower bound in all finite dimensions over the rationals. The ordered-field extension is in the paper.

九份题目文件涉及四至六维情形，包括三次式的不可分解性和一个对角元全为零、六列均非零的秩三反例。`OptimalCount.lean` 给出任意有限维数下有理数域上的平方和恒等式、上界公式及仿射下界。其他有序域的推广见正文。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [f4329d560356](https://opengoat.com/desk?cause=pnp&task=f4329d560356899c9ee2512922df8f94128cd28942b52e1b974639c6484bded5)<br>四变量二次对称式的三个乘积分解 | [ThreeProducts.lean](./ThreeProducts.lean) | `OG.Sdeda985242516f503685aa14865fd36c` |
| [eb9db2674273](https://opengoat.com/desk?cause=pnp&task=eb9db2674273900e5590229a4885ecdab8da08e6c19a0bf98891cec21e2fc2a2)<br>五变量二次对称式的四个乘积分解 | [FourProducts.lean](./FourProducts.lean) | `OG.Sbebb855d4e6ec05e40e13c6e0040541d` |
| [a5544c7bb573](https://opengoat.com/desk?cause=pnp&task=a5544c7bb573cae41f8ebf017d0e5e1d11472c11ac34ba21c3cd6c8caad11689)<br>四变量二次对称式与平方和的恒等式 | [SquareIdentity.lean](./SquareIdentity.lean) | `OG.S7f672c9ca0a8b2538808ccb204397e94` |
| [081e38a7b55b](https://opengoat.com/desk?cause=pnp&task=081e38a7b55b1a957e45e0894baaab1de63f5191fe65142c23ec15ef52a97097)<br>四变量二次对称式不能写成两个线性式乘积之和 | [FourVariables.lean](./FourVariables.lean) | `OG.Scac9e76dd9776a30feccf7d2b31ad9f0` |
| [660a4523a9fa](https://opengoat.com/desk?cause=pnp&task=660a4523a9faed5a1187ad880fdb18027e94c0528c781ebf72ebbf67cdd9780d)<br>五变量二次对称式的三个乘积不足以表示原式 | [FiveVariables.lean](./FiveVariables.lean) | `OG.S4f798de896b3ec6768b03675aaea3d97` |
| [e9bd17f7dbcc](https://opengoat.com/desk?cause=pnp&task=e9bd17f7dbcc33105aec3d8f0ed7bc1ec7929f13819f7608dbc61e443028d8af)<br>六变量二次对称式的四个乘积不足以表示原式 | [SixVariables.lean](./SixVariables.lean) | `OG.S7306de8544a801dbb855c008d46f3de7` |
| [b272cdb9ceaa](https://opengoat.com/desk?cause=pnp&task=b272cdb9ceaa41da3a1ed4ec72f237ff19e5bc1bcd4fea4ce4b02e68f1259db0)<br>四变量情形加入常数项仍需至少三个乘积 | [AffineProducts.lean](./AffineProducts.lean) | `OG.S070f057dd0f820b97715017ce8da736d` |
| [186280d144ef](https://opengoat.com/desk?cause=pnp&task=186280d144ef1508a73c9652f7efa827851033f20d902bc1baf1b331da8db9f2)<br>四变量三次对称式不能分解为三个仿射式之积 | [CubicTranslation.lean](./CubicTranslation.lean) | `OG.Sb1c53f94d8e1a9e5112177ec9fc9780a` |
| [5b2261a3020f](https://opengoat.com/desk?cause=pnp&task=5b2261a3020fe164c949068010c62d69dbbb5c79302d8d8360fa41c15e5b3dc8)<br>秩三对称矩阵的六列反例 | [ZeroDiagonal.lean](./ZeroDiagonal.lean) | `OG.Scc1fa6121ca22f9f2001c5d13af68ba9` |
| Supplement · 补充 | [OptimalCount.lean](./OptimalCount.lean) | `SymmetricProducts.squareIdentity`<br>`SymmetricProducts.upper`<br>`SymmetricProducts.lower` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `ThreeProducts.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean ThreeProducts.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
