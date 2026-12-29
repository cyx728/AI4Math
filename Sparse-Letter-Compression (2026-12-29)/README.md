# A support bound for compressed letter matrices

字母矩阵压缩的支撑下界

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 6 pp.](./Sparse-Letter-Compression_Std_en.pdf)<br>[Short · 5 pp.](./Sparse-Letter-Compression_Short_en.pdf) | [Standard · 6 pp.](./Sparse-Letter-Compression_Std_zh-cn.pdf)<br>[Short · 4 pp.](./Sparse-Letter-Compression_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

For order-five letter arrays with support rank two, impose the vanishing block and four independent coordinates on the balanced hyperplane. The minimum is 15 occupied cells for arrays with a matching, and 17 when the prescribed sign evaluation must be invertible. The latter example has absolute determinant 16.

五阶字母方阵的支撑秩为二，在指定超平面上满足子块恒为零与四坐标满射条件。若要求完美匹配，则最少占 15 格。若要求指定符号处可逆，则最少占 17 格，达到下界的例子在此处的行列式绝对值为 16。

## Verification · 验证范围

The three task files prove the matching step, the split for at most thirteen cells, and the obstruction to that split. The independent files `FifteenCells.lean` and `SeventeenCells.lean` prove both sharp bounds and verify the constructions. The signed proof includes a Lean kernel check of the 512 three-by-three sign matrices.

三个分题分别验证匹配步骤、至多十三格时的双块分解及其与压缩条件的矛盾。`FifteenCells.lean` 与 `SeventeenCells.lean` 分别证明两个最小值，并验证达到下界的构造。符号条件的证明包括由 Lean 内核完成的 512 个三阶符号矩阵核查。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [a3bea2d81fe3](https://opengoat.com/desk?cause=pnp&task=a3bea2d81fe3c7a74f40c19b57f49c589dcb873d596a240451e518d493baed41)<br>非零符号行列式给出非空置换对角线 | [SupportedMatching.lean](./SupportedMatching.lean) | `OG.Sfe1ac2be7bb5c9b05a31a4c613c82112` |
| [64c82f0c05f2](https://opengoat.com/desk?cause=pnp&task=64c82f0c05f209d4b0b2633a82ad7cb1431c451c89a539647a4659ca39010331)<br>秩二且至多十三格时的双块分解 | [SupportSplit.lean](./SupportSplit.lean) | `OG.Sf3ba0eef1364d8f70c9fd690dbe6fcd3` |
| [46ca71948acd](https://opengoat.com/desk?cause=pnp&task=46ca71948acd98e7972abec205b91da3fa994363b2d9518b3b8d4d216b69a74b)<br>双块支撑与四坐标满射不相容 | [CompressionObstruction.lean](./CompressionObstruction.lean) | `OG.Sf04591733b1cec8792ea137404ee0d8f` |
| Supplement · 补充 | [FifteenCells.lean](./FifteenCells.lean) | `SparseLetters.matchingOfSign`<br>`SparseLetters.twoBlocks`<br>`SparseLetters.noBlocks`<br>`SparseLetters.sampleSize`<br>`SparseLetters.sampleMatch`<br>`SparseLetters.sampleCompression`<br>`SparseLetters.sampleSingular`<br>`SparseLetters.lowerBound`<br>`SparseLetters.signedLowerBound`<br>`SparseLetters.leastSize` |
| Supplement · 补充 | [SeventeenCells.lean](./SeventeenCells.lean) | `SparseLetters.signedMatching`<br>`SparseLetters.seventeen`<br>`SparseLetters.signedSize`<br>`SparseLetters.signedDeterminant`<br>`SparseLetters.signedCompression`<br>`SparseLetters.leastSignedSize` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `SupportedMatching.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean SupportedMatching.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
