# Cubic phases and a nonsingular sign matrix

三次单位根相位与一个非奇异符号矩阵

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 5 pp.](./Cubic-Sign-Matrices_Std_en.pdf)<br>[Short · 4 pp.](./Cubic-Sign-Matrices_Short_en.pdf) | [Standard · 4 pp.](./Cubic-Sign-Matrices_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Cubic-Sign-Matrices_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

For the six-by-six pattern in OpenGoat finding `935889f7e634`, the rank over the complex numbers is exactly four for every cube root of unity and both coefficient values −1 and 2. The associated sign matrix has determinant −32. The example needs nonconstant phase labels. With both label lists constant, the rank hypothesis forces a zero sign determinant.

对 OpenGoat 记录 `935889f7e634` 给出的六阶矩阵，取任意三次单位根，系数取 −1 或 2 时，复数域上的秩都恰为四。对应符号矩阵的行列式为 −32。这个例子依赖非常数相位标号。若两个标号序列各自为常数，秩的上界就能推出符号矩阵奇异。

## Verification · 验证范围

The seven task proofs include an explicit factorization through four coordinates, the sign witness, the constant case and four general matrix lemmas. Two additional files check a nonzero minor and the determinant −32. The paper identifies the entries to which these calculations apply.

七份题目证明包含四维分解、符号矩阵实例、常数情形和四条矩阵引理。两份补充证明核对非零四阶子式和行列式 −32。具体条目与原矩阵的对应关系在正文中给出。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [1285b7b130cc](https://opengoat.com/desk?cause=pnp&task=1285b7b130ccbbc02a322b81f5281e8a255ee044b03bffa52795bce0a42a364c)<br>整数矩阵复化后秩至多 4 则行列式为零 | [CastSingular.lean](./CastSingular.lean) | `OG.Se3d09f0edb0b045f9510cd168d3e4dc5` |
| [390285b7f509](https://opengoat.com/desk?cause=pnp&task=390285b7f509b21362dd95b547e5e5d578455ec7ec220a29ee7505fd45d2c759)<br>秩至多 4 时全部五阶子式为零 | [VanishingMinors.lean](./VanishingMinors.lean) | `OG.S88e367561ebb0590c31daca78a8e2aad` |
| [251e10bcac7a](https://opengoat.com/desk?cause=pnp&task=251e10bcac7a2b5b4110b4bf14a59457792291d7db1aee9d43233777e8114bbf)<br>可逆对角行缩放保持秩 | [DiagonalRank.lean](./DiagonalRank.lean) | `OG.S7e6b90843f2fc35b49923f3541110c54` |
| [0e9daea61edc](https://opengoat.com/desk?cause=pnp&task=0e9daea61edcce588d2db87be60a571648ee75e2e666c38e8198952dd43e9ffd)<br>行列式对三项行组合的线性性 | [RowLinearity.lean](./RowLinearity.lean) | `OG.S2dc44ec83a8a62a11526de7ef634f842` |
| [184444bca11c](https://opengoat.com/desk?cause=pnp&task=184444bca11c48e8608bbf66d5c5d9964f82e76449b2d972817bb20c4adb5412)<br>相位标号为常数时符号矩阵奇异 | [ConstantPhases.lean](./ConstantPhases.lean) | `OG.S3a2fd836125756d1ae331dfd4b4909ff` |
| [2d1717e3cc08](https://opengoat.com/desk?cause=pnp&task=2d1717e3cc08e8de65db373c4e03896527cc5073cb263cd7e30c4ebc0182e2d0)<br>非恒定标号给出的六阶符号矩阵可逆 | [SignedWitness.lean](./SignedWitness.lean) | `OG.S8705352b635ac7715a2cb1c22a42223e` |
| [0f6862d30162](https://opengoat.com/desk?cause=pnp&task=0f6862d30162ec6f72c368e05351ece5d9a1b739266c1f28bb862d18f089f892)<br>三次单位根参数族的四维分解 | [PhaseFactorization.lean](./PhaseFactorization.lean) | `OG.S03d04e1e387ba4ac836990de5574a721` |
| Supplement · 补充 | [PhaseCorner.lean](./PhaseCorner.lean) | `CubicSign.corner_formula`<br>`CubicSign.corner_ne`<br>`CubicSign.rank_from_corner` |
| Supplement · 补充 | [SignValue.lean](./SignValue.lean) | `CubicSign.signed_value` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `CastSingular.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean CastSingular.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
