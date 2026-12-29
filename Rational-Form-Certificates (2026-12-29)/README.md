# Quadratic forms from a five by five determinant

由五阶行列式得到的二次型

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 4 pp.](./Rational-Form-Certificates_Std_en.pdf)<br>[Short · 3 pp.](./Rational-Form-Certificates_Short_en.pdf) | [Standard · 4 pp.](./Rational-Form-Certificates_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Rational-Form-Certificates_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

For the displayed five-by-five array over the rationals, singularity is equivalent to either $`abc=def`$ or $`a=d=e`$. The factor $`x^2-xy+y^2`$ vanishes over the rationals only at the origin. A plane section gives the obstruction to expressing $`xy+yz+zx`$ as a product of rational linear forms.

对文中给定的五阶有理矩阵，奇异的充要条件是 $`abc=def`$ 或 $`a=d=e`$。其中的二次因子 $`x^2-xy+y^2`$ 在有理数域上只在原点取零。利用平面截面可证 $`xy+yz+zx`$ 不能写成两个有理线性式之积。

## Verification · 验证范围

Three task files check anisotropy, the two kernel products and nonfactorization. The supplementary file checks polynomial identities for the original determinant, a plane section and a three-by-three matrix. The text derives the cubic coefficient and proves that the displayed kernel vectors form bases.

三份题目证明核对各向异性、左右核乘积及线性式不可分解性。补充文件验证原行列式、平面截面和三阶矩阵的多项式恒等式。三次项提取以及核向量构成基的论证见正文。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [5c81073c61b9](https://opengoat.com/desk?cause=pnp&task=5c81073c61b93a64293dd1956e2d28b9ecd14528215f5e76f80ad810fd5ce076)<br>二元有理二次型的各向异性 | [AnisotropicNorm.lean](./AnisotropicNorm.lean) | `OG.S0a360efce0ade0bcab28521344edb470` |
| [213baf53a8a1](https://opengoat.com/desk?cause=pnp&task=213baf53a8a11b277349a90e5aae3df9d115fc93e9ace47df07d613c78ad51ec)<br>五阶矩阵的左右核恒等式 | [KernelIdentities.lean](./KernelIdentities.lean) | `OG.S63f3392e594943568f4e5d71515faaa6` |
| [c109a1b530a8](https://opengoat.com/desk?cause=pnp&task=c109a1b530a8aa83b2e04ee68e089f567b46d6bf5b47b0dcd99bd3da9af9f0aa)<br>三元对称二次型不能分解为两个有理线性式的积 | [ThreeVariableForm.lean](./ThreeVariableForm.lean) | `OG.S2cecc34e108fd765fb6b74cd35b85d5b` |
| Supplement · 补充 | [PolynomialFactors.lean](./PolynomialFactors.lean) | `RationalForms.determinant`<br>`RationalForms.restriction`<br>`RationalForms.compressed` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `AnisotropicNorm.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean AnisotropicNorm.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
