# Exponent moments and sign evaluations

指数向量、等矩条件与符号取值

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 4 pp.](./Exponent-Moment-Tests_Std_en.pdf)<br>[Short · 3 pp.](./Exponent-Moment-Tests_Short_en.pdf) | [Standard · 4 pp.](./Exponent-Moment-Tests_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Exponent-Moment-Tests_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

The labels 0 through 5 come from a line of reduced degree-five exponents. Exactly two unordered pairs of distinct three-element multisets on these labels have equal sums and equal sums of squares. The note also shows how vanishing at the all-ones point controls divisibility at sign points and how changing one Walsh coefficient affects a table.

一条约化五次指数向量直线给出 0 至 5 六个标号。在这些标号上，恰有两对互异的三元多重集同时满足和、平方和相等。文中还讨论全一点的消失阶数怎样限制符号点取值的整除性，以及改变单个沃尔什系数怎样影响数值表。

## Verification · 验证范围

Lean checks the six-vector construction and the ordered triple classification with distinct minima. It verifies divisibility by eight for a three-variable ideal cube evaluated at (1,1,−1) and invariance of integrality under adding twice a character on the four-dimensional sign cube. The text gives the generalizations.

Lean 验证六向量构造和最小值互异的有序三元组分类。另两份文件分别验证三变量理想三次幂在 (1,1,−1) 处的取值被八整除，以及四维符号立方体上加两倍特征后保持沃尔什系数的整数性。一般形式见正文。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [e95087aa500f](https://opengoat.com/desk?cause=pnp&task=e95087aa500fec9fd9202e91291dac93b61e26ea39fa0b3072389740c500d47f)<br>总次数为五的六个不同指数向量共线 | [ExponentLine.lean](./ExponentLine.lean) | `OG.S62b4c831b02bdadb9149aa4e058753b3` |
| [f79192c23b6c](https://opengoat.com/desk?cause=pnp&task=f79192c23b6c259f679046fe387d30d4aa1f599395533de2a0f249cea2ab2e20)<br>六个连续整数上等和且等平方和的三元组分类 | [EqualMoments.lean](./EqualMoments.lean) | `OG.S9971347ef0d00fb54fbb94470cf52e1d` |
| [8529d5e31bce](https://opengoat.com/desk?cause=pnp&task=8529d5e31bcea3b49401aa504bcfa48147d9eb9e9ecc2c0a5e228eb40f41e0d4)<br>三阶消失性蕴含符号取值被八整除 | [EightDivides.lean](./EightDivides.lean) | `OG.Sf17206981991f86ba365750d6e70332b` |
| [04cbda6e9c3c](https://opengoat.com/desk?cause=pnp&task=04cbda6e9c3cb0faf949da969b2fdd9dbd77af0f3ec7737257727d14dbf7ec3b)<br>加上两倍 Walsh 特征保持归一化系数的整数性 | [WalshShift.lean](./WalshShift.lean) | `OG.S5f820146768a3817f2050d7863f0e75d` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `ExponentLine.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean ExponentLine.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
