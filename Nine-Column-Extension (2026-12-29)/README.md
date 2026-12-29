# Nine-column extensions for signed maximal minors

带符号最大子式的九列扩展

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 5 pp.](./Nine-Column-Extension_Std_en.pdf)<br>[Short · 4 pp.](./Nine-Column-Extension_Short_en.pdf) | [Standard · 5 pp.](./Nine-Column-Extension_Std_zh-cn.pdf)<br>[Short · 4 pp.](./Nine-Column-Extension_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

Take a binary matrix with one more row than columns, column sums three, precisely three rows of sum two and all other rows of sum three. Require a connected row graph. The three corresponding signed maximal minors can be $`(m,-1-m,1)`$ up to a common sign exactly when $`m\equiv1\pmod3`$. Starting from five columns, each binary digit adds nine columns.

取行数比列数多一的零一矩阵，每列之和为三，恰有三行的行和为二，其余行的行和为三，行相交图连通。这三行的带符号最大子式允许整体变号后为 $`(m,-1-m,1)`$ 当且仅当 $`m\equiv1\pmod3`$。从五列出发，每读入一个二进制数位增加九列。

## Verification · 验证范围

`DoubleMinus.lean` and `DoublePlus.lean` check the two implications for $`m\ge2`$. `AllParameters.lean` proves both extensions without the size restriction, constructs both starting matrices and proves the classification with a width bound. Minimal width is open in this note.

`DoubleMinus.lean` 和 `DoublePlus.lean` 分别验证 $`m\ge2`$ 时的两种扩展。`AllParameters.lean` 去掉参数大小限制，构造两组初始矩阵，证明完整分类与列数上界。本文未确定最小列数。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [3487c90ec23a](https://opengoat.com/desk?cause=pnp&task=3487c90ec23a2f12f36657975a66e3daf2d66a725d87800818ca58f9cc0b18e4)<br>将参数变为 2m−1 的九列扩展 | [DoubleMinus.lean](./DoubleMinus.lean) | `OG.S268120197803874ebb24f18389c04257` |
| [f4711b99e5a0](https://opengoat.com/desk?cause=pnp&task=f4711b99e5a094c9b0db8033726175f5ffa6b28120e183ab79c42e161ad39e4e)<br>将参数变为 2m+2 的九列扩展 | [DoublePlus.lean](./DoublePlus.lean) | `OG.Sf349d5aa8ca6d9c2f94024006d36ef90` |
| Supplement · 补充 | [AllParameters.lean](./AllParameters.lean) | `IntegralBorder.minusStep`<br>`IntegralBorder.plusStep`<br>`IntegralBorder.startPos`<br>`IntegralBorder.startNeg`<br>`IntegralBorder.bothSigns`<br>`IntegralBorder.classify` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `DoubleMinus.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean DoubleMinus.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
