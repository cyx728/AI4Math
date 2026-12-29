# Clique bounds and vector colourings along a vertex order

团界与给定顶点序下的向量着色

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 3 pp.](./Vector-Colouring-Bounds_Std_en.pdf)<br>[Short · 3 pp.](./Vector-Colouring-Bounds_Short_en.pdf) | [Standard · 3 pp.](./Vector-Colouring-Bounds_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Vector-Colouring-Bounds_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

The semidefinite parameter bounds the size of every nonempty clique. Every proper colouring gives a strict witness. Both vector conditions pull back under arbitrary graph homomorphisms and agree with ordinary colourability at positive integer parameters when the specified vertex order is supplied.

半正定参数给出每个非空团的大小上界。普通着色产生严格向量见证。两种向量条件都可沿任意图同态拉回。在题设给定的顶点序下，它们在正整数参数处均等价于普通着色。

## Verification · 验证范围

`VectorSandwich.lean` checks all four claims over finite simple graphs. For the reverse implication, the proof assumes that the earlier neighbours of every vertex form a clique.

`VectorSandwich.lean` 验证有限简单图上的四个断言。反向蕴含要求在给定次序中，每个顶点的所有更早邻点构成团。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [75092fc4603f](https://opengoat.com/desk?cause=pnp&task=75092fc4603f286bad2fbfb6a984dec212f281ad6bae11c6a9cc028cd031da50)<br>团与着色的半正定界、同态拉回及弦图等价性 | [VectorSandwich.lean](./VectorSandwich.lean) | `OG.S4556bc95f1b9b2e38cdb1272aabd774b` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `VectorSandwich.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean VectorSandwich.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
