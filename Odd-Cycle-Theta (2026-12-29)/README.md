# The theta number of an odd cycle by real quadratic forms

奇环的洛瓦兹数及其实二次型证明

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 4 pp.](./Odd-Cycle-Theta_Std_en.pdf)<br>[Short · 3 pp.](./Odd-Cycle-Theta_Short_en.pdf) | [Standard · 3 pp.](./Odd-Cycle-Theta_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Odd-Cycle-Theta_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

For an odd cycle of order $`n\ge3`$ with adjacency matrix $`A`$, suppose $`r>0`$ and $`2rI+A`$ is positive semidefinite and singular. The two matrix certificates give the Lovász number $`nr/(1+r)`$. For the pentagon an explicit sum of squares and a nonzero null vector verify the hypotheses and yield $`\sqrt5`$. This is a formal verification of a classical [result of Lovász](https://doi.org/10.1109/TIT.1979.1055985).

设奇环有 $`n\ge3`$ 个顶点，邻接矩阵为 $`A`$。若 $`r>0`$ 且 $`2rI+A`$ 半正定并奇异，两组矩阵证书给出洛瓦兹数 $`nr/(1+r)`$。五边形情形通过显式平方和和非零核向量验证全部假设，所得值为 $`\sqrt5`$。本文形式化验证[洛瓦兹的经典结果](https://doi.org/10.1109/TIT.1979.1055985)。

## Verification · 验证范围

`OddCycles.lean` checks weak duality, both matrix constructions under the stated hypotheses and the pentagon calculation. The general theorem is conditional on the stated spectral facts. For five vertices the file checks them, positivity and the squared value five.

`OddCycles.lean` 验证弱对偶性、给定谱条件下的两个矩阵构造及五边形计算。一般奇环命题以谱条件为前提。对五个顶点，文件给出谱条件的证明并验证参数为正、所得数值的平方等于五。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [02b3d3c8e396](https://opengoat.com/desk?cause=pnp&task=02b3d3c8e39617549e31b3cf4e49bf3d3ccaf159bc8f19293907832d13587f14)<br>奇环的 Lovász 数与五边形的精确值 | [OddCycles.lean](./OddCycles.lean) | `OG.S97bb8ce26c8a1e81c7c7a14a1080d0b3` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `OddCycles.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean OddCycles.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
