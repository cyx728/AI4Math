# Strict Hall inequalities and chain covers

严格 Hall 不等式与链覆盖

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 3 pp.](./Hall-Chain-Covers_Std_en.pdf)<br>[Short · 3 pp.](./Hall-Chain-Covers_Short_en.pdf) | [Standard · 3 pp.](./Hall-Chain-Covers_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Hall-Chain-Covers_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

Strict Hall inequalities on all nonempty proper row sets of a square matrix of order at least two imply a nonzero transversal. They are invariant under independent row and column permutations. A second application of [Hall's theorem](https://doi.org/10.1112/jlms/s1-10.37.26) proves the finite chain partition theorem of [Dilworth](https://doi.org/10.2307/1969503) by adjoining endpoints to strict upper sets.

对二阶及以上方阵，非空真行子集上的严格 Hall 不等式在行列独立置换下保持不变，并保证非零置换对角线存在。对有限偏序，给严格上集添加终点，再用 [Hall 定理](https://doi.org/10.1112/jlms/s1-10.37.26) 证明 [Dilworth 链划分定理](https://doi.org/10.2307/1969503)。

## Verification · 验证范围

`Relabel.lean` verifies the order-five task using an arbitrary-order lemma. `Transversal.lean` checks the square case for every $`n\ge2`$. In `ThreeChains.lean` the theorem `ChainCover.partition` works for every finite width bound $`k`$ and the public claim specializes it to three. Empty labels are allowed.

`Relabel.lean` 以一般阶数的引理解决五阶题，`Transversal.lean` 对所有 $`n\ge2`$ 验证方阵结论。`ThreeChains.lean` 中的 `ChainCover.partition` 对任意有限宽度上界 $`k`$ 成立，原题取三。允许空标号。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [a169787ce356](https://opengoat.com/desk?cause=pnp&task=a169787ce356780897f2bfd9e65a6b50c5d137ed83c72ec2fbc28e9b133c444f)<br>行列置换保持严格 Hall 条件 | [Relabel.lean](./Relabel.lean) | `OG.Sb9d73a845457d67d80b991ca38f1b98c` |
| [333d91807eb6](https://opengoat.com/desk?cause=pnp&task=333d91807eb6537c17b2696e7f576b432bd9a4574e425e1dc7177e2a19a7e8cb)<br>严格 Hall 条件给出一条非零置换对角线 | [Transversal.lean](./Transversal.lean) | `OG.S180786f8dedab957078225045de97aae` |
| [4b65629599ee](https://opengoat.com/desk?cause=pnp&task=4b65629599eef5fb9f900faac86eecf05f3df16d795265050217ac925edc8e0c)<br>有限偏序的宽度至多为三则可分为至多三条链 | [ThreeChains.lean](./ThreeChains.lean) | `OG.Sf2f68548fe2fa25a8c859425c675641d`<br>`ChainCover.partition` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `Relabel.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean Relabel.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
