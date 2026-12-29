# Cofactor identities and the least order of a sparse block

代数余子式恒等式与稀疏矩阵块的最小阶数

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 6 pp.](./Cofactor-Switching_Std_en.pdf)<br>[Short · 5 pp.](./Cofactor-Switching_Short_en.pdf) | [Standard · 6 pp.](./Cofactor-Switching_Std_zh-cn.pdf)<br>[Short · 5 pp.](./Cofactor-Switching_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

Among square binary matrices with the distinguished row and column sums two, all other row and column sums three, distinct rows meeting at most once and both the determinant and distinguished cofactor units over the integers, the least order is twelve. At order nine the inverse yields three rows partitioning the columns. Two of them would have to agree modulo three.

设零一方阵的第零行和第零列之和均为二，其余行列之和均为三，不同两行至多共享一个一，行列式和第零行第零列的代数余子式均为整数单位。最小阶数为十二。九阶时逆矩阵给出把列分成三组的三行，其中两行必然模三相同。

## Verification · 验证范围

`LeastOrder.lean` is a self-contained proof of the minimum. The declaration `CofactorSwitching.leastOrder` combines the lower bound, the direct order-nine argument and the order-twelve witness. The four task files handle the two determinant identities and the exclusions at five and eight. The order-five proof drops the intersection bound. The optional `OrderNineCount.lean` checks 1,278 graphs separately. No kernel proof uses its output.

独立文件 `LeastOrder.lean` 中的 `CofactorSwitching.leastOrder` 合并验证下界、九阶直接证明及十二阶构造。四份题目证明涉及两条行列式恒等式以及五阶、八阶排除。五阶证明不要求行相交上界。`OrderNineCount.lean` 独立复核 1,278 张图，内核证明不依赖此程序的输出。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [8b189acb2696](https://opengoat.com/desk?cause=pnp&task=8b189acb26963a5bba1f2d70dcc91280db80ec5f82c155a19eeff58f5beaa96b)<br>在空位填入一个元素的行列式增量 | [SingleEntry.lean](./SingleEntry.lean) | `OG.Se6be85a2377d7bdeef18e6b051bc9fad` |
| [d080d7d4551f](https://opengoat.com/desk?cause=pnp&task=d080d7d4551fbe704614279c8390236b56327cb63e8770da7642f0eea84d27a8)<br>双向单项连接的块矩阵行列式恒等式 | [CrossedBlocks.lean](./CrossedBlocks.lean) | `OG.Sd492da75fcaac73d0a0774563e3ca706` |
| [e8de24e1f2a6](https://opengoat.com/desk?cause=pnp&task=e8de24e1f2a6f5775b702820b30ac598b4789c50f862921094de75dc60812194)<br>八阶缺一边矩阵不可能同时具有单位行列式与指定单位余子式 | [OrderEight.lean](./OrderEight.lean) | `OG.Se6b7bf8cfcf7557f3b46b5f0cb4e6780` |
| [836b4adcfc2e](https://opengoat.com/desk?cause=pnp&task=836b4adcfc2e7e9c6b0ae9bfaa2f6ce14ccf982bd9af244a6eb73f7a7eb38a58)<br>去掉行相交限制后仍不存在满足指定余子式的五阶矩阵 | [OrderFive.lean](./OrderFive.lean) | `OG.S306365930131417e15833f8c62a6a24e` |
| Supplement · 补充 | [OrderBound.lean](./OrderBound.lean) | `CofactorSwitching.noSmallWitness` |
| Supplement · 补充 | [DivisibleOrder.lean](./DivisibleOrder.lean) | `CofactorSwitching.divisibleByThree` |
| Supplement · 补充 | [OrderTwelve.lean](./OrderTwelve.lean) | `CofactorSwitching.rightInverse`<br>`CofactorSwitching.orderTwelve` |
| Supplement · 补充 | [LeastOrder.lean](./LeastOrder.lean) | `CofactorSwitching.noSmallWitness`<br>`CofactorSwitching.divisibleByThree`<br>`CofactorSwitching.orderTwelve`<br>`CofactorSwitching.Nine.noNine`<br>`CofactorSwitching.leastOrder` |
| Enumeration · 枚举 | [OrderNineCount.lean](./OrderNineCount.lean) | `main` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `SingleEntry.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean SingleEntry.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。

Run the enumeration with Lean 4.36.0. It imports only Std. 另用 Lean 4.36.0 运行只依赖 Std 的枚举程序。

~~~sh
lean --run OrderNineCount.lean
~~~

~~~text
b=1 h=0 graphs=215 det_one=0
b=0 h=0 graphs=80 det_one=0
b=0 h=1 graphs=273 det_one=0
b=0 h=2 graphs=710 det_one=0
~~~
