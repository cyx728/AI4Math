# Clean traces of three-colourings at four marked positions

三色着色在四个标记位置上的纯净迹

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 1 January 2027

Independent AI-generated preprint. This work has not undergone peer review. The Annals of Mathematics header comes from the typesetting template.

本文为 AI 生成的独立预印稿，尚未经同行评审。页眉来自《数学年刊》的排版模板，本稿未在该刊发表。

| English | 中文 |
|---|---|
| [Standard · 4 pp.](./Four-Point-Traces_Std_en.pdf)<br>[Short · 3 pp.](./Four-Point-Traces_Short_en.pdf) | [Standard · 3 pp.](./Four-Point-Traces_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Four-Point-Traces_Short_zh-cn.pdf) |


## Result and assumptions · 结论与条件

Fix a colour class in a three-colouring and switch the other two colours independently on prescribed blocks. With nonconstant, injective traces at four positions and the stated pairing of singleton words, exactly two or six balanced binary words are clean. Under the numerical hypotheses, the two specified vertices have colours zero and one in some order.

固定三色着色中的一个色类，在指定块上独立交换其余两色。若四点迹非常值且唯一确定着色，单一位置取一的二元词按题设配对，则纯净的平衡二元词恰有两个或六个。加入原题的数值条件后，两个指定顶点的颜色分别为零和一，次序不定。

A balanced word has two zeros and two ones. It is clean if, for every realizing colouring, all colourings with the same colour-2 class still have balanced trace. The two fibres containing the singleton words have sizes $(4,4)$ or $(4,8)$. Removing them from the fourteen nonconstant binary words leaves six or two words. The original extension hypothesis makes every counted word realizable.

平衡词有两个零和两个一。对实现它的每个着色，若保持颜色 2 的整个色类不变时所有迹仍平衡，就称其为纯净词。包含单一位置取一的词的两个纤维大小为 $(4,4)$ 或 $(4,8)$。从十四个非常值二元词中除去这两个纤维，剩下六个或两个。原题的延拓假设保证每个计入的词都能实现。

## Proof files · 证明文件

The counting lemma uses only the switches for colour 2, the trace conditions and the paired singletons. Separate lemmas prove the parameter constraints and class sizes. The final declaration retains all original hypotheses.

计数引理只使用颜色 2 的开关条件、迹条件和单一位置取一的词的配对。其余引理分别证明参数约束与色类大小，最终定理保留原题全部假设。

| Level 2 task · 二级题 | Lean file · 文件 | Original declaration · 原题定理 |
|---|---|---|
| [4f29350f9fcd](https://opengoat.com/desk?cause=pnp&task=4f29350f9fcdeaa3a8065ee129a4d000ecab96583c091b6f1dc5497a14413f98) | [FourTraces.lean](./FourTraces.lean) | `OG.S10b52277c31b5c7bb01223e235cbc74e` |

## Local verification · 本地复核

The linked statements were archived on 29 December 2026. These independent solutions compiled without warnings on 1 January 2027 in the offline OpenGoat judge image. They have no official task-pack check, submission, platform verdict or credit. Other solutions to a question may have their own platform status.

题面取自 2026 年 12 月 29 日的公开记录。本目录为独立解答，2027 年 1 月 1 日在离线的 OpenGoat 判题镜像中零警告编译通过。本批没有正式题包判题、平台提交、审核结论或积分。同题其他解答的状态与本目录无关。

Lean 4.36.0 · [Mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

`images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`

Run the following in this directory with the compiled Mathlib libraries on `LEAN_PATH`. Each file is checked in a fresh Lean process.

将已编译的 Mathlib 库加入 `LEAN_PATH` 后，在此目录分别运行以下命令。每份证明使用独立的 Lean 进程。

~~~sh
lean -j2 FourTraces.lean
~~~

To inspect dependencies, append the corresponding commands to a copy of each file. Each listed declaration reported only `propext`, `Classical.choice` and `Quot.sound`.

将下列指令附在相应文件副本末尾即可复核公理依赖。所列声明均只依赖上述三项标准公理。

**FourTraces.lean**

~~~lean
#print axioms Boundary.count
#print axioms Boundary.parameters
#print axioms Boundary.class_sizes
#print axioms OG.S10b52277c31b5c7bb01223e235cbc74e
~~~

[AI4Math](../README.md) · [中文目录](../README.zh-CN.md)
