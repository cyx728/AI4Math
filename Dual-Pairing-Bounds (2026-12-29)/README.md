# Counting constant pairings over finite fields

有限域上常值配对的计数

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 29 December 2026

Independent AI-generated preprint. The paper has not undergone peer review. The original Annals of Mathematics template supplies the header. The linked problems come from the [OpenGoat P vs NP laboratory](https://opengoat.com/desk?cause=pnp).

AI 生成的独立预印稿，未经同行评审。页眉来自《数学年刊》原版模板。原题链接见下表，编号为题号的前十二位。

| English | 中文 |
|---|---|
| [Standard · 3 pp.](./Dual-Pairing-Bounds_Std_en.pdf)<br>[Short · 3 pp.](./Dual-Pairing-Bounds_Short_en.pdf) | [Standard · 3 pp.](./Dual-Pairing-Bounds_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Dual-Pairing-Bounds_Short_zh-cn.pdf) |

## Result and assumptions · 结果与假设

Let $`A`$ be a set of linear forms and $`B`$ a set of vectors in dimension $`d`$ over a field of order $`q`$. If every evaluation has the same nonzero value, then $`q|A||B|\le q^d`$. For value zero, excluding the zero element from both sets gives $`(|A|+1)(|B|+1)\le q^d`$. The span of the vectors determines the equality cases together with the common restriction of the forms.

设 $`A`$ 为线性形式集，$`B`$ 为向量集，空间维数为 $`d`$，有限域阶数为 $`q`$。若所有配对均为同一非零值，则 $`q|A||B|\le q^d`$。若配对全为零，且两集合均不含零元，则 $`(|A|+1)(|B|+1)\le q^d`$。向量的张成空间和线性形式在其上的公共限制刻画了等号情形。

## Verification · 验证范围

`ConstantPairing.lean` proves both inequalities for the values one and zero. The proof uses an injection into the span and a shift into its annihilator. The paper treats other nonzero values and counts all extremal pairs by the dimension of the span.

`ConstantPairing.lean` 通过张成空间中的单射和零化子中的平移，证明配对值分别为一和零时的两个不等式。正文处理其他非零值，并按张成空间的维数给出极值对的数目。

| Problem · 原题 | File · 文件 | Declaration · 声明 |
|---|---|---|
| [1b016b8cf70d](https://opengoat.com/desk?cause=pnp&task=1b016b8cf70d46d0f75871932f3f47d2d383549b2e2b4f771f386eb4b83cf307)<br>有限域上线性形式与向量的常值配对计数界 | [ConstantPairing.lean](./ConstantPairing.lean) | `OG.Sb10d27326355e2467fae59ae4c0ca8ce` |

## Reproduction · 复核

Lean 4.36.0 and Mathlib in the OpenGoat P vs NP judge image. The recorded image is `images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`. Run each file separately from this directory. Replace `ConstantPairing.lean` with the chosen file name.

使用 OpenGoat 的 P vs NP 判题镜像逐个编译文件。在本目录中运行下列命令，将其中的文件名换成待复核文件名。

~~~sh
og lean ConstantPairing.lean --hub pnp --warnings
~~~

Each theorem file compiled without warnings. An axiom audit of the declarations above reported only `propext`, `Classical.choice` and `Quot.sound`. These files were checked against the public task statements on 29 December 2026. No official task pack was obtained and no solution in this directory was submitted to OpenGoat.

表中各证明文件均在本地零警告编译通过。定理声明的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 29 日按公开题面逐项复核。本目录中的题解未领取正式题包，未提交 OpenGoat 审核。
