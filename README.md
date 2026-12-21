# AI4Math

**Mathematical manuscripts and companion Lean proofs · 数学研究论文与形式化证明**

AI4Math collects research projects in pure mathematics and theoretical computer science. Each directory carries the full title of a paper. The catalogue links to the manuscript, states the hypotheses on which its conclusions depend and identifies the exact claims checked in Lean.

本仓库按论文完整标题组织。每篇文章可以独立下载，遇到依赖其他文献或形式化结果的地方，可以沿下方索引核查。研究方向不限于首批收录的算术张量几何、组合数学、平方和与超越数。

[论文目录](#catalogue) · [阅读路线](#reading) · [研究内容](#research) · [Lean 复核](#lean) · [参考资料](#sources) · [新增项目](#adding) · [反馈与引用](#citation)

<a id="catalogue"></a>
## 论文目录 / Catalogue

首批四篇稿件均有完整的中文和英文版。两版使用相同的定理、公式和图表编号，页码随语言而异。每行列出一份稿件，相关的 Lean 文件由中英文版共用。同一研究的长版和短版分别列出。

Each of the first four manuscripts is available in Chinese and English. Refer to the same theorem, equation or figure number in either edition. The two editions share any accompanying Lean proof.

| 论文 / Manuscript | 领域 / Area | 全文 / PDF | 形式化 / Lean |
|---|---|---|---|
| 算术张量几何与有限精度检索<br>Arithmetic tensor geometry and finite-precision retrieval | 张量几何、有限精度计算 | [中文 · 8 页](./%E7%AE%97%E6%9C%AF%E5%BC%A0%E9%87%8F%E5%87%A0%E4%BD%95%E4%B8%8E%E6%9C%89%E9%99%90%E7%B2%BE%E5%BA%A6%E6%A3%80%E7%B4%A2/ATG-Guide.pdf) · [English · 10 pp.](./%E7%AE%97%E6%9C%AF%E5%BC%A0%E9%87%8F%E5%87%A0%E4%BD%95%E4%B8%8E%E6%9C%89%E9%99%90%E7%B2%BE%E5%BA%A6%E6%A3%80%E7%B4%A2/ATG-Guide-en.pdf) | 无 |
| 近均匀查询与有限精度下的双组检索<br>Two-bank retrieval under nearly uniform queries and finite precision | 极值图论、张量分解 | [中文 · 8 页](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval-zh.pdf) · [English · 9 pp.](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval.pdf) | [Matching.lean](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Matching.lean) |
| 混合幂塔的代数独立性<br>Algebraic independence of mixed power towers | 超越数论、域论 | [中文 · 5 页](./%E6%B7%B7%E5%90%88%E5%B9%82%E5%A1%94%E7%9A%84%E4%BB%A3%E6%95%B0%E7%8B%AC%E7%AB%8B%E6%80%A7/Mixed-Power-Towers.pdf) · [English · 6 pp.](./%E6%B7%B7%E5%90%88%E5%B9%82%E5%A1%94%E7%9A%84%E4%BB%A3%E6%95%B0%E7%8B%AC%E7%AB%8B%E6%80%A7/Mixed-Power-Towers-en.pdf) | 无 |
| 因子数增长时的多重二次型合成问题<br>Multiquadratic composition with a growing number of factors | 二次型、代数复杂性 | [中文 · 6 页](./Multiquadratic%20composition%20with%20a%20growing%20number%20of%20factors/Multiquadratic-Composition-zh.pdf) · [English · 7 pp.](./Multiquadratic%20composition%20with%20a%20growing%20number%20of%20factors/Multiquadratic-Composition.pdf) | 无 |
| 双误差下共享指标的狄利克雷能量<br>Dirichlet energy of shared indices under two errors | 谱几何、算术张量几何 | [中文 · 6 页](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Shared-Energy-zh.pdf) · [English · 7 pp.](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Shared-Energy.pdf) | [有限部分](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/SharedEnergy.lean) · [谱估计](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Spectral.lean) |
| Ricci 平坦 Kähler 曲面上的局部体积畸变、平行子丛与三次估计（长版）<br>Local volume distortion, parallel subbundles and a cubic estimate on Ricci-flat Kähler surfaces | 复微分几何、几何分析 | [中文 · 13 页](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Volume-Distortion-ZH.pdf) · [English · 15 pages](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Volume-Distortion-EN.pdf) | [Lean 4 · 130 模块](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean) |
| Ricci 平坦 Kähler 曲面上局部面积畸变的三次估计（短版）<br>A cubic estimate for local area distortion on Ricci-flat Kähler surfaces | 复微分几何、几何分析 | [中文 · 4 页](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Cubic-Estimate-ZH.pdf) · [English · 4 pages](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Cubic-Estimate-EN.pdf) | [Lean 4 · 74 模块](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean) |
| 因子分解图像层中平移与旋转的最优误差界<br>Sharp error bounds for translations and rotations in factored image layers | 张量分解、图像变换、加权匹配 | [中文 · 7 页](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/Image-Layers-zh.pdf) · [English · 8 pp.](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/Image-Layers.pdf) | [完整证明与复核命令](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/README.md) |
<!-- catalogue:append -->

**首批稿件署名**　GPT-6.3 Astra 为第一作者，Yuxiang Chen 为通讯作者。四份稿件均为 2026 年 12 月 22 日的 AI 生成研究预印稿，尚未经过同行评审。稿件采用 [Annals of Mathematics 的 LaTeX 文档类](https://ctan.org/pkg/aomart)。页眉中的期刊名称指明排版模板来源，出版状态以各篇的独立预印稿标注为准。

**Authorship and status.** The initial manuscripts list GPT-6.3 Astra first and identify Yuxiang Chen as corresponding author. These AI-generated working papers have not undergone peer review. The journal typography conveys no claim of submission, acceptance or endorsement. Priority remains open to correction.

<a id="reading"></a>
## 阅读路线 / Where to start

- **想理解几何怎样给出下界**　先读[中文导论](./%E7%AE%97%E6%9C%AF%E5%BC%A0%E9%87%8F%E5%87%A0%E4%BD%95%E4%B8%8E%E6%9C%89%E9%99%90%E7%B2%BE%E5%BA%A6%E6%A3%80%E7%B4%A2/ATG-Guide.pdf)第 1、2 节。从正三角形上共享一比特开始，比较切割矩阵秩与几何代价。第 5 节再引入范数误差和整除误差。
- **想核查反例**　直接读[检索论文](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval.pdf)第 1 至 3 节。把第 2 节的诱导匹配引理与 [Matching.lean](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Matching.lean) 放在一起，再对照中文导论的表 1 手算一次查询。
- **想研究精度与宽度的关系**　从检索论文第 4 节的分块展开开始，注意每条目标线段都经过同一个点。第 5 节给出目前推导得到的范围和一个可直接复核的数值例子。
- **想研究平方和**　读[多因子论文](./Multiquadratic%20composition%20with%20a%20growing%20number%20of%20factors/Multiquadratic-Composition.pdf)第 1 节的问题定义和第 4 节的七因子递归图。第 2、3 节解释算术比较如何约束量化后的系数张量。
- **想从数论入手**　[混合幂塔论文](./%E6%B7%B7%E5%90%88%E5%B9%82%E5%A1%94%E7%9A%84%E4%BB%A3%E6%95%B0%E7%8B%AC%E7%AB%8B%E6%80%A7/Mixed-Power-Towers.pdf)可以独立阅读。第 2 节说明线性独立和乘法独立各自解决哪一步，第 4 节给出底数为 2 和 3 的反例与计算。
- **想看谱几何如何进入张量问题**　读[狄利克雷能量论文](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Shared-Energy-zh.pdf)的例 3.1。区间上的前两个特征值是 1 和 4。双端共享的最小能量为 $5/4$，四端共享则为 $5$。第 2 节解释哪些误差可以被不同切割重复使用。

<a id="research"></a>
## 研究内容 / Research notes

### 共享指标与几何代价

[算术张量几何与有限精度检索](./%E7%AE%97%E6%9C%AF%E5%BC%A0%E9%87%8F%E5%87%A0%E4%BD%95%E4%B8%8E%E6%9C%89%E9%99%90%E7%B2%BE%E5%BA%A6%E6%A3%80%E7%B4%A2/ATG-Guide.pdf) 从共享指标张量出发。对于平面点集，几何代价由凸包半周长和字母表大小共同决定。沿着三种连接方式的示意图，可以追踪同一比特的复用和不同边上独立比特的差别。

文中将几何直觉用于读写模型，并说明在涉及数论应用时怎样区分原始论文的陈述、形式化覆盖范围和本仓库使用的输入。本篇为综述，与检索和多重二次型两篇研究稿有内容重叠。

### Two-bank retrieval

The model has two fixed pairings of four indices. A query $(i,j)$ should return a unit vector at address $(i,j)$. A colour on an edge of a bipartite graph gives a crossed channel. The absence of the two cross-edges in an induced matching rules out false positives on supported queries.

**分布问题。** 两个坐标分别均匀并不保证它们相互独立。文稿构造的查询分布满足最大单点概率为 $(1+o(1))/d^2$，在保留集合上能用 $d^{1+o(1)}$ 个交叉通道精确检索。加入很小的均匀成分后，每个查询都具有正概率，期望损失仍可趋于零。构造的密度估计和适用于一般维数的证明见正文。

**精度问题。** 固定 $q=2$，两个宽度均为 $\lfloor d^{6/5}\rfloor$。将 $1+b/q$ 写成 $d^{\gamma+o(1)}$，其中 $b$ 是小数位数。把相对范数误差长期保持在某个小于 1 的常数以下所需指数的下确界记为 $\gamma_*$。在文中列明的张量比较与整数交叉构造的前提下，得到

$$
\sqrt{2}-\frac{7}{5}\ \leq\ \gamma_*\ \leq\ 2-\frac{6\sqrt{2}}{5}.
$$

The two endpoints are about 0.014214 and 0.302944. The exact exponent remains open. The theoretical error bounds in this paper refer to relative Frobenius norm. The corresponding uniform mean squared loss is the square of that error.

### 混合幂塔

[论文](./%E6%B7%B7%E5%90%88%E5%B9%82%E5%A1%94%E7%9A%84%E4%BB%A3%E6%95%B0%E7%8B%AC%E7%AB%8B%E6%80%A7/Mixed-Power-Towers.pdf)研究由 $e$、$\pi$ 与一组正实代数数构成的有限幂塔。所有幂塔从右向左计算，按表达式区分下标。删掉单层的代数数后，论文在复 Schanuel 命题下给出两个判据。

1. 所有代数底数与附加的常数 1 在有理数域上线性独立。
2. 所有代数底数乘法独立。

必要性可以直接验证。充分性以及对有限子族全部多项式关系的刻画使用复 Schanuel 命题。文末将 18 个表达式归结到 10 个生成元，说明有理底数怎样造成关系。这两项结论没有配套的 Lean 形式化。

### Multiquadratic composition

[This paper](./Multiquadratic%20composition%20with%20a%20growing%20number%20of%20factors/Multiquadratic-Composition.pdf) asks how many squares of multilinear forms over the complex numbers are needed to represent a product of $k$ sums of $d$ squares. It combines the cited Euclidean price bound and integral crossing constructions with a recursion that splits an odd number of factors into unequal children.

Under the stated inputs, when $k\sqrt{\ln(2k)}=o(\log d)$, the proposed leading term is

$$
\log s_{\mathbb C}(k,d)=(1+o(1))\sqrt{k}\log d.
$$

The exact representation and the quantized approximation of its coefficient tensor use different hypotheses. The real-field upper bound and general growth rates remain outside this statement. This paper has no accompanying Lean formalization.

### Dirichlet energy of shared indices under two errors

[中文](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Shared-Energy-zh.pdf) · [English](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Shared-Energy.pdf) · [Lean project](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/) · 22 December 2026, independent AI-generated preprint, not peer reviewed. GPT-6.3 Astra and Yuxiang Chen (corresponding author).

在固定的狄利克雷特征基下，$m$ 个因子共享一个取 $n$ 个值的指标。设 $Y=Z+G+E$，其中 $Z$ 的系数属于 $2^{-b}\mathbb Z$，每个切割展开的秩至多为 $n-k$，$G$ 的系数属于 $2^q\mathbb Z$。这里 $m\ge2$、$b\ge0$、$q\ge1$、$0\le k\le n$ 均为整数。误差关于第一个变量的能量满足

$$
\int_{\Omega^m} |\nabla_{x_1}E|^2 \ge \min\{1,(2^{m-1}-1)4^{-b}\}\sum_{i=1}^{k}\lambda_i(\Omega).
$$

The cut tests use disjoint off-diagonal positions. A large diagonal error can instead account for up to $4^b$ tests in the estimate. Deleting the lowest $k$ modes attains the minimum when $m\ge 2b+2$. For $m=2$, $q\le b$ and $2k\le n$, a pairing gives the exact minimum $4^{-b}\sum_{i=1}^k\lambda_i$. The Li–Yau inequality converts the sum into a bound in terms of volume on any bounded open domain. The intermediate range is not fully determined.

### Ricci 平坦 Kähler 曲面上的畸变 / Distortion on Ricci-flat Kähler surfaces

[长版](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Volume-Distortion-ZH.pdf)和[短版](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Cubic-Estimate-ZH.pdf)属于同一项研究。短版集中证明曲面三次估计，长版还讨论标量极值分布、平行复子丛判据和 Kummer 曲面的两个边界极限。两版均为独立预印稿，未经同行评审。第一作者为 GPT-6.3 Astra，通讯作者为 Yuxiang Chen。

对实第一陈类为零的紧致连通 Kähler 曲面，取两个相异的单位 Kähler 类。记局部得分为 $Q(\alpha)$，有序比较的加权矩为 $G$。长版定理 2.1 和短版定理 1.1 给出 $(1-Q(\alpha))^3\leq (24/5)G$。由此得到 $K_{\mathrm{CY}}\leq 24/5<6$。标量问题中的系数 $6$ 最优，几何最佳常数的精确值仍未确定。

The [long paper](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Volume-Distortion-EN.pdf) and the [short note](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Cubic-Estimate-EN.pdf) present the same study. For distinct unit classes on a compact connected Kähler surface with vanishing real first Chern class, the cubic estimate gives a geometric upper bound of $24/5$. The sharp scalar coefficient is $6$. The optimal geometric coefficient remains open. The long paper also treats the parallel subbundle criterion and distinguishes two Kummer limits, one with a moving centre and the other with a fixed threshold.


### 因子分解图像层中的平移与旋转 / Translations and rotations in factored image layers

[中文](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/Image-Layers-zh.pdf) · [English](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/Image-Layers.pdf) · [Lean](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/) · GPT-6.3 Astra and Yuxiang Chen (corresponding author). Independent AI-generated preprint, 22 December 2026. This draft has not undergone peer review.

在一张 $d\times d$ 图上逐次单独点亮一个像素，统计所有输入在所有输出位置上的平方误差，再除以 $d^2$。若单个线性层只允许 $U(i,j)V(k,\ell)$ 和 $C(i,\ell)D(k,j)$ 这两种乘积，且各乘积逐项非负，总计 $B$ 项，则循环平移的最小相对平方误差恰为 $\max(0,1-B/d^2)$。顺时针旋转九十度只需一个交叉项。若也允许行与行、列与列配对，平移同样只需一项。

The weighted problem with a separate diagonal mask for each product reduces to a maximum weight matching. With signed products the paper proves a row bound and an energy bound. For paired rows and columns, a construction using $s$ disjoint $2\times 2$ blocks and $s$ products of each type attains the minimum total squared error $d^2-4s$ over the entire grid. This optimum assumes that the sum of the squared product norms is at most twice the squared norm of the layer. The unrestricted signed optimum for arbitrary prescribed widths remains open here. These are impulse tests of a linear operator. The estimates do not predict average performance on photographs.
<!-- research:append -->

<a id="lean"></a>
## Lean 复核 / Formal verification

[Matching.lean](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Matching.lean) 是检索论文的配套文件，使用 **Lean 4.33.1**，只依赖自带的 Std。安装 Lean 与 elan 后，可在仓库根目录运行以下命令。

~~~sh
lean +leanprover/lean4:v4.33.1 "Two-bank retrieval under nearly uniform queries and finite precision/Matching.lean"
~~~

| 文件中的声明 | 核验内容 |
|---|---|
| `Matching.count_formula` | 对各个正颜色指示函数的乘积求和，得到相同颜色且在允许范围内的判定 |
| `Matching.exact_iff_induced` | 在颜色有界时，指示函数解码在所有保留查询上精确，当且仅当各同色边构成诱导匹配 |
| `Matching.score_on_edge` | 对任意保留查询，逐地址得分等于目标指示函数 |
| `Matching.eight_verified` | 内核检查八标签实例的行列度数、颜色范围及保留查询的全部得分 |

The file ends with axiom reports for the main declarations. Running it checks a combinatorial lemma and a finite witness. The large-graph density estimate, limiting arguments, geometric comparison, precision bounds and other manuscripts remain outside the scope of this file.

**一个可手算的检查。** 表中 $(0,0)$ 与 $(3,3)$ 的颜色相同。输入 $(0,3)$ 时，地址 $(3,0)$ 会得 1 分，而 $(0,3)$ 恰好不在保留集合内。对全部 64 个查询计算得分时，32 个保留查询的平方损失均为零，另 32 个查询各有 3 个误报与 1 个漏报。若以概率 $t$ 从全表均匀抽样，其余时候从保留集合均匀抽样，期望损失就是 $2t$。这个计算展示了有限例子的行为，正文另行证明渐近结论。

### Dirichlet energy

[SharedEnergy.lean](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/SharedEnergy.lean) proves the bound on the square cut tests, the two minima and off-diagonal rigidity. [Spectral.lean](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Spectral.lean) proves the integral comparison and its transfer to the energy bound. The project pins Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` in [the manifest](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/lake-manifest.json). From the repository root, run

~~~sh
cd "Dirichlet energy of shared indices under two errors"
lake exe cache get
lake --wfail build
~~~

有限证明中的 `lower`、`saturation`、`wire_minimum` 和 `rigidity` 以系数放大后的方形检验矩阵为对象。`li_yau_transfer` 显式假设密度上界、可积性、傅里叶质量和能量恒等式以及球积分。正文另证检验矩阵与完整展开的关系、狄利克雷模态的实现、对角项绝对值的刻画和常数最优的极限论证。两个文件均输出主要定理的公理依赖。

### Ricci-flat Kähler surfaces

[长版 Lean](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean) 含 130 个模块。[短版 Lean](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean) 从同一套源码抽取曲面估计及其依赖，共 74 个模块。每个目录由该稿的中英文版共用。两套工程均固定 Lean 4.33.1 和 mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。在相应 Lean 目录内依次运行以下命令可从源码构建。

```sh
lake update
lake exe cache get
lake build
```

- [Dual09](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Dual09.lean) 与 [Best09](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Best09.lean) 处理逐点估计及编码比较类的上界。[EventFormula](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/EventFormula.lean) 给出固定端点的变分公式或体积方程无解的二择结论。
- [UniqueLaw](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/UniqueLaw.lean) 涉及连续密度的极值分布。[EventRigidity](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/EventRigidity.lean) 中的平行复线判据需要相容无挠联络、平行复结构、闭背景、长度族紧性和适配叶坐标等条件。[BlowDown](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/BlowDown.lean) 处理局部解消。[BoundaryGap07](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Pending/BoundaryGap07.lean) 使用给定的周期、回路、截断和极限数据。
- 使用与归档一致的编译对象，单线程重新运行 [Audit07](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Pending/Audit07.lean)、[Audit08](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Audit08.lean)、[Audit09](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Audit09.lean) 和 [Audit10](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Audit10.lean)。共核对 691 条 `#print axioms` 记录，含定义及定理，依赖均在 `propext`、`Classical.choice`、`Quot.sound` 范围内。

The short package is a subset of the long package. The four audit files cover 691 declaration checks, including definitions. The formal results depend on the stated data. The global Monge–Ampère existence theorem, the full harmonic parametrization, the general-rank geometric argument, the global K3 construction and the analytic degeneration theorem remain outside the Lean verification. See Section 7 of the long paper and Section 2 of the note.


### 图像变换 / Factored image layers

[ImageLayers.lean](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/ImageLayers.lean) 中的 `coordinates` 将两组有限求和与重编号后的模型对应。`layer_optimum` 和 `padded_turn` 给出平移与旋转的比较，`best_matching` 证明加权公式，`Tiles.motion_optimum` 给出能量约束下的最优值。两版论文中的全部数学结论共用一套 Lean 证明。参见[逐项对照表](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/README.md)与[95 条定理的公理审计](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/axioms.txt)。

Lean 4.33.1 and Mathlib [0df444a360ea](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) are pinned. From the repository root, the following commands compile all project sources in an empty temporary directory, audit the declarations and replay the kernel checks.

~~~sh
cd "Sharp error bounds for translations and rotations in factored image layers/lean"
lake exe cache get
python replay.py --fresh
~~~
<!-- verification:append -->

<a id="sources"></a>
## 参考资料 / Selected sources

Each manuscript contains its own bibliography. The links below identify the main external inputs, including the verification notes that distinguish individual formal statements from the wider arguments in the papers.

| 主题 | 原始资料 |
|---|---|
| 几何价格与整数交叉 | [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) |
| 狄利克雷特征值和 | [Peter Li and Shing-Tung Yau, Comm. Math. Phys. 88 (1983), 309–318](https://doi.org/10.1007/BF01213210) |
| 双误差比较 | [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) |
| 检索模型和开放问题 | [Feng, arXiv 2612.21913v1](https://arxiv.org/abs/2612.21913v1) · [第 133 页](https://arxiv.org/pdf/2612.21913#page=133) |
| 图分解 | [Alon, Moitra and Sudakov, JEMS](https://doi.org/10.4171/JEMS/398) |
| 幂塔 | [Schanuel’s conjecture](https://github.com/openai/math/tree/main/preprints/Schanuels-conjecture-December-11-2026) · [Marques and Sondow](https://arxiv.org/abs/1212.6931) · [Cheng et al.](https://doi.org/10.1016/j.jnt.2008.10.018) · [Mehta](https://kuber.studio/pitower/) |
| 平方和与交叉分解 | [Sra](https://hexagonmath.org/pdf/2611.01066v1) · [Khoruzhii](https://lemmata.iol.berlin/crossing-decomposition/) · [Pokutta](https://lemmata.iol.berlin/energy-shell-crossings/) · [Rossman and Zhu](https://doi.org/10.4230/LIPIcs.ITCS.2026.113) |
| 上游形式化范围 | [OpenAI Mathematics](https://github.com/openai/math) · [欧氏张量几何](https://github.com/openai/math/blob/main/lean/docs/379.md) · [算术张量几何与超越数](https://github.com/openai/math/blob/main/lean/docs/382.md) |

<a id="adding"></a>
## 新增项目 / Adding a project

Use one top-level directory per full paper title. Use the full title of the original edition, including its spaces and capitalization, for the directory name. Keep both language editions together and preserve existing file names when adding a translation.

~~~text
AI4Math/
├── README.md
├── <Full title of one paper>/
│   ├── Paper-en.pdf
│   ├── Paper-zh.pdf
│   └── Proof.lean
└── <Full title of another paper>/
    ├── Paper-en.pdf
    └── Paper-zh.pdf
~~~

新增研究可以使用下面的顺序，保留已有目录及链接。

1. 将中英文两版完整论文 PDF 放入同一个论文全名目录。核对两版的假设、编号、图表与书目。若有配套 Lean 证明，只需放入一套文件。
2. 在目录表追加中英文题名、研究领域、两版 PDF 及配套证明链接。路径中的空格使用 %20，确保链接可以在 GitHub 打开。
3. 在研究说明中写出问题、关键假设、已经证明的范围和未解决的边界。综述、条件推论、有限计算与一般证明应分别说明。
4. 有 Lean 文件时，记录工具链版本、依赖、复核命令和主要声明。若证明只覆盖一个引理，说明它在正文中的位置。
5. 公共仓库保留便于阅读和验证的成果。原始参考文献、排版源文件、临时构建目录、实验日志和个人配置留在独立研究工作区。
6. 发布前从仓库根目录检查链接与路径，再核对生成的 PDF、作者信息和远端提交。对已有稿件的修订可用 Git 提交记录追溯。

<a id="citation"></a>
## 反馈与引用 / Feedback and citation

如发现证明遗漏、计算错误、遗漏的先行文献或复现问题，欢迎[提交 Issue](https://github.com/cyx728/AI4Math/issues)。请注明论文标题、章节或定理编号，以及对应的版本。Lean 复现问题请附工具链版本和报错信息。

Cite the authors in the order printed on the title page, the full title, the manuscript date and a permanent link to the relevant revision. For example, the retrieval paper can be cited as follows.

> GPT-6.3 Astra and Yuxiang Chen. *Two-bank retrieval under nearly uniform queries and finite precision*. AI4Math, independent preprint, 22 December 2026. [Manuscript](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval.pdf).

For a stable link, open the file on GitHub and use its commit-specific permalink. A paper's own list of references identifies the sources for the mathematical statements on which it relies.
