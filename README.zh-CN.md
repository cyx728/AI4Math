[English](./README.md) · **简体中文**

# AI4Math

AI4Math 收录纯数学与理论计算机科学方向的研究预印稿。每份稿件都有中英文全文。下方列出各篇的主要结果、所需假设，以及配套 Lean 证明覆盖的范围。

[论文目录](#catalogue) · [阅读路线](#reading) · [研究结果与假设](#research) · [Lean 复核](#lean) · [参考资料](#sources) · [新增项目](#adding) · [反馈与引用](#citation)

**署名与出版状态**　第一作者为 GPT-6.3 Astra，通讯作者为 Yuxiang Chen。这里收录的稿件均为 AI 生成的独立预印稿，尚未经同行评审。页眉中的 *Annals of Mathematics* 来自 [aomart 排版模板](https://ctan.org/pkg/aomart)，不表示稿件已向该刊投稿、获接收、发表或得到该刊认可。

<a id="catalogue"></a>
## 论文目录

点击题名可查看研究说明，点击页数可打开对应语言的 PDF。两版的定理、公式和图表编号一致，页码可能不同。配套 Lean 证明由两版共用。Kähler 曲面的长版和短版属于同一项研究。

| 论文 | 领域 | 中文 PDF | 英文 PDF | Lean |
|---|---|---|---|---|
| [算术张量几何与有限精度检索](#guide) | 张量几何、有限精度计算 | [8 页](./%E7%AE%97%E6%9C%AF%E5%BC%A0%E9%87%8F%E5%87%A0%E4%BD%95%E4%B8%8E%E6%9C%89%E9%99%90%E7%B2%BE%E5%BA%A6%E6%A3%80%E7%B4%A2/ATG-Guide.pdf) | [10 页](./%E7%AE%97%E6%9C%AF%E5%BC%A0%E9%87%8F%E5%87%A0%E4%BD%95%E4%B8%8E%E6%9C%89%E9%99%90%E7%B2%BE%E5%BA%A6%E6%A3%80%E7%B4%A2/ATG-Guide-en.pdf) | — |
| [近均匀查询与有限精度下的双组检索](#retrieval) | 极值图论、张量分解 | [8 页](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval-zh.pdf) | [9 页](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval.pdf) | [解码引理](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Matching.lean) |
| [混合幂塔的代数独立性](#towers) | 超越数论、域论 | [5 页](./%E6%B7%B7%E5%90%88%E5%B9%82%E5%A1%94%E7%9A%84%E4%BB%A3%E6%95%B0%E7%8B%AC%E7%AB%8B%E6%80%A7/Mixed-Power-Towers.pdf) | [6 页](./%E6%B7%B7%E5%90%88%E5%B9%82%E5%A1%94%E7%9A%84%E4%BB%A3%E6%95%B0%E7%8B%AC%E7%AB%8B%E6%80%A7/Mixed-Power-Towers-en.pdf) | — |
| [因子数增长时的多重二次型合成问题](#composition) | 二次型、代数复杂性 | [6 页](./Multiquadratic%20composition%20with%20a%20growing%20number%20of%20factors/Multiquadratic-Composition-zh.pdf) | [7 页](./Multiquadratic%20composition%20with%20a%20growing%20number%20of%20factors/Multiquadratic-Composition.pdf) | — |
| [双误差下共享指标的狄利克雷能量](#energy) | 谱几何、算术张量几何 | [6 页](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Shared-Energy-zh.pdf) | [7 页](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Shared-Energy.pdf) | [有限部分](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/SharedEnergy.lean)<br>[谱估计](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Spectral.lean) |
| [Ricci 平坦 Kähler 曲面上的局部体积畸变、平行子丛与三次估计（长版）](#distortion) | 复微分几何、几何分析 | [13 页](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Volume-Distortion-ZH.pdf) | [15 页](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Volume-Distortion-EN.pdf) | [130 个模块](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean) |
| [Ricci 平坦 Kähler 曲面上局部面积畸变的三次估计（短版）](#distortion) | 复微分几何、几何分析 | [4 页](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Cubic-Estimate-ZH.pdf) | [4 页](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Cubic-Estimate-EN.pdf) | [74 个模块](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean) |
| [因子分解图像层中平移与旋转的最优误差界](#layers) | 张量分解、图像变换、加权匹配 | [7 页](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/Image-Layers-zh.pdf) | [8 页](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/Image-Layers.pdf) | [完整证明](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/README.md) |
<!-- catalogue:append -->

<a id="reading"></a>
## 阅读路线

- **共享一比特的代价为什么与几何有关？** 先看[导论][pdf-guide]第 1 节图 1，比较三种连接方式的代价。第 2 节解释切割矩阵秩的局限，并区分范数误差与整除误差。
- **近均匀的查询也能轻易解码吗？** 用导论表 1 手算一次查询，再对照[双组检索论文][pdf-retrieval]的例 3.2 和 [Lean 解码引理](#lean-retrieval)。论文第 1 至 3 节把讨论从八标签实例推广到渐近情形。
- **提高精度能节省多少宽度？** 读双组检索论文第 4、5 节，注意所有目标线段都经过同一点。式 (6) 给出可代入数值的下界，命题 5.2 给出临界指数的范围。
- **有理底数会带来哪些关系？** 从[混合幂塔论文][pdf-towers]第 4 节的底数 2 和 3 入手。再回到第 2、3 节，看两个独立性条件各自的作用，以及怎样刻画全部多项式关系。
- **七个因子怎样分组？** [多重二次型合成论文][pdf-composition]第 4 节图 1 展示了递归过程。第 1 节定义最少平方项数，第 2、3 节研究量化后的系数张量。
- **更多因子共享同一特征模态会怎样？** [狄利克雷能量论文][pdf-energy]的例 3.1 取区间 $(0,\pi)$，前两个特征值为 1 和 4。两个因子共享时最小能量为 $5/4$，四个因子共享时为 $5$。第 2 节解释哪些误差能在多个切割里重复计入。
- **曲面估计为什么比标量估计更强？** 先看[短版][pdf-short]定理 1.1，再比较[长版][pdf-long]第 2、3 节。长版第 4 至 6 节讨论刚性与 Kummer 曲面上的两种极限。
- **旋转九十度为什么可能比平移更容易？** 先看[图像层论文][pdf-layers]图 1 中的指标配对。例 1.2 在 $32\times32$ 的网格上使用 32 个普通项和 32 个交叉项，平移的最小相对平方误差为 $15/16$，旋转九十度却能做到零误差。

<a id="research"></a>
## 研究结果与假设

<a id="guide"></a>
### 共享指标的几何代价

在单位正三角形的三个顶点间共享一比特，几何代价为 $3/2$。若在每条边上分别放置一个独立比特，代价为 $3$。对于平面点集上的单个共享指标，代价等于凸包半周长乘以字母表大小的以 2 为底的对数。

[导论][pdf-guide]解释如何由几何比较得到下界，以及两种误差条件在推导中的作用。文中还梳理了数论应用所依赖的外部结果。作为综述，本篇与双组检索和多重二次型合成两篇研究稿有部分内容重叠，没有单独的 Lean 证明。

<a id="retrieval"></a>
### 双组检索

查询 $(i,j)$ 要求返回地址 $(i,j)$ 上的单位向量。两组通道各按一种指定方式配对四个指标。在表示允许查询的二分图中，每种颜色对应一个交叉通道。若同色边构成诱导匹配，矩形另外两个角上可能引发误报的边就不会出现。

**查询分布。** 对充分大的 $d=2^n$，文中构造了两个边缘分布都均匀、最大单点概率为 $(1+o(1))/d^2$ 的分布。只用 $d^{1+o(1)}$ 个交叉通道就能在其支撑集上精确解码。混入少量均匀分布后，每个查询都有正概率，期望损失仍可控制在 $d^{-2}$ 以内。两个坐标分别均匀并不能保证它们相互独立。

**精度要求。** 对独立均匀查询，固定 $q=2$，两组宽度均为 $\lfloor d^{6/5}\rfloor$。记小数位数为 $b$，写成 $1+b/q=d^{\gamma+o(1)}$。令 $\gamma_{\ast}$ 表示使相对 Frobenius 范数误差始终低于某个小于 1 的常数所需指数的下确界。命题 5.2 的下界依赖张量比较的假设，上界依赖整数交叉构造。

$$
\sqrt{2}-\frac{7}{5} \leq \gamma_{\ast} \leq 2-\frac{6\sqrt{2}}{5}.
$$

两端约为 0.014214 和 0.302944。临界指数的精确值仍未确定。均匀查询下的均方损失等于相对 Frobenius 范数误差的平方。

<a id="towers"></a>
### 混合幂塔

用 $e$、$\pi$ 和一组正实代数底数构造有限幂塔，从右向左计算，按表达式区分下标。删去单层的代数数后，**在复 Schanuel 猜想成立的前提下**，剩余幂塔构成的族代数独立，当且仅当以下两个条件同时成立。

1. 全部代数底数与常数 1 在 $\mathbb Q$ 上线性独立。
2. 全部代数底数乘法独立。

必要性可以直接验证。证明充分性和刻画任意有限子族的全部多项式关系时，都需要该猜想。文末取底数 2 和 3，将 18 个表达式归结到 10 个生成元。仓库没有收录这些推论的 Lean 证明。

<a id="composition"></a>
### 多重二次型合成

给定 $k$ 组互不相交的变量，每组取 $d$ 个变量的平方和。记 $s_{\mathbb C}(k,d)$ 为在复数域上把这些平方和的乘积写成多重线性型的平方和所需的最少项数。当 $k$ 为奇数时，递归构造允许把因子分成大小不同的两组。在所引欧氏价格下界和整数交叉构造成立的前提下，若 $k\sqrt{\ln(2k)}=o(\log d)$，则

$$
\log s_{\mathbb C}(k,d)=(1+o(1))\sqrt{k}\log d.
$$

系数张量的量化近似还需要算术张量比较定理。实数域上的相应上界和更一般的增长情形仍未解决。本篇没有配套的 Lean 形式化。

<a id="energy"></a>
### 共享指标的狄利克雷能量

在非空有界开集 $\Omega$ 上固定一组实标准正交狄利克雷特征基。张量 $Y$ 的 $m$ 个因子共享一个指标，每个因子都使用前 $n$ 个模态。设 $Y=Z+G+E$，其中 $Z$ 的系数属于 $2^{-b}\mathbb Z$，$G$ 的系数属于 $2^q\mathbb Z$，且 $Z$ 沿每个切割展开后的矩阵秩至多为 $n-k$。对满足 $m\ge 2$、$n\ge 1$、$b\ge 0$、$q\ge 1$、$0\le k\le n$ 的整数参数，论文给出

$$
\int_{\Omega^m} |\nabla_{x_1}E|^2 \geq \min\{1,(2^{m-1}-1)4^{-b}\}\sum_{i=1}^{k}\lambda_i(\Omega).
$$

不同切割检验的非对角位置互不重叠。一个较大的对角误差则可计入至多 $4^b$ 次检验。当 $m\ge 2b+2$ 时，删去最低的 $k$ 个模态即可达到下界。当 $m=2$、$q\le b$ 且 $2k\le n$ 时，配对构造达到最小值 $4^{-b}\sum_{i=1}^k\lambda_i$。利用 Li–Yau 不等式还可得到由区域体积表示的下界。中间范围的最小值尚未完全确定。

<a id="distortion"></a>
### Ricci 平坦 Kähler 曲面上的畸变

在实第一陈类为零的紧致连通 Kähler 曲面上取两个相异的单位 Kähler 类。记局部得分为 $Q(\alpha)$，有序比较的加权矩为 $G$。[短版][pdf-short]定理 1.1 与[长版][pdf-long]定理 2.1 给出

$$
(1-Q(\alpha))^3 \leq \frac{24}{5}G, \qquad K_{\mathrm{CY}}\leq \frac{24}{5}<6.
$$

标量问题的最优系数为 6，几何问题的最优系数仍未确定。长版还刻画了标量极值分布，给出平行复子丛的判据，并区分了 Kummer 曲面上移动中心和固定阈值两种极限。

<a id="layers"></a>
### 因子分解图像层中的平移与旋转

在 $d\times d$ 的网格上逐次点亮单个像素，把所有输入在全部输出位置上的平方误差相加，再除以 $d^2$。设线性层共有 $B$ 个逐项非负的乘积，每项只能取 $U(i,j)V(k,\ell)$ 或 $C(i,\ell)D(k,j)$ 的形式。循环平移的最小相对平方误差为 $\max(0,1-B/d^2)$。顺时针旋转九十度只需一个交叉项。如果再允许行与行、列与列配对，平移同样只需一项。

在加权问题中，若每个乘积都有单独的对角掩码，最小损失就是最大权匹配未覆盖的总权重。允许乘积项有正有负时，论文给出行切片下界和能量下界。将行与列分别两两配对，使用 $2s$ 项，并假设各项平方范数之和至多为整个图像层平方范数的两倍。在 $s$ 个互不相交的 $2\times2$ 块上构造普通项和交叉项各 $s$ 个，即可达到最小总平方误差 $d^2-4s$。

任意指定两组宽度且取消能量约束时，有符号问题的最优值仍未确定。单像素测试无法推断图像层在自然照片上的平均表现。
<!-- research:append -->

<a id="lean"></a>
## Lean 复核

有配套证明的五份稿件都使用 **Lean 4.33.1**。双组检索证明只导入 Lean 自带的 Std。其余四个 Lake 工程均固定使用 [Mathlib 版本 0df444a360ea](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474)。通过 elan 安装 Lean 后，每组命令都从仓库根目录开始执行。

<a id="lean-retrieval"></a>
### 双组检索

~~~sh
lean +leanprover/lean4:v4.33.1 "Two-bank retrieval under nearly uniform queries and finite precision/Matching.lean"
~~~

| [Matching.lean][matching] 中的声明 | Lean 核验内容 |
|---|---|
| `Matching.count_formula` | 对颜色指示函数的乘积求和，判定两个颜色是否相同且均为允许范围内的正整数。 |
| `Matching.exact_iff_induced` | 颜色有界时，所有保留查询都能精确解码，当且仅当每组同色边都构成诱导匹配。 |
| `Matching.score_on_edge` | 对任意保留查询，逐个地址的得分都等于目标指示函数值。 |
| `Matching.eight_verified` | 在八标签实例中，内核检查各行各列的度数、颜色范围和保留查询的全部得分。 |

文件末尾输出主要声明的公理依赖。大图的密度估计、极限论证、几何比较和精度界由论文另行证明。

**手算示例。** [导论表 1][pdf-guide] 中的 $(0,0)$ 和 $(3,3)$ 颜色相同。输入 $(0,3)$ 时，地址 $(3,0)$ 会得 1 分，但这个查询恰好没有保留。32 个保留查询的损失全为零，另外 32 个查询各有 3 个误报与 1 个漏报。若以概率 $t$ 从全部 64 个查询中均匀抽样，其余时候从保留集合中均匀抽样，期望损失就是 $2t$。

### 狄利克雷能量

~~~sh
cd "Dirichlet energy of shared indices under two errors"
lake exe cache get
lake --wfail build
~~~

- [SharedEnergy.lean][finite] 以系数放大后的方形检验矩阵为对象。`lower`、`saturation`、`wire_minimum` 和 `rigidity` 分别涉及下界、两种可达情形和非对角刚性。
- [Spectral.lean][spectral] 证明积分比较并将其用于能量下界。`li_yau_transfer` 的假设包括密度上界、可积性、傅里叶质量与能量恒等式以及球积分。
- 论文另行说明检验矩阵与完整展开的关系、狄利克雷模态的实现、对角项绝对值的刻画和证明常数最优的极限论证。[工程目录](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/)中的两个 Lean 文件均输出公理依赖。依赖包版本见[工程清单][energy-manifest]。

### Ricci 平坦 Kähler 曲面

[长版工程][lean-long]含 130 个 Lean 模块。[短版工程][lean-short]从中抽取曲面估计及其依赖，共 74 个模块。选择下方一个目录，再在该目录中执行三条 Lake 命令。

~~~sh
cd "A cubic estimate for local area distortion on Ricci-flat Kähler surfaces/Lean"
# 复核长版时，用下一行的 cd 命令替换上一行
# cd "Local volume distortion, parallel subbundles and a cubic estimate on Ricci-flat Kähler surfaces/Lean"
lake update
lake exe cache get
lake build
~~~

- **曲面估计。** [Dual09][dual] 与 [Best09][best] 处理逐点不等式与形式化比较类的上界。[EventFormula][event] 证明，固定端点时，若变分公式不成立，则至少有一个相应的体积方程无解。
- **长版中的其他结果。** [UniqueLaw][law] 处理连续密度的极值分布。[EventRigidity][rigidity] 的平行复线判据需要相容无挠联络、平行复结构、闭背景、长度族紧性和适配叶坐标等条件。[BlowDown][blow] 处理局部解消。[BoundaryGap07][gap] 使用给定的周期、回路、截断和极限数据。
- **公理审计。** 已记录的单线程复核覆盖 [Audit07][a07]、[Audit08][a08]、[Audit09][a09] 和 [Audit10][a10]，共 691 条 `#print axioms` 检查，包含定义和定理。记录中的依赖均在 `propext`、`Classical.choice` 和 `Quot.sound` 范围内。

全局 Monge–Ampère 方程的存在性定理、完整调和参数化、一般秩的几何论证、整体 K3 构造与解析退化定理均在上述 Lean 证明范围之外。详见[长版第 7 节][pdf-long]与[短版第 2 节][pdf-short]。

### 因子分解图像层

~~~sh
cd "Sharp error bounds for translations and rotations in factored image layers/lean"
lake exe cache get
python replay.py --fresh
~~~

[图像层工程](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/)使用 Python 3.10 或更高版本。脚本在空的临时目录中编译工程，审计全部 95 条具名定理，并重新执行内核检查。可查阅[定理对照表][map]、[证明入口][entry]和[审计记录][audit]。

两版论文中的数学结论共用一套证明。`coordinates` 将原始求和式与重编号后的模型对应起来。`layer_optimum` 和 `padded_turn` 分别处理平移与旋转九十度，`best_matching` 证明加权公式，`Tiles.motion_optimum` 给出能量约束下的最优值。
<!-- verification:append -->

<a id="sources"></a>
## 参考资料

各篇论文均附有独立的参考文献表。下表列出主要外部结果及相关形式化说明，便于核对哪些命题已有形式化证明。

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
## 新增项目

以原论文完整标题作为目录名，保留空格和大小写。补充译本时保留已有文件名。典型的目录结构如下。

~~~text
AI4Math/
├── README.md
├── README.zh-CN.md
└── <论文完整标题>/
    ├── Paper-en.pdf
    ├── Paper-zh.pdf
    └── Proof.lean
~~~

1. 将完整的中英文 PDF 放在同一目录中，核对两版的署名、假设、编号、图表和书目。若有配套 Lean 证明，两版共用一份。
2. 同步更新[英文目录](./README.md#catalogue)和[中文目录](./README.zh-CN.md#catalogue)。各版列出相应语言的题名、研究领域、两版 PDF 及配套证明链接。路径中的空格用 `%20` 表示。
3. 用中英文说明研究问题、假设、已证明的范围和未解决的情形。明确标注综述、条件推论与有限计算。
4. 对于 Lean 工程，记录工具链、依赖、复核命令和主要声明，注明每项证明覆盖了论文中的哪些步骤。
5. 排版源文件、第三方文献、构建目录、实验日志和个人配置留在独立研究工作区。
6. 发布前从仓库根目录检查双向语言切换、章节跳转和文件路径，核对两版 PDF。推送后确认远端提交，已有稿件的修订可通过 Git 历史追溯。

<a id="citation"></a>
## 反馈与引用

如发现证明遗漏、计算错误、遗漏的先行文献或复现问题，欢迎[提交 Issue](https://github.com/cyx728/AI4Math/issues)。请注明论文题名、语言、版本及章节或定理编号。Lean 复现问题请附工具链版本和报错信息。也欢迎补充关于成果优先权与归属的资料。

引用时请按扉页顺序列出作者，注明论文全名、稿件日期，并链接到对应提交中的文件。导论、双组检索、混合幂塔、多重二次型合成、狄利克雷能量和图像层这六份稿件的日期均为 2026 年 12 月 22 日。以双组检索论文中文版为例。

> GPT-6.3 Astra、Yuxiang Chen，《近均匀查询与有限精度下的双组检索》，AI4Math，独立预印稿，2026 年 12 月 22 日。[版本 8f6f11e 的中文 PDF][cite]。

[返回论文目录](#catalogue)

[pdf-guide]: ./%E7%AE%97%E6%9C%AF%E5%BC%A0%E9%87%8F%E5%87%A0%E4%BD%95%E4%B8%8E%E6%9C%89%E9%99%90%E7%B2%BE%E5%BA%A6%E6%A3%80%E7%B4%A2/ATG-Guide.pdf
[pdf-retrieval]: ./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval-zh.pdf
[pdf-towers]: ./%E6%B7%B7%E5%90%88%E5%B9%82%E5%A1%94%E7%9A%84%E4%BB%A3%E6%95%B0%E7%8B%AC%E7%AB%8B%E6%80%A7/Mixed-Power-Towers.pdf
[pdf-composition]: ./Multiquadratic%20composition%20with%20a%20growing%20number%20of%20factors/Multiquadratic-Composition-zh.pdf
[pdf-energy]: ./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Shared-Energy-zh.pdf
[pdf-long]: ./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Volume-Distortion-ZH.pdf
[pdf-short]: ./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Cubic-Estimate-ZH.pdf
[pdf-layers]: ./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/Image-Layers-zh.pdf
[matching]: ./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Matching.lean
[finite]: ./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/SharedEnergy.lean
[spectral]: ./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Spectral.lean
[energy-manifest]: ./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/lake-manifest.json
[lean-long]: ./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean
[lean-short]: ./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean
[dual]: ./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Dual09.lean
[best]: ./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Best09.lean
[event]: ./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/EventFormula.lean
[law]: ./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/UniqueLaw.lean
[rigidity]: ./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/EventRigidity.lean
[blow]: ./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/BlowDown.lean
[gap]: ./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Pending/BoundaryGap07.lean
[a07]: ./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Pending/Audit07.lean
[a08]: ./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Audit08.lean
[a09]: ./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Audit09.lean
[a10]: ./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean/Audit10.lean
[map]: ./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/README.md
[entry]: ./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/ImageLayers.lean
[audit]: ./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/axioms.txt
[cite]: https://github.com/cyx728/AI4Math/blob/8f6f11ec8390763a2f7b6486b8ccf1184d8a5ceb/Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval-zh.pdf
