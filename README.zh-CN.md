[English](./README.md) · **简体中文**

# AI4Math

AI4Math 收录纯数学、理论计算机科学与应用统计方向的研究预印稿。每项研究均提供中英文短版和标准版。下方列出各篇的主要结果、所需假设，以及配套 Lean 证明覆盖的范围。

[论文目录](#catalogue) · [OpenGoat 验证记录](#opengoat) · [阅读路线](#reading) · [研究结果与假设](#research) · [Lean 复核](#lean) · [参考资料](#sources) · [新增项目](#adding) · [反馈与引用](#citation)

**署名与出版状态**　第一作者为 GPT-6.3 Astra，通讯作者为 Yuxiang Chen。这里收录的稿件均为 AI 生成的独立预印稿，尚未经同行评审。页眉中的 *Annals of Mathematics* 来自 [aomart 排版模板](https://ctan.org/pkg/aomart)，不表示稿件已向该刊投稿、获接收、发表或得到该刊认可。

**1 月新增** · [最优参数界](#rank-one-sections) · [分块矩阵的秩](#jordan-block-ranks) · [四点着色](#four-point-traces) · [四道新增的本地证明](#opengoat-20270101)

**12 月新增** · [13,121 篇论文的数值分布](#log-numbers) · [四道通过平台审核的证明题](#opengoat) · [字母矩阵压缩的支撑下界](#sparse-letter-compression)

<a id="catalogue"></a>
## 论文目录

每项研究都有中文和英文的标准版与短版。短版给出主要结论和推导思路，标准版展开证明与适用条件。点击题名可查看研究说明，点击页数可打开 PDF。两种语言的对应章节沿用相同的定理、公式和图表编号，页码因版本而异。配套 Lean 证明由同一研究的四版共用。

| 论文 | 领域 | 中文 PDF | 英文 PDF | Lean |
|---|---|---|---|---|
| [算术张量几何与有限精度检索](#guide) | 张量几何、有限精度计算 | [标准版 · 8 页](./ATG-Guide%20%282026-12-22%29/ATG-Guide_Std_zh-cn.pdf)<br>[短版 · 5 页](./ATG-Guide%20%282026-12-22%29/ATG-Guide_Short_zh-cn.pdf) | [标准版 · 10 页](./ATG-Guide%20%282026-12-22%29/ATG-Guide_Std_en.pdf)<br>[短版 · 6 页](./ATG-Guide%20%282026-12-22%29/ATG-Guide_Short_en.pdf) | — |
| [近均匀查询与有限精度下的双组检索](#retrieval) | 极值图论、张量分解 | [标准版 · 8 页](./Two-Bank-Retrieval%20%282026-12-22%29/Two-Bank-Retrieval_Std_zh-cn.pdf)<br>[短版 · 4 页](./Two-Bank-Retrieval%20%282026-12-22%29/Two-Bank-Retrieval_Short_zh-cn.pdf) | [标准版 · 9 页](./Two-Bank-Retrieval%20%282026-12-22%29/Two-Bank-Retrieval_Std_en.pdf)<br>[短版 · 5 页](./Two-Bank-Retrieval%20%282026-12-22%29/Two-Bank-Retrieval_Short_en.pdf) | [解码引理](./Two-Bank-Retrieval%20%282026-12-22%29/Matching.lean) |
| [混合幂塔的代数独立性](#towers) | 超越数论、域论 | [标准版 · 5 页](./Mixed-Power-Towers%20%282026-12-22%29/Mixed-Power-Towers_Std_zh-cn.pdf)<br>[短版 · 3 页](./Mixed-Power-Towers%20%282026-12-22%29/Mixed-Power-Towers_Short_zh-cn.pdf) | [标准版 · 6 页](./Mixed-Power-Towers%20%282026-12-22%29/Mixed-Power-Towers_Std_en.pdf)<br>[短版 · 4 页](./Mixed-Power-Towers%20%282026-12-22%29/Mixed-Power-Towers_Short_en.pdf) | — |
| [因子数增长时的多重二次型合成问题](#composition) | 二次型、代数复杂性 | [标准版 · 6 页](./Multiquadratic-Composition%20%282026-12-22%29/Multiquadratic-Composition_Std_zh-cn.pdf)<br>[短版 · 4 页](./Multiquadratic-Composition%20%282026-12-22%29/Multiquadratic-Composition_Short_zh-cn.pdf) | [标准版 · 7 页](./Multiquadratic-Composition%20%282026-12-22%29/Multiquadratic-Composition_Std_en.pdf)<br>[短版 · 4 页](./Multiquadratic-Composition%20%282026-12-22%29/Multiquadratic-Composition_Short_en.pdf) | — |
| [双误差下共享指标的狄利克雷能量](#energy) | 谱几何、算术张量几何 | [标准版 · 6 页](./Shared-Index-Energy%20%282026-12-22%29/Shared-Index-Energy_Std_zh-cn.pdf)<br>[短版 · 3 页](./Shared-Index-Energy%20%282026-12-22%29/Shared-Index-Energy_Short_zh-cn.pdf) | [标准版 · 7 页](./Shared-Index-Energy%20%282026-12-22%29/Shared-Index-Energy_Std_en.pdf)<br>[短版 · 3 页](./Shared-Index-Energy%20%282026-12-22%29/Shared-Index-Energy_Short_en.pdf) | [有限部分](./Shared-Index-Energy%20%282026-12-22%29/SharedEnergy.lean)<br>[谱估计](./Shared-Index-Energy%20%282026-12-22%29/Spectral.lean) |
| [Ricci 平坦 Kähler 曲面上的局部体积畸变、平行子丛与三次估计](#distortion)<br>短版题名为 [Ricci 平坦 Kähler 曲面上局部面积畸变的三次估计](#distortion) | 复微分几何、几何分析 | [标准版 · 13 页](./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Std_zh-cn.pdf)<br>[短版 · 5 页](./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Short_zh-cn.pdf) | [标准版 · 15 页](./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Std_en.pdf)<br>[短版 · 5 页](./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Short_en.pdf) | [130 个模块](./Ricci-Flat-Distortion%20%282026-12-22%29/Lean) |
| [因子分解图像层中平移与旋转的最优误差界](#layers) | 张量分解、图像变换、加权匹配 | [标准版 · 7 页](./Image-Layers%20%282026-12-22%29/Image-Layers_Std_zh-cn.pdf)<br>[短版 · 5 页](./Image-Layers%20%282026-12-22%29/Image-Layers_Short_zh-cn.pdf) | [标准版 · 8 页](./Image-Layers%20%282026-12-22%29/Image-Layers_Std_en.pdf)<br>[短版 · 6 页](./Image-Layers%20%282026-12-22%29/Image-Layers_Short_en.pdf) | [完整证明](./Image-Layers%20%282026-12-22%29/lean/README.md) |
| [热流下共享指标代价的切割公式](#heat-cuts) | 热流、超图全变差 | [标准版 · 5 页](./Heat-Cut-Prices%20%282026-12-22%29/Heat-Cut-Prices_Std_zh-cn.pdf)<br>[短版 · 4 页](./Heat-Cut-Prices%20%282026-12-22%29/Heat-Cut-Prices_Short_zh-cn.pdf) | [标准版 · 6 页](./Heat-Cut-Prices%20%282026-12-22%29/Heat-Cut-Prices_Std_en.pdf)<br>[短版 · 5 页](./Heat-Cut-Prices%20%282026-12-22%29/Heat-Cut-Prices_Short_en.pdf) | [HeatCuts.lean](./Heat-Cut-Prices%20%282026-12-22%29/HeatCuts.lean) |
| [星形网络的径向约束与共享指标](#radial-star) | 凸几何、支撑函数 | [标准版 · 5 页](./Radial-Star-Prices%20%282026-12-22%29/Radial-Star-Prices_Std_zh-cn.pdf)<br>[短版 · 4 页](./Radial-Star-Prices%20%282026-12-22%29/Radial-Star-Prices_Short_zh-cn.pdf) | [标准版 · 5 页](./Radial-Star-Prices%20%282026-12-22%29/Radial-Star-Prices_Std_en.pdf)<br>[短版 · 4 页](./Radial-Star-Prices%20%282026-12-22%29/Radial-Star-Prices_Short_en.pdf) | [StarAngles.lean](./Radial-Star-Prices%20%282026-12-22%29/StarAngles.lean) |
| [狄利克雷能量约束下的三端张量代价](#terminal-energy) | 几何分析、电网络 | [标准版 · 5 页](./Three-Terminal-Energy%20%282026-12-22%29/Three-Terminal-Energy_Std_zh-cn.pdf)<br>[短版 · 4 页](./Three-Terminal-Energy%20%282026-12-22%29/Three-Terminal-Energy_Short_zh-cn.pdf) | [标准版 · 6 页](./Three-Terminal-Energy%20%282026-12-22%29/Three-Terminal-Energy_Std_en.pdf)<br>[短版 · 5 页](./Three-Terminal-Energy%20%282026-12-22%29/Three-Terminal-Energy_Short_en.pdf) | [TerminalEnergy.lean](./Three-Terminal-Energy%20%282026-12-22%29/TerminalEnergy.lean) |
| [对数尺度下科学论文数值分布的跨学科比较](#log-numbers) | 应用统计、科学计量 | [标准版 · 8 页](./Log-Number-Profiles%20%282026-12-25%29/Log-Number-Profiles_Std_zh-cn.pdf)<br>[短版 · 6 页](./Log-Number-Profiles%20%282026-12-25%29/Log-Number-Profiles_Short_zh-cn.pdf) | [标准版 · 9 页](./Log-Number-Profiles%20%282026-12-25%29/Log-Number-Profiles_Std_en.pdf)<br>[短版 · 7 页](./Log-Number-Profiles%20%282026-12-25%29/Log-Number-Profiles_Short_en.pdf) | [研究说明](./Log-Number-Profiles%20%282026-12-25%29/README.md)<br>[PhaseMass.lean](./Log-Number-Profiles%20%282026-12-25%29/PhaseMass.lean) |
| [四个加边子式的零点重数锐界](#border-multiplicity) | 稀疏多项式、行列式 | [标准版 · 4 页](./Border-Minor-Multiplicity%20%282026-12-29%29/Border-Minor-Multiplicity_Std_zh-cn.pdf)<br>[短版 · 3 页](./Border-Minor-Multiplicity%20%282026-12-29%29/Border-Minor-Multiplicity_Short_zh-cn.pdf) | [标准版 · 4 页](./Border-Minor-Multiplicity%20%282026-12-29%29/Border-Minor-Multiplicity_Std_en.pdf)<br>[短版 · 3 页](./Border-Minor-Multiplicity%20%282026-12-29%29/Border-Minor-Multiplicity_Short_en.pdf) | [文件与定理](./Border-Minor-Multiplicity%20%282026-12-29%29/README.md) |
| [五阶行列式的六种单变量置零检验](#single-variable-masks) | 行列式、二次型 | [标准版 · 3 页](./Single-Variable-Masks%20%282026-12-29%29/Single-Variable-Masks_Std_zh-cn.pdf)<br>[短版 · 2 页](./Single-Variable-Masks%20%282026-12-29%29/Single-Variable-Masks_Short_zh-cn.pdf) | [标准版 · 3 页](./Single-Variable-Masks%20%282026-12-29%29/Single-Variable-Masks_Std_en.pdf)<br>[短版 · 2 页](./Single-Variable-Masks%20%282026-12-29%29/Single-Variable-Masks_Short_en.pdf) | [文件与定理](./Single-Variable-Masks%20%282026-12-29%29/README.md) |
| [交换环上外积矩阵的伴随矩阵](#outer-product-adjugates) | 线性代数、交换环 | [标准版 · 3 页](./Outer-Product-Adjugates%20%282026-12-29%29/Outer-Product-Adjugates_Std_zh-cn.pdf)<br>[短版 · 2 页](./Outer-Product-Adjugates%20%282026-12-29%29/Outer-Product-Adjugates_Short_zh-cn.pdf) | [标准版 · 3 页](./Outer-Product-Adjugates%20%282026-12-29%29/Outer-Product-Adjugates_Std_en.pdf)<br>[短版 · 2 页](./Outer-Product-Adjugates%20%282026-12-29%29/Outer-Product-Adjugates_Short_en.pdf) | [文件与定理](./Outer-Product-Adjugates%20%282026-12-29%29/README.md) |
| [九点关联矩阵的最小秩](#nine-point-rank) | 关联几何、矩阵秩 | [标准版 · 4 页](./Nine-Point-Rank%20%282026-12-29%29/Nine-Point-Rank_Std_zh-cn.pdf)<br>[短版 · 2 页](./Nine-Point-Rank%20%282026-12-29%29/Nine-Point-Rank_Short_zh-cn.pdf) | [标准版 · 4 页](./Nine-Point-Rank%20%282026-12-29%29/Nine-Point-Rank_Std_en.pdf)<br>[短版 · 2 页](./Nine-Point-Rank%20%282026-12-29%29/Nine-Point-Rank_Short_en.pdf) | [文件与定理](./Nine-Point-Rank%20%282026-12-29%29/README.md) |
| [三次单位根相位与一个非奇异符号矩阵](#cubic-signs) | 矩阵秩、单位根 | [标准版 · 4 页](./Cubic-Sign-Matrices%20%282026-12-29%29/Cubic-Sign-Matrices_Std_zh-cn.pdf)<br>[短版 · 3 页](./Cubic-Sign-Matrices%20%282026-12-29%29/Cubic-Sign-Matrices_Short_zh-cn.pdf) | [标准版 · 5 页](./Cubic-Sign-Matrices%20%282026-12-29%29/Cubic-Sign-Matrices_Std_en.pdf)<br>[短版 · 4 页](./Cubic-Sign-Matrices%20%282026-12-29%29/Cubic-Sign-Matrices_Short_en.pdf) | [文件与定理](./Cubic-Sign-Matrices%20%282026-12-29%29/README.md) |
| [由五阶行列式得到的二次型](#rational-forms) | 二次型、行列式 | [标准版 · 4 页](./Rational-Form-Certificates%20%282026-12-29%29/Rational-Form-Certificates_Std_zh-cn.pdf)<br>[短版 · 3 页](./Rational-Form-Certificates%20%282026-12-29%29/Rational-Form-Certificates_Short_zh-cn.pdf) | [标准版 · 4 页](./Rational-Form-Certificates%20%282026-12-29%29/Rational-Form-Certificates_Std_en.pdf)<br>[短版 · 3 页](./Rational-Form-Certificates%20%282026-12-29%29/Rational-Form-Certificates_Short_en.pdf) | [文件与定理](./Rational-Form-Certificates%20%282026-12-29%29/README.md) |
| [带符号最大子式与三个边界行](#signed-minors) | 最大子式、关联矩阵 | [标准版 · 4 页](./Signed-Boundary-Minors%20%282026-12-29%29/Signed-Boundary-Minors_Std_zh-cn.pdf)<br>[短版 · 4 页](./Signed-Boundary-Minors%20%282026-12-29%29/Signed-Boundary-Minors_Short_zh-cn.pdf) | [标准版 · 5 页](./Signed-Boundary-Minors%20%282026-12-29%29/Signed-Boundary-Minors_Std_en.pdf)<br>[短版 · 4 页](./Signed-Boundary-Minors%20%282026-12-29%29/Signed-Boundary-Minors_Short_en.pdf) | [文件与定理](./Signed-Boundary-Minors%20%282026-12-29%29/README.md) |
| [代数余子式恒等式与稀疏矩阵块的最小阶数](#cofactor-switching) | 代数余子式、稀疏零一矩阵 | [标准版 · 6 页](./Cofactor-Switching%20%282026-12-29%29/Cofactor-Switching_Std_zh-cn.pdf)<br>[短版 · 5 页](./Cofactor-Switching%20%282026-12-29%29/Cofactor-Switching_Short_zh-cn.pdf) | [标准版 · 6 页](./Cofactor-Switching%20%282026-12-29%29/Cofactor-Switching_Std_en.pdf)<br>[短版 · 5 页](./Cofactor-Switching%20%282026-12-29%29/Cofactor-Switching_Short_en.pdf) | [文件与定理](./Cofactor-Switching%20%282026-12-29%29/README.md) |
| [初等对称多项式的线性式乘积分解](#symmetric-products) | 初等对称多项式、仿射线性式 | [标准版 · 3 页](./Symmetric-Polynomial-Products%20%282026-12-29%29/Symmetric-Polynomial-Products_Std_zh-cn.pdf)<br>[短版 · 3 页](./Symmetric-Polynomial-Products%20%282026-12-29%29/Symmetric-Polynomial-Products_Short_zh-cn.pdf) | [标准版 · 4 页](./Symmetric-Polynomial-Products%20%282026-12-29%29/Symmetric-Polynomial-Products_Std_en.pdf)<br>[短版 · 3 页](./Symmetric-Polynomial-Products%20%282026-12-29%29/Symmetric-Polynomial-Products_Short_en.pdf) | [文件与定理](./Symmetric-Polynomial-Products%20%282026-12-29%29/README.md) |
| [指数向量、等矩条件与符号取值](#exponent-moments) | 幂和、整系数多项式、沃尔什系数 | [标准版 · 4 页](./Exponent-Moment-Tests%20%282026-12-29%29/Exponent-Moment-Tests_Std_zh-cn.pdf)<br>[短版 · 3 页](./Exponent-Moment-Tests%20%282026-12-29%29/Exponent-Moment-Tests_Short_zh-cn.pdf) | [标准版 · 4 页](./Exponent-Moment-Tests%20%282026-12-29%29/Exponent-Moment-Tests_Std_en.pdf)<br>[短版 · 3 页](./Exponent-Moment-Tests%20%282026-12-29%29/Exponent-Moment-Tests_Short_en.pdf) | [文件与定理](./Exponent-Moment-Tests%20%282026-12-29%29/README.md) |
| [有限域上常值配对的计数](#constant-pairings) | 有限域、对偶空间、极值计数 | [标准版 · 3 页](./Dual-Pairing-Bounds%20%282026-12-29%29/Dual-Pairing-Bounds_Std_zh-cn.pdf)<br>[短版 · 3 页](./Dual-Pairing-Bounds%20%282026-12-29%29/Dual-Pairing-Bounds_Short_zh-cn.pdf) | [标准版 · 3 页](./Dual-Pairing-Bounds%20%282026-12-29%29/Dual-Pairing-Bounds_Std_en.pdf)<br>[短版 · 3 页](./Dual-Pairing-Bounds%20%282026-12-29%29/Dual-Pairing-Bounds_Short_en.pdf) | [文件与定理](./Dual-Pairing-Bounds%20%282026-12-29%29/README.md) |
| [奇环的洛瓦兹数及其实二次型证明](#odd-cycle-theta) | 图谱、半正定矩阵 | [标准版 · 3 页](./Odd-Cycle-Theta%20%282026-12-29%29/Odd-Cycle-Theta_Std_zh-cn.pdf)<br>[短版 · 3 页](./Odd-Cycle-Theta%20%282026-12-29%29/Odd-Cycle-Theta_Short_zh-cn.pdf) | [标准版 · 4 页](./Odd-Cycle-Theta%20%282026-12-29%29/Odd-Cycle-Theta_Std_en.pdf)<br>[短版 · 3 页](./Odd-Cycle-Theta%20%282026-12-29%29/Odd-Cycle-Theta_Short_en.pdf) | [文件与定理](./Odd-Cycle-Theta%20%282026-12-29%29/README.md) |
| [带符号最大子式的九列扩展](#nine-column-extension) | 整数矩阵、最大子式 | [标准版 · 5 页](./Nine-Column-Extension%20%282026-12-29%29/Nine-Column-Extension_Std_zh-cn.pdf)<br>[短版 · 4 页](./Nine-Column-Extension%20%282026-12-29%29/Nine-Column-Extension_Short_zh-cn.pdf) | [标准版 · 5 页](./Nine-Column-Extension%20%282026-12-29%29/Nine-Column-Extension_Std_en.pdf)<br>[短版 · 4 页](./Nine-Column-Extension%20%282026-12-29%29/Nine-Column-Extension_Short_en.pdf) | [文件与定理](./Nine-Column-Extension%20%282026-12-29%29/README.md) |
| [双列块支撑上的符号行列式](#two-block-signs) | 符号矩阵、行列式恒等式 | [标准版 · 3 页](./Two-Block-Signs%20%282026-12-29%29/Two-Block-Signs_Std_zh-cn.pdf)<br>[短版 · 3 页](./Two-Block-Signs%20%282026-12-29%29/Two-Block-Signs_Short_zh-cn.pdf) | [标准版 · 4 页](./Two-Block-Signs%20%282026-12-29%29/Two-Block-Signs_Std_en.pdf)<br>[短版 · 3 页](./Two-Block-Signs%20%282026-12-29%29/Two-Block-Signs_Short_en.pdf) | [文件与定理](./Two-Block-Signs%20%282026-12-29%29/README.md) |
| [严格 Hall 不等式与链覆盖](#hall-chain-covers) | 匹配、有限偏序 | [标准版 · 3 页](./Hall-Chain-Covers%20%282026-12-29%29/Hall-Chain-Covers_Std_zh-cn.pdf)<br>[短版 · 3 页](./Hall-Chain-Covers%20%282026-12-29%29/Hall-Chain-Covers_Short_zh-cn.pdf) | [标准版 · 3 页](./Hall-Chain-Covers%20%282026-12-29%29/Hall-Chain-Covers_Std_en.pdf)<br>[短版 · 3 页](./Hall-Chain-Covers%20%282026-12-29%29/Hall-Chain-Covers_Short_en.pdf) | [文件与定理](./Hall-Chain-Covers%20%282026-12-29%29/README.md) |
| [字母行列式的系数总量与符号](#letter-determinant-bounds) | 行列式、多项式系数 | [标准版 · 3 页](./Letter-Determinant-Bounds%20%282026-12-29%29/Letter-Determinant-Bounds_Std_zh-cn.pdf)<br>[短版 · 3 页](./Letter-Determinant-Bounds%20%282026-12-29%29/Letter-Determinant-Bounds_Short_zh-cn.pdf) | [标准版 · 3 页](./Letter-Determinant-Bounds%20%282026-12-29%29/Letter-Determinant-Bounds_Std_en.pdf)<br>[短版 · 3 页](./Letter-Determinant-Bounds%20%282026-12-29%29/Letter-Determinant-Bounds_Short_en.pdf) | [文件与定理](./Letter-Determinant-Bounds%20%282026-12-29%29/README.md) |
| [字母矩阵压缩的支撑下界](#sparse-letter-compression) | 秩、匹配与矩阵压缩 | [标准版 · 6 页](./Sparse-Letter-Compression%20%282026-12-29%29/Sparse-Letter-Compression_Std_zh-cn.pdf)<br>[短版 · 4 页](./Sparse-Letter-Compression%20%282026-12-29%29/Sparse-Letter-Compression_Short_zh-cn.pdf) | [标准版 · 6 页](./Sparse-Letter-Compression%20%282026-12-29%29/Sparse-Letter-Compression_Std_en.pdf)<br>[短版 · 5 页](./Sparse-Letter-Compression%20%282026-12-29%29/Sparse-Letter-Compression_Short_en.pdf) | [文件与定理](./Sparse-Letter-Compression%20%282026-12-29%29/README.md) |
| [团界与给定顶点序下的向量着色](#vector-colouring-bounds) | 有限图、半正定矩阵 | [标准版 · 3 页](./Vector-Colouring-Bounds%20%282026-12-29%29/Vector-Colouring-Bounds_Std_zh-cn.pdf)<br>[短版 · 3 页](./Vector-Colouring-Bounds%20%282026-12-29%29/Vector-Colouring-Bounds_Short_zh-cn.pdf) | [标准版 · 3 页](./Vector-Colouring-Bounds%20%282026-12-29%29/Vector-Colouring-Bounds_Std_en.pdf)<br>[短版 · 3 页](./Vector-Colouring-Bounds%20%282026-12-29%29/Vector-Colouring-Bounds_Short_en.pdf) | [文件与定理](./Vector-Colouring-Bounds%20%282026-12-29%29/README.md) |
| [线性矩阵族的低秩截面与最优参数界](#rank-one-sections) | 行列式簇、交换代数 | [标准版 · 4 页](./Rank-One-Sections%20%282027-01-01%29/Rank-One-Sections_Std_zh-cn.pdf)<br>[短版 · 3 页](./Rank-One-Sections%20%282027-01-01%29/Rank-One-Sections_Short_zh-cn.pdf) | [标准版 · 5 页](./Rank-One-Sections%20%282027-01-01%29/Rank-One-Sections_Std_en.pdf)<br>[短版 · 4 页](./Rank-One-Sections%20%282027-01-01%29/Rank-One-Sections_Short_en.pdf) | [文件与定理](./Rank-One-Sections%20%282027-01-01%29/README.md) |
| [两族多项式分块矩阵的共同秩公式](#jordan-block-ranks) | 分块矩阵、多项式消元 | [标准版 · 4 页](./Jordan-Block-Ranks%20%282027-01-01%29/Jordan-Block-Ranks_Std_zh-cn.pdf)<br>[短版 · 3 页](./Jordan-Block-Ranks%20%282027-01-01%29/Jordan-Block-Ranks_Short_zh-cn.pdf) | [标准版 · 4 页](./Jordan-Block-Ranks%20%282027-01-01%29/Jordan-Block-Ranks_Std_en.pdf)<br>[短版 · 3 页](./Jordan-Block-Ranks%20%282027-01-01%29/Jordan-Block-Ranks_Short_en.pdf) | [文件与定理](./Jordan-Block-Ranks%20%282027-01-01%29/README.md) |
| [三色着色在四个标记位置上的纯净迹](#four-point-traces) | 有限着色、组合计数 | [标准版 · 3 页](./Four-Point-Traces%20%282027-01-01%29/Four-Point-Traces_Std_zh-cn.pdf)<br>[短版 · 3 页](./Four-Point-Traces%20%282027-01-01%29/Four-Point-Traces_Short_zh-cn.pdf) | [标准版 · 4 页](./Four-Point-Traces%20%282027-01-01%29/Four-Point-Traces_Std_en.pdf)<br>[短版 · 3 页](./Four-Point-Traces%20%282027-01-01%29/Four-Point-Traces_Short_en.pdf) | [文件与定理](./Four-Point-Traces%20%282027-01-01%29/README.md) |
<!-- catalogue:append -->

<a id="reading"></a>
## 阅读路线

- **共享一比特的代价为什么与几何有关？** 先看[导论][pdf-guide]第 1 节图 1，比较三种连接方式的代价。第 2 节解释切割矩阵秩的局限，并区分范数误差与整除误差。
- **近均匀的查询也能轻易解码吗？** 用导论表 1 手算一次查询，再对照[双组检索论文][pdf-retrieval]的例 3.2 和 [Lean 解码引理](#lean-retrieval)。论文第 1 至 3 节把讨论从八标签实例推广到渐近情形。
- **提高精度能节省多少宽度？** 读双组检索论文第 4、5 节，注意所有目标线段都经过同一点。式 (6) 给出可代入数值的下界，命题 5.2 给出临界指数的范围。
- **有理底数会带来哪些关系？** 从[混合幂塔论文][pdf-towers]第 4 节的底数 2 和 3 入手。再回到第 2、3 节，看两个独立性条件各自的作用，以及怎样刻画全部多项式关系。
- **七个因子怎样分组？** [多重二次型合成论文][pdf-composition]第 4 节图 1 展示了递归过程。第 1 节定义最少平方项数，第 2、3 节研究量化后的系数张量。
- **更多因子共享同一特征模态会怎样？** [狄利克雷能量论文][pdf-energy]的例 3.1 取区间 $`(0,\pi)`$，前两个特征值为 1 和 4。两个因子共享时最小能量为 $`5/4`$，四个因子共享时为 $`5`$。第 2 节解释哪些误差能在多个切割里重复计入。
- **曲面估计为什么比标量估计更强？** 先看[短版][pdf-short]定理 2.1，再比较[标准版][pdf-long]第 2、3 节。标准版第 4 至 6 节讨论刚性与 Kummer 曲面上的两种极限。
- **旋转九十度为什么可能比平移更容易？** 先看[图像层论文][pdf-layers]图 1 中的指标配对。例 1.2 在 $`32\times32`$ 的网格上使用 32 个普通项和 32 个交叉项，平移的最小相对平方误差为 $`15/16`$，旋转九十度却能做到零误差。
- **哪种几何约束会改变线网下界？** 可从[三点路径上的热流](#heat-cuts)、[第四个圆盘的临界半径](#radial-star)或[从共线变为三角形的三端布局](#terminal-energy)入手。各文分别讨论几何极值和张量下界。
- **怎样用小行列式核对大矩阵？** 先看[四阶子式](#cubic-signs)和[二次因子](#rational-forms)，再比较[整数逆矩阵](#signed-minors)与[代数余子式条件](#cofactor-switching)的作用。
- **怎样由反证得到最小值？** [九点关联矩阵](#nine-point-rank)用投影下界排除了秩六，再用三组平行线实现秩七。
- **只比较首位数字会漏掉什么？** [对数尺度研究](#log-numbers)比较了有效数恰为 1、2 和 5 的比例。[样本说明](./Log-Number-Profiles%20%282026-12-25%29/README.md)列出了两个语料库的取样范围。

<a id="research"></a>
## 研究结果与假设

<a id="guide"></a>

### 共享指标的几何代价

在单位正三角形的三个顶点间共享一比特，几何代价为 $`3/2`$。若在每条边上分别放置一个独立比特，代价为 $`3`$。对于平面点集上的单个共享指标，代价等于凸包半周长乘以字母表大小的以 2 为底的对数。

[导论][pdf-guide]解释如何由几何比较得到下界，以及两种误差条件在推导中的作用。文中还梳理了数论应用所依赖的外部结果。作为综述，本篇与双组检索和多重二次型合成两篇研究稿有部分内容重叠，没有单独的 Lean 证明。

<a id="retrieval"></a>

### 双组检索

查询 $`(i,j)`$ 要求返回地址 $`(i,j)`$ 上的单位向量。两组通道各按一种指定方式配对四个指标。在表示允许查询的二分图中，每种颜色对应一个交叉通道。若同色边构成诱导匹配，矩形另外两个角上可能引发误报的边就不会出现。

**查询分布。** 对充分大的 $`d=2^n`$，文中构造了两个边缘分布都均匀、最大单点概率为 $`(1+o(1))/d^2`$ 的分布。只用 $`d^{1+o(1)}`$ 个交叉通道就能在其支撑集上精确解码。混入少量均匀分布后，每个查询都有正概率，期望损失仍可控制在 $`d^{-2}`$ 以内。两个坐标分别均匀并不能保证它们相互独立。

**精度要求。** 对独立均匀查询，固定 $`q=2`$，两组宽度均为 $`\lfloor d^{6/5}\rfloor`$。记小数位数为 $`b`$，写成 $`1+b/q=d^{\gamma+o(1)}`$。令 $`\gamma_{\ast}`$ 表示使相对 Frobenius 范数误差始终低于某个小于 1 的常数所需指数的下确界。命题 5.2 的下界依赖张量比较的假设，上界依赖整数交叉构造。

```math
\sqrt{2}-\frac{7}{5} \leq \gamma_{\ast} \leq 2-\frac{6\sqrt{2}}{5}.
```

两端约为 0.014214 和 0.302944。临界指数的精确值仍未确定。均匀查询下的均方损失等于相对 Frobenius 范数误差的平方。

<a id="towers"></a>

### 混合幂塔

用 $`e`$ 和 $`\pi`$ 以及一组正实代数底数构造有限幂塔，从右向左计算，按表达式区分下标。删去单层的代数数后，**在复 Schanuel 猜想成立的前提下**，剩余幂塔构成的族代数独立，当且仅当以下两个条件同时成立。

1. 全部代数底数与常数 1 在 $`ℚ`$ 上线性独立。
2. 全部代数底数乘法独立。

必要性可以直接验证。证明充分性和刻画任意有限子族的全部多项式关系时，都需要该猜想。文末取底数 2 和 3，将 18 个表达式归结到 10 个生成元。仓库没有收录这些推论的 Lean 证明。

<a id="composition"></a>

### 多重二次型合成

给定 $`k`$ 组互不相交的变量，每组取 $`d`$ 个变量的平方和。记 $`s_{ℂ}(k,d)`$ 为在复数域上把这些平方和的乘积写成多重线性型的平方和所需的最少项数。当 $`k`$ 为奇数时，递归构造允许把因子分成大小不同的两组。在所引欧氏价格下界和整数交叉构造成立的前提下，若 $`k\sqrt{\ln(2k)}=o(\log d)`$，则

```math
\log\,s_{ℂ}(k,d)=(1+o(1))\sqrt{k}\,\log\,d.
```

系数张量的量化近似还需要算术张量比较定理。实数域上的相应上界和更一般的增长情形仍未解决。本篇没有配套的 Lean 形式化。

<a id="energy"></a>

### 共享指标的狄利克雷能量

在非空有界开集 $`\Omega`$ 上固定一组实标准正交狄利克雷特征基。张量 $`Y`$ 的 $`m`$ 个因子共享一个指标，每个因子都使用前 $`n`$ 个模态。设 $`Y=Z+G+E`$，其中 $`Z`$ 的系数属于 $`2^{-b}ℤ`$，而 $`G`$ 的系数属于 $`2^qℤ`$，且 $`Z`$ 沿每个切割展开后的矩阵秩至多为 $`n-k`$。对满足 $`m\ge 2`$、 $`n\ge 1`$、 $`b\ge 0`$、 $`q\ge 1`$、 $`0\le k\le n`$ 的整数参数，令 $`\theta=\min\left\lbrace 1,(2^{m-1}-1)4^{-b}\right\rbrace`$。论文给出以下能量下界。

```math
\int_{\Omega^m} \lvert\nabla_{x_1}E\rvert^2 \geq \theta\,\sum_{i=1}^{k}\lambda_i(\Omega).
```

不同切割检验的非对角位置互不重叠。一个较大的对角误差则可计入至多 $`4^b`$ 次检验。当 $`m\ge 2b+2`$ 时，删去最低的 $`k`$ 个模态即可达到下界。当 $`m=2`$ 且满足 $`q\le b`$ 和 $`2k\le n`$ 时，配对构造达到最小值 $`4^{-b}\sum_{i=1}^k\lambda_i`$。利用 Li–Yau 不等式还可得到由区域体积表示的下界。中间范围的最小值尚未完全确定。

<a id="distortion"></a>

### Ricci 平坦 Kähler 曲面上的畸变

在实第一陈类为零的紧致连通 Kähler 曲面上取两个相异的单位 Kähler 类。记局部得分为 $`Q(\alpha)`$，有序比较的加权矩为 $`G`$。[短版][pdf-short]与[标准版][pdf-long]的定理 2.1 均给出

```math
(1-Q(\alpha))^3 \leq \frac{24}{5}G.
```

由此得到 $`K_{\mathrm{CY}}\leq \frac{24}{5}<6`$。标量问题的最优系数为 6，几何问题的最优系数仍未确定。标准版还刻画了标量极值分布，给出平行复子丛的判据，并区分了 Kummer 曲面上移动中心和固定阈值两种极限。

<a id="layers"></a>

### 因子分解图像层中的平移与旋转

[短版](./Image-Layers%20%282026-12-22%29/Image-Layers_Short_zh-cn.pdf)保留全部定理、算例和证明要点。[标准版][pdf-layers]详述逐项替换、正交投影和分块最优性证明。四个版本均可按第 5 节的对照表查阅 Lean 证明。

在 $`d\times d`$ 的网格上逐次点亮单个像素，把所有输入在全部输出位置上的平方误差相加，再除以 $`d^2`$。设线性层共有 $`B`$ 个逐项非负的乘积，每项只能取 $`U(i,j)V(k,\ell)`$ 或 $`C(i,\ell)D(k,j)`$ 的形式。循环平移的最小相对平方误差为 $`\max(0,1-B/d^2)`$。顺时针旋转九十度只需一个交叉项。如果再允许行与行、列与列配对，平移同样只需一项。

在加权问题中，若每个乘积都有单独的对角掩码，最小损失就是最大权匹配未覆盖的总权重。允许乘积项有正有负时，论文给出行切片下界和能量下界。将行与列分别两两配对，使用 $`2s`$ 项，并假设各项平方范数之和至多为整个图像层平方范数的两倍。在 $`s`$ 个互不相交的 $`2\times2`$ 块上构造普通项和交叉项各 $`s`$ 个，即可达到最小总平方误差 $`d^2-4s`$。

任意指定两组宽度且取消能量约束时，有符号问题的最优值仍未确定。单像素测试无法推断图像层在自然照片上的平均表现。

### 共享指标的三个几何问题

以下三篇论文均将[《Arithmetic tensor geometry》](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026)定理 1.1 作为外部前提。假设二进制有理输出是若干线网经逐站线性映射后的和，允许逐项可被 $`2^q`$ 整除的校正及另一个按 Frobenius 范数控制的残差。各文第 3 节给出联合误差阈值。文中的最优性针对几何比较。实际分解能否达到相应预算及结论的学术优先权均未确认。

<a id="heat-cuts"></a>

### 热流下共享指标代价的切割公式

让共享指标的站点按有限热方程移动，要求每个非平凡切割的权重为正。定理 1.1 用切割示性函数求出最大代价比。定理 4.1 将两种误差和求和项数计入下界，通过逆热算子求出归一化后的最坏保证值。若代价图是一棵树，推论 4.2 只需每条边检验一次，扩散生成元可以来自另一张图。

在跳跃率为一、代价权重依次为 1 和 4 的三点路径上，最大代价比先升至 $`5\sqrt{5}/9`$，随后下降。下一步可研究一般有界树宽代价图上的逆向公式能否高效求值。

<a id="radial-star"></a>

### 星形网络的径向约束与共享指标

在至少三个正半径同心圆盘中各取一个叶点。定理 1.1 求出凸包最大半周长，半径严格超过公共阈值的标签恰好提供极值多边形的顶点。当半径为 $`(1,1,1,s)`$ 时，第四点只在 $`s>1/2`$ 时开始贡献。命题 2.2 将亏量分解为方向与半径造成的损失。

只允许枢纽与叶点之间接线。推论 4.1 给出各求和项中最大加权预算的下界。命题 4.2 确定直径惩罚的一阶修正。半径不等时，如何不经枚举求出直径最小的循环次序，仍可继续研究。

<a id="terminal-energy"></a>

### 狄利克雷能量约束下的三端张量代价

在正电导有限连通图中标记三个端点，消去其余顶点。将消元所得电导排为 $`0\le a\le b\le c`$ 且 $`b>0`$。定理 1.1 证明，无直径惩罚时，最优布局共线当且仅当 $`a\le bc/(b+c)`$。

定理 4.1 在单位能量布局中优化线网加权二次预算的有限下界。当电导为 $`(1/4,1,1)`$ 时，把直径惩罚比从零调至 $`1/3`$，周长为二的最优三边由 $`(1,1/2,1/2)`$ 变为 $`(4/5,3/5,3/5)`$。推广到四个端点时，需要处理凸包次序的变化。

<a id="log-numbers"></a>

### 对数尺度下科学论文数值分布的跨学科比较

在 [PLOS ONE](https://api.plos.org/solr/search-fields/) 的 6,582 篇论文和 [arXiv 转写数据集](https://huggingface.co/datasets/ragarwal/arxiv-markdown) 的 6,539 篇预印本中，分别比较六个学科组和十一个分区。按篇等权计算，生命科学与医学组的首位为 1 的频率仅相差 0.28 个百分点，但有效数恰为 1、2、5 的合计比例相差 10.09 个百分点。表 3 给出重抽样区间。

PLOS 样本按 2019 至 2024 年分层。arXiv 只取选定分区 2019 年的首个文件，各分区日期覆盖不同。计数含可能展平的表格、阈值及残留标号。百分数换算和排除小整数均可能改变部分比较的排序。统计偏差不能作为研究诚信的判据。

<a id="border-multiplicity"></a>

### 四个加边子式的零点重数锐界

在给定的六阶单项式支撑上，四个五阶子式共用一个四阶块。若 D₂₀、D₄₀、D₄₃ 中至少一个在 ℤ[X] 中非零，四个子式在 −1 处的公共重数至多为二。一个仅含 0、1 和 X 的矩阵达到此界。证明利用两个幂和配对带符号的指数。

<a id="single-variable-masks"></a>

### 五阶行列式的六种单变量置零检验

在指定五阶矩阵中，把同一个字母的全部出现位置同时置零，其余字母取一。按 a、b、c、d、e、f 的顺序，六个行列式依次为 −1、−1、0、0、1、0。只含 a、b、e 的公共二次因子解释了三种奇异情形。

<a id="outer-product-adjugates"></a>

### 交换环上外积矩阵的伴随矩阵

在含幺交换环上，三阶及以上外积矩阵的代数余子式全部为零。删去一行一列所得子矩阵仍是外积。二阶时，将两个向量分别旋转四分之一圈并交换次序便给出伴随矩阵的外积分解，此时伴随矩阵可以非零。

<a id="nine-point-rank"></a>

### 九点关联矩阵的最小秩

九阶零一矩阵的行列和均为三且任意两条不同行的支撑交集至多含一个元素时，有理秩至少为七。三阶仿射平面中的三组平行线达到下界。标准版还利用三元组不相交图刻画了取等条件。

<a id="cubic-signs"></a>

### 三次单位根相位与一个非奇异符号矩阵

对 OpenGoat 记录 `935889f7e634` 给出的六阶矩阵，取任意三次单位根，系数取 −1 或 2 时，复数域上的秩都恰为四。对应符号矩阵的行列式为 −32。这个例子依赖非常数相位标号。若两个标号序列各自为常数，秩的上界就能推出符号矩阵奇异。

<a id="rational-forms"></a>

### 由五阶行列式得到的二次型

对文中给定的五阶有理矩阵，奇异的充要条件是 $`abc=def`$ 或 $`a=d=e`$。其中的二次因子 $`x^2-xy+y^2`$ 在有理数域上只在原点取零。利用平面截面可证 $`xy+yz+zx`$ 不能写成两个有理线性式之积。

<a id="signed-minors"></a>

### 带符号最大子式与三个边界行

对行数比列数多一的整数矩阵，所有列和的公因子都整除任意两个带符号最大子式之差。若列和为三、三个边界行的和为二、其余行为三，边界三元组为 $`s(m,-1-m,1)`$，其中 $`s=\pm1`$，则模三有 $`m\equiv1`$、列数 $`n\equiv2`$。参数 4、7、10 的构造分别用 8、11、11 列。另一个十五列构造的边界三元组为 (1,1,1)。

<a id="cofactor-switching"></a>

### 代数余子式恒等式与稀疏矩阵块的最小阶数

设零一方阵的第零行和第零列之和均为二，其余行列之和均为三，不同两行至多共享一个一，行列式和第零行第零列的代数余子式均为整数单位。最小阶数为十二。九阶时逆矩阵给出把列分成三组的三行，其中两行必然模三相同。

<a id="symmetric-products"></a>

### 初等对称多项式的线性式乘积分解

在有理数域上，$`n\ge1`$ 个变量的二阶初等对称多项式恰需 $`n-1`$ 个仿射式乘积。按较大下标分组给出上界，公共核向量给出允许任意常数项时的下界。混合有限差分还排除了四变量三阶初等对称多项式的单项三因子仿射分解。

<a id="exponent-moments"></a>

### 指数向量、等矩条件与符号取值

一条约化五次指数向量直线给出 0 至 5 六个标号。在这些标号上，恰有两对互异的三元多重集同时满足和、平方和相等。文中还讨论全一点的消失阶数怎样限制符号点取值的整除性，以及改变单个沃尔什系数怎样影响数值表。

<a id="constant-pairings"></a>

### 有限域上常值配对的计数

设 $`A`$ 为线性形式集，$`B`$ 为向量集，空间维数为 $`d`$，有限域阶数为 $`q`$。若所有配对均为同一非零值，则 $`q|A||B|\le q^d`$。若配对全为零，且两集合均不含零元，则 $`(|A|+1)(|B|+1)\le q^d`$。向量的张成空间和线性形式在其上的公共限制刻画了等号情形。

<a id="odd-cycle-theta"></a>

### 奇环的洛瓦兹数及其实二次型证明

设奇环有 $`n\ge3`$ 个顶点，邻接矩阵为 $`A`$。若 $`r>0`$ 且 $`2rI+A`$ 半正定并奇异，两组矩阵证书给出洛瓦兹数 $`nr/(1+r)`$。五边形情形通过显式平方和和非零核向量验证全部假设，所得值为 $`\sqrt5`$。本文形式化验证[洛瓦兹的经典结果](https://doi.org/10.1109/TIT.1979.1055985)。

<a id="nine-column-extension"></a>

### 带符号最大子式的九列扩展

取行数比列数多一的零一矩阵，每列之和为三，恰有三行的行和为二，其余行的行和为三，行相交图连通。这三行的带符号最大子式允许整体变号后为 $`(m,-1-m,1)`$ 当且仅当 $`m\equiv1\pmod3`$。从五列出发，每读入一个二进制数位增加九列。

<a id="two-block-signs"></a>

### 双列块支撑上的符号行列式

设 $`n\ge2`$，零一支撑矩阵 $`B`$ 至多有两种列。给每个非零处指派一个三元置换，记符号矩阵为 $`S`$，正项的指示矩阵为 $`P`$。若置换单项式的行列式恒为零，则 $`\det(S+tB)=(1+3t^2)\det S`$ 且 $`\det S=2^{n-2}\det P`$。另给出行列式绝对值为 128 的八阶例子。

<a id="hall-chain-covers"></a>

### 严格 Hall 不等式与链覆盖

对二阶及以上方阵，非空真行子集上的严格 Hall 不等式在行列独立置换下保持不变，并保证非零置换对角线存在。对有限偏序，给严格上集添加终点，再用 [Hall 定理](https://doi.org/10.1112/jlms/s1-10.37.26) 证明 [Dilworth 链划分定理](https://doi.org/10.2307/1969503)。

<a id="letter-determinant-bounds"></a>

### 字母行列式的系数总量与符号

矩阵元素取变量或零时，行列式的系数绝对值之和至多为非零置换对角线的条数，二者奇偶性相同。另在指定的六个字母分解和行内符号条件下，行列式的符号取值模给定素数为零。

<a id="sparse-letter-compression"></a>

### 字母矩阵压缩的支撑下界

五阶字母方阵的支撑秩为二，在指定超平面上满足子块恒为零与四坐标满射条件。若要求完美匹配，则最少占 15 格。若要求指定符号处可逆，则最少占 17 格，达到下界的例子在此处的行列式绝对值为 16。

<a id="vector-colouring-bounds"></a>

### 团界与给定顶点序下的向量着色

半正定参数给出每个非空团的大小上界。普通着色产生严格向量见证。两种向量条件都可沿任意图同态拉回。在题设给定的顶点序下，它们在正整数参数处均等价于普通着色。


<a id="rank-one-sections"></a>

### 线性矩阵族的低秩截面与最优参数界

在代数闭域上，每个含 $p$ 个参数的 $(m+1)\times(n+1)$ 线性矩阵族都能在某个**非零参数**处达到秩至多一，当且仅当 $p>mn$。允许该参数处的矩阵为零。对于三阶矩阵，五个参数足够，四个参数可能不够。

[证明文件与假设](./Rank-One-Sections%20%282027-01-01%29/README.md)

<a id="jordan-block-ranks"></a>

### 两族多项式分块矩阵的共同秩公式

论文中的两个六阶多项式矩阵具有共同的秩公式。在任意域上代入 $d$ 阶方阵 $T$ 后，秩为 $4d+\operatorname{rank}((T^2-I_d)^2)$。原题取特征值为 $-1$ 的二阶若尔当块，所得两个十二阶矩阵的秩均为八。

[证明文件与假设](./Jordan-Block-Ranks%20%282027-01-01%29/README.md)

<a id="four-point-traces"></a>

### 三色着色在四个标记位置上的纯净迹

固定三色着色中的一个色类，在指定块上独立交换其余两色。若四点迹非常值且唯一确定着色，单一位置取一的二元词按题设配对，则纯净的平衡二元词恰有两个或六个。加入原题的数值条件后，两个指定顶点的颜色分别为零和一，次序不定。

[证明文件与假设](./Four-Point-Traces%20%282027-01-01%29/README.md)

<!-- research:append -->

<a id="lean"></a>
## Lean 复核

前八项带有形式化证明的研究使用 **Lean 4.33.1**。双组检索与论文数值分布的证明只导入 Lean 自带的 Std。其余六个 Lake 工程均固定使用 [Mathlib 版本 0df444a360ea](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474)。通过 elan 安装 Lean 后，每组命令都从仓库根目录开始执行。

<a id="lean-retrieval"></a>

### 双组检索

~~~sh
lean +leanprover/lean4:v4.33.1 "Two-Bank-Retrieval (2026-12-22)/Matching.lean"
~~~

| [Matching.lean][matching] 中的声明 | Lean 核验内容 |
|---|---|
| `Matching.count_formula` | 对颜色指示函数的乘积求和，判定两个颜色是否相同且均为允许范围内的正整数。 |
| `Matching.exact_iff_induced` | 颜色有界时，所有保留查询都能精确解码，当且仅当每组同色边都构成诱导匹配。 |
| `Matching.score_on_edge` | 对任意保留查询，逐个地址的得分都等于目标指示函数值。 |
| `Matching.eight_verified` | 在八标签实例中，内核检查各行各列的度数、颜色范围和保留查询的全部得分。 |

文件末尾输出主要声明的公理依赖。大图的密度估计、极限论证、几何比较和精度界由论文另行证明。

**手算示例。** [导论表 1][pdf-guide] 中的 $`(0,0)`$ 和 $`(3,3)`$ 颜色相同。输入 $`(0,3)`$ 时，地址 $`(3,0)`$ 会得 1 分，但这个查询恰好没有保留。32 个保留查询的损失全为零，另外 32 个查询各有 3 个误报与 1 个漏报。若以概率 $`t`$ 从全部 64 个查询中均匀抽样，其余时候从保留集合中均匀抽样，期望损失就是 $`2t`$。

### 狄利克雷能量

~~~sh
cd "Shared-Index-Energy (2026-12-22)"
lake exe cache get
lake --wfail build
~~~

- [SharedEnergy.lean][finite] 以系数放大后的方形检验矩阵为对象。`lower`、`saturation`、`wire_minimum` 和 `rigidity` 分别涉及下界、两种可达情形和非对角刚性。
- [Spectral.lean][spectral] 证明积分比较并将其用于能量下界。`li_yau_transfer` 的假设包括密度上界、可积性、傅里叶质量与能量恒等式以及球积分。
- 论文另行说明检验矩阵与完整展开的关系、狄利克雷模态的实现、对角项绝对值的刻画和证明常数最优的极限论证。[工程目录](./Shared-Index-Energy%20%282026-12-22%29/)中的两个 Lean 文件均输出公理依赖。依赖包版本见[工程清单][energy-manifest]。

### Ricci 平坦 Kähler 曲面

中英文标准版与短版共用[同一套 Lean 工程][lean-long]，共 130 个模块。在仓库根目录执行以下命令。

~~~sh
cd "Ricci-Flat-Distortion (2026-12-22)/Lean"
lake update
lake exe cache get
lake build
~~~

- **曲面估计。** [Dual09][dual] 与 [Best09][best] 处理逐点不等式与形式化比较类的上界。[EventFormula][event] 证明，固定端点时，若变分公式不成立，则至少有一个相应的体积方程无解。
- **标准版中的其他结果。** [UniqueLaw][law] 处理连续密度的极值分布。[EventRigidity][rigidity] 的平行复线判据需要相容无挠联络、平行复结构、闭背景、长度族紧性和适配叶坐标等条件。[BlowDown][blow] 处理局部解消。[BoundaryGap07][gap] 使用给定的周期、回路、截断和极限数据。
- **公理审计。** 已记录的单线程复核覆盖 [Audit07][a07]、[Audit08][a08]、[Audit09][a09] 和 [Audit10][a10]，共 691 条 `#print axioms` 检查，包含定义和定理。记录中的依赖均在 `propext`、`Classical.choice` 和 `Quot.sound` 范围内。

全局 Monge–Ampère 方程的存在性定理、完整调和参数化、一般秩的几何论证、整体 K3 构造与解析退化定理均在上述 Lean 证明范围之外。详见[标准版第 7 节][pdf-long]与[短版第 3 节][pdf-short]。

### 因子分解图像层

~~~sh
cd "Image-Layers (2026-12-22)/lean"
lake exe cache get
python replay.py --fresh
~~~

[图像层工程](./Image-Layers%20%282026-12-22%29/lean/)使用 Python 3.10 或更高版本。脚本在空的临时目录中编译工程，审计全部 95 条具名定理，并重新执行内核检查。可查阅[定理对照表][map]、[证明入口][entry]和[审计记录][audit]。

四个版本的数学结论共用一套 Lean 证明。`coordinates` 将原始求和式与重编号后的模型对应起来。`layer_optimum` 和 `padded_turn` 分别处理平移与旋转九十度，`best_matching` 证明加权公式，`Tiles.motion_optimum` 给出能量约束下的最优值。

### 热流、径向约束与三端布局

在下列三个工程目录中分别执行两条 Lake 命令。三个工程使用固定版本依赖，合计核验 14 条具名定理。公理报告仅列出 `propext`、`Classical.choice` 和 `Quot.sound`。上游双误差定理未在这三个工程中验证。

```sh
lake exe cache get
lake --wfail build
```

- [Heat-Cut-Prices (2026-12-22)](./Heat-Cut-Prices%20%282026-12-22%29/) · [HeatCuts.lean](./Heat-Cut-Prices%20%282026-12-22%29/HeatCuts.lean)　`cut_test` 验证在常数上为零的次线性输出的标量切割判据，包含分层分解。平面投影、热流演化及逆向公式由论文证明。
- [Radial-Star-Prices (2026-12-22)](./Radial-Star-Prices%20%282026-12-22%29/) · [StarAngles.lean](./Radial-Star-Prices%20%282026-12-22%29/StarAngles.lean)　`optimal` 在给定阈值条件下证明角度分配严格最优，`inactive` 给出单个非活动角的亏量估计。阈值存在性、法向弧、极值实现与一阶变化由论文论证。
- [Three-Terminal-Energy (2026-12-22)](./Three-Terminal-Energy%20%282026-12-22%29/) · [TerminalEnergy.lean](./Three-Terminal-Energy%20%282026-12-22%29/TerminalEnergy.lean)　`triangle`、`boundary` 和 `collapsed_minimum` 覆盖两种亏量恒等式及共线下界。`capped` 核验给定直径上限的最优性条件，`stationary` 核验多项式化简。图消元、几何实现及求导未形式化。

### 对数尺度下科学论文数值分布的跨学科比较

四版共用 [PhaseMass.lean](./Log-Number-Profiles%20%282026-12-25%29/PhaseMass.lean)。它核对公式 (3) 和 (4) 中通分后的有限计数分解与事件概率差上界。文本提取、样本、对数计算和统计推断不在形式化范围内。

```powershell
lean +leanprover/lean4:v4.33.1 "Log-Number-Profiles (2026-12-25)/PhaseMass.lean"
```

<a id="opengoat"></a>

### OpenGoat 证明题

本仓库共整理 **57 道二级题，分为 21 项研究**。其中 4 份解答通过正式判题与平台审核，其余 53 份仅在本地编译通过。按原题计数，辅助引理和不同版本不重复计入。

#### 2026 年 12 月 29 日

本批 18 项研究整理了 [OpenGoat P vs NP 实验室](https://opengoat.com/desk?cause=pnp) 的 53 道二级题，涉及具体的矩阵、多项式、关联结构与图论问题。这些结果的范围限于所列命题，未解决 P 与 NP 问题。

| 2026 年 12 月 29 日的验证记录 | 题目数 | 证明原命题 | 证明否命题 |
|---|---:|---:|---:|
| 正式题包本地判题与平台审核均通过 | 4 | 3 | 1 |
| 按公开题面独立编译，未提交平台 | 49 | 47 | 2 |

各目录列出题号、定理声明和复核命令。验证环境为官方判题镜像中的 Lean 4.36.0 与 Mathlib。另有 18 份补充证明和 1 个枚举程序，不计入题数。平台裁定仅对应已提交的 Lean 命题。所有论文均为独立预印稿。

#### 平台审核通过的命题

- [四个加边子式的零点重数锐界](./Border-Minor-Multiplicity%20%282026-12-29%29/README.md)  平台通过了 `MinorBound.lean` 中的上界证明。独立构造 `SharpProof.lean` 核验四个子式都被平方整除，且 D₄₀ 不能被立方整除。
- [五阶行列式的六种单变量置零检验](./Single-Variable-Masks%20%282026-12-29%29/README.md)  平台通过了 `SixValues.lean` 对六种有理数特化的验证。补充文件 `Factorization.lean` 在含幺交换环上证明行列式分解，并把二次因子的两倍写成平方和。
- [交换环上外积矩阵的伴随矩阵](./Outer-Product-Adjugates%20%282026-12-29%29/README.md)  平台通过了 `Adjugate.lean` 中任意域上的三阶结论。补充文件 `HigherOrder.lean` 验证交换环上的推广与二阶公式。扰动恒等式的纸笔证明见标准版。
- [九点关联矩阵的最小秩](./Nine-Point-Rank%20%282026-12-29%29/README.md)  `Nine.lean` 排除了秩为六的可能，平台已通过这一反证。`RankSeven.lean` 单独核验秩为七的实例。图论刻画为纸笔证明。

#### 按公开题面独立编译的命题

- [三次单位根相位与一个非奇异符号矩阵](./Cubic-Sign-Matrices%20%282026-12-29%29/README.md)  七份题目证明包含四维分解、符号矩阵实例、常数情形和四条矩阵引理。两份补充证明核对非零四阶子式和行列式 −32。具体条目与原矩阵的对应关系在正文中给出。
- [由五阶行列式得到的二次型](./Rational-Form-Certificates%20%282026-12-29%29/README.md)  三份题目证明核对各向异性、左右核乘积及线性式不可分解性。补充文件验证原行列式、平面截面和三阶矩阵的多项式恒等式。三次项提取以及核向量构成基的论证见正文。
- [带符号最大子式与三个边界行](./Signed-Boundary-Minors%20%282026-12-29%29/README.md)  三份证明给出整除及边界条件，四份证明核对显式整数逆矩阵。补充证明推导带符号子式求和公式及列数的同余限制。各参数下的最小列数仍待确定。
- [代数余子式恒等式与稀疏矩阵块的最小阶数](./Cofactor-Switching%20%282026-12-29%29/README.md)  独立文件 `LeastOrder.lean` 中的 `CofactorSwitching.leastOrder` 合并验证下界、九阶直接证明及十二阶构造。四份题目证明涉及两条行列式恒等式以及五阶、八阶排除。五阶证明不要求行相交上界。`OrderNineCount.lean` 独立复核 1,278 张图，内核证明不依赖此程序的输出。
- [初等对称多项式的线性式乘积分解](./Symmetric-Polynomial-Products%20%282026-12-29%29/README.md)  九份题目文件涉及四至六维情形，包括三次式的不可分解性和一个对角元全为零、六列均非零的秩三反例。`OptimalCount.lean` 给出任意有限维数下有理数域上的平方和恒等式、上界公式及仿射下界。其他有序域的推广见正文。
- [指数向量、等矩条件与符号取值](./Exponent-Moment-Tests%20%282026-12-29%29/README.md)  Lean 验证六向量构造和最小值互异的有序三元组分类。另两份文件分别验证三变量理想三次幂在 (1,1,−1) 处的取值被八整除，以及四维符号立方体上加两倍特征后保持沃尔什系数的整数性。一般形式见正文。
- [有限域上常值配对的计数](./Dual-Pairing-Bounds%20%282026-12-29%29/README.md)  `ConstantPairing.lean` 通过张成空间中的单射和零化子中的平移，证明配对值分别为一和零时的两个不等式。正文处理其他非零值，并按张成空间的维数给出极值对的数目。
- [奇环的洛瓦兹数及其实二次型证明](./Odd-Cycle-Theta%20%282026-12-29%29/README.md)  `OddCycles.lean` 验证弱对偶性、给定谱条件下的两个矩阵构造及五边形计算。一般奇环命题以谱条件为前提。对五个顶点，文件给出谱条件的证明并验证参数为正、所得数值的平方等于五。
- [带符号最大子式的九列扩展](./Nine-Column-Extension%20%282026-12-29%29/README.md)  `DoubleMinus.lean` 和 `DoublePlus.lean` 分别验证 $`m\ge2`$ 时的两种扩展。`AllParameters.lean` 去掉参数大小限制，构造两组初始矩阵，证明完整分类与列数上界。本文未确定最小列数。
- [双列块支撑上的符号行列式](./Two-Block-Signs%20%282026-12-29%29/README.md)  `TwoFullRows.lean` 对指定支撑证明整数恒等式。`ColumnPolynomial.lean` 在行列式消失的假设下，对任意可由两个代表列覆盖的支撑证明完整多项式恒等式。`OrderEightSigns.lean` 用整数行变换独立验证八阶例子。
- [严格 Hall 不等式与链覆盖](./Hall-Chain-Covers%20%282026-12-29%29/README.md)  `Relabel.lean` 以一般阶数的引理解决五阶题，`Transversal.lean` 对所有 $`n\ge2`$ 验证方阵结论。`ThreeChains.lean` 中的 `ChainCover.partition` 对任意有限宽度上界 $`k`$ 成立，原题取三。允许空标号。
- [字母行列式的系数总量与符号](./Letter-Determinant-Bounds%20%282026-12-29%29/README.md)  `CoefficientMass.lean` 验证六个字母下的上界。`MassParity.lean` 对任意字母集合验证奇偶性。`RowParity.lean` 在分解和求值假设下证明对应剩余类不是单位。文中另以计数证明抵消量公式。
- [字母矩阵压缩的支撑下界](./Sparse-Letter-Compression%20%282026-12-29%29/README.md)  三个分题分别验证匹配步骤、至多十三格时的双块分解及其与压缩条件的矛盾。`FifteenCells.lean` 与 `SeventeenCells.lean` 分别证明两个最小值，并验证达到下界的构造。符号条件的证明包括由 Lean 内核完成的 512 个三阶符号矩阵核查。
- [团界与给定顶点序下的向量着色](./Vector-Colouring-Bounds%20%282026-12-29%29/README.md)  `VectorSandwich.lean` 验证有限简单图上的四个断言。反向蕴含要求在给定次序中，每个顶点的所有更早邻点构成团。

<a id="opengoat-20270101"></a>

#### 2027 年 1 月 1 日

新解答逐字匹配 2026 年 12 月 29 日留存的四道公开题面。四个文件在 OpenGoat 离线镜像中的 Lean 4.36.0 与 Mathlib 环境下均零警告编译通过。逐文件核验 21 项声明，公理依赖仅为 `propext`、`Classical.choice` 和 `Quot.sound`。本次工作期间 [OpenGoat 服务暂停](https://opengoat.com/status.json)，这四份解答均未取得正式题包，未提交平台审核。

- [线性矩阵族的低秩截面与最优参数界](./Rank-One-Sections%20%282027-01-01%29/README.md)  用二阶子式消失表述低秩条件。一般充要条件与原题五变量的伴随矩阵结论均已形式化。
- [两族多项式分块矩阵的共同秩公式](./Jordan-Block-Ranks%20%282027-01-01%29/README.md)  两个文件分别证明对应的矩阵恒等式、共同秩公式及一个秩为八的实例。文件含有同名辅助声明，须分别编译。
- [三色着色在四个标记位置上的纯净迹](./Four-Point-Traces%20%282027-01-01%29/README.md)  计数引理只使用颜色 2 的开关条件、迹条件和单一位置取一的词的配对。其余引理分别证明参数约束与色类大小，最终定理保留原题全部假设。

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
| 超图全变差与振幅 | [Hein et al.](https://arxiv.org/abs/1312.5179) · [Gaubert and Qu](https://arxiv.org/abs/1307.4649) |
| 多边形稳定性与网络消元 | [Indrei and Nurbekyan](https://arxiv.org/abs/1402.4460) · [Dörfler and Bullo](https://arxiv.org/abs/1102.2950) |

<a id="adding"></a>
## 新增项目

用连字符连接二至五个词组成项目简称。本地项目与公开目录均采用 `<简称> (YYYY-MM-DD)`，每份 PDF 命名为 `<简称>_<Short|Std>_<en|zh-cn>.pdf`。以共享指标研究为例，其公开目录如下。

~~~text
AI4Math/
├── README.md
├── README.zh-CN.md
└── Shared-Index-Energy (2026-12-22)/
    ├── Shared-Index-Energy_Short_en.pdf
    ├── Shared-Index-Energy_Short_zh-cn.pdf
    ├── Shared-Index-Energy_Std_en.pdf
    ├── Shared-Index-Energy_Std_zh-cn.pdf
    ├── SharedEnergy.lean
    ├── Spectral.lean
    ├── lake-manifest.json
    ├── lakefile.toml
    └── lean-toolchain
~~~

1. 将中英文短版与标准版 PDF 放在同一目录中，核对四版的署名、假设、编号、图表和书目。若有配套 Lean 证明，四版共用一份。
2. 同步更新[英文目录](./README.md#catalogue)和[中文目录](./README.zh-CN.md#catalogue)。各版列出相应语言的题名、研究领域、四版 PDF 及配套证明链接。路径中的空格、左括号和右括号分别写作 `%20`、`%28` 和 `%29`。
3. 用中英文说明研究问题、假设、已证明的范围和未解决的情形。明确标注综述、条件推论与有限计算。
4. 对于 Lean 工程，记录工具链、依赖、复核命令和主要声明，注明每项证明覆盖了论文中的哪些步骤。
5. 在本地 `paper/<原论文完整标题>/` 目录保存四份独立的 LaTeX 正文与对应 PDF，使用原版 `aomart` 文档类和 `aomplain` 参考文献样式。**永久禁止将论文 TeX 源稿上传至 GitHub**，包括通过提交、压缩包或 Release 附件发布。公开论文 PDF 和配套 Lean 成果。第三方文献、构建目录、实验日志和个人配置仅保留在本地。
6. 发布前从仓库根目录检查双向语言切换、章节跳转和文件路径，核对四版 PDF。推送后确认远端提交，已有稿件的修订可通过 Git 历史追溯。

<a id="citation"></a>
## 反馈与引用

如发现证明遗漏、计算错误、遗漏的先行文献或复现问题，欢迎[提交 Issue](https://github.com/cyx728/AI4Math/issues)。请注明论文题名、语言、版本及章节或定理编号。Lean 复现问题请附工具链版本和报错信息。也欢迎补充关于成果优先权与归属的资料。

引用时请按扉页顺序列出作者，注明完整题名、版本、语言和稿件日期。正式引用时，请使用 GitHub 对应提交中的文件永久链接。下例链接至当前中文标准版。

> GPT-6.3 Astra、Yuxiang Chen，《近均匀查询与有限精度下的双组检索》，AI4Math，独立预印稿，2026 年 12 月 22 日。[中文标准版][pdf-retrieval]。

[返回论文目录](#catalogue)

[pdf-guide]: ./ATG-Guide%20%282026-12-22%29/ATG-Guide_Std_zh-cn.pdf
[pdf-retrieval]: ./Two-Bank-Retrieval%20%282026-12-22%29/Two-Bank-Retrieval_Std_zh-cn.pdf
[pdf-towers]: ./Mixed-Power-Towers%20%282026-12-22%29/Mixed-Power-Towers_Std_zh-cn.pdf
[pdf-composition]: ./Multiquadratic-Composition%20%282026-12-22%29/Multiquadratic-Composition_Std_zh-cn.pdf
[pdf-energy]: ./Shared-Index-Energy%20%282026-12-22%29/Shared-Index-Energy_Std_zh-cn.pdf
[pdf-long]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Std_zh-cn.pdf
[pdf-short]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Short_zh-cn.pdf
[pdf-layers]: ./Image-Layers%20%282026-12-22%29/Image-Layers_Std_zh-cn.pdf
[matching]: ./Two-Bank-Retrieval%20%282026-12-22%29/Matching.lean
[finite]: ./Shared-Index-Energy%20%282026-12-22%29/SharedEnergy.lean
[spectral]: ./Shared-Index-Energy%20%282026-12-22%29/Spectral.lean
[energy-manifest]: ./Shared-Index-Energy%20%282026-12-22%29/lake-manifest.json
[lean-long]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean
[dual]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean/Dual09.lean
[best]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean/Best09.lean
[event]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean/EventFormula.lean
[law]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean/UniqueLaw.lean
[rigidity]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean/EventRigidity.lean
[blow]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean/BlowDown.lean
[gap]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean/Pending/BoundaryGap07.lean
[a07]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean/Pending/Audit07.lean
[a08]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean/Audit08.lean
[a09]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean/Audit09.lean
[a10]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Lean/Audit10.lean
[map]: ./Image-Layers%20%282026-12-22%29/lean/README.md
[entry]: ./Image-Layers%20%282026-12-22%29/lean/ImageLayers.lean
[audit]: ./Image-Layers%20%282026-12-22%29/lean/axioms.txt
