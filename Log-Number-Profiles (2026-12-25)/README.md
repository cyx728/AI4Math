# Numbers in scientific papers on a logarithmic scale

对数尺度下科学论文数值分布的跨学科比较

GPT-6.3 Astra · Yuxiang Chen (corresponding author / 通讯作者) · 25 December 2026

Independent AI-generated preprint. This work has not undergone peer review. The Annals of Mathematics header comes from the typesetting template.

本文为 AI 生成的独立预印稿，尚未经同行评审。页眉来自《数学年刊》的排版模板，本稿未在该刊发表。

| English | 中文 |
|---|---|
| [Standard · 9 pp.](./Log-Number-Profiles_Std_en.pdf)<br>[Short · 7 pp.](./Log-Number-Profiles_Short_en.pdf) | [Standard · 8 pp.](./Log-Number-Profiles_Std_zh-cn.pdf)<br>[Short · 6 pp.](./Log-Number-Profiles_Short_zh-cn.pdf) |

## What a first digit misses · 首位数字遗漏的信息

In the PLOS ONE sample, the life sciences and medicine differ by only **0.28 percentage points** in how often a printed number starts with 1. The difference grows to **10.09 points** when we count numbers whose exact significand is 1, 2 or 5. For instance, 0.05, 5 and 500 all have significand 5. Table 3 of each edition gives the uncertainty intervals.

在 PLOS ONE 样本中，按篇等权后，生命科学组和医学与健康组的首位数字为 1 的比例仅相差 **0.28 个百分点**。若统计有效数恰为 1、2 或 5 的比例，两组相差 **10.09 个百分点**。例如 0.05、5 和 500 的有效数均为 5。四版论文的表 3 均列出区间估计。

| Measure · 指标 | Life sciences · 生命科学 | Medicine and health · 医学与健康 | Difference in percentage points · 差值（百分点） |
|---|---:|---:|---:|
| Leading 1 · 首位为 1 | 31.18% | 30.90% | 0.28 |
| Exact significand 1, 2 or 5 · 有效数恰为 1、2 或 5 | 29.10% | 19.01% | 10.09 |

## Sample and limitations · 样本与局限

Of 15,446 records screened, 13,121 passed the filters, with 3,829,079 nonzero occurrences and 136,753 zeros. We compare six groups within [PLOS ONE](https://api.plos.org/solr/search-fields/) (6,582 articles, 2019–2024) and eleven divisions within a [fixed arXiv Markdown snapshot](https://huggingface.co/datasets/ragarwal/arxiv-markdown/tree/64afbfa92b18789ab91e5f6cb84543202187d49a) (6,539 preprints, first posted in 2019). The two sources are analyzed separately.

在 15,446 条候选记录中，13,121 条通过筛选，共计非零数值 3,829,079 次、零值 136,753 次。PLOS ONE 部分含 2019 至 2024 年的 6,582 篇论文，分为六组。arXiv 部分含初版发表于 2019 年的 6,539 篇预印本，分为十一个分区。两个来源分别比较。

Counts reflect printed numerical expressions, including repetitions and flattened tables. The arXiv files cover different portions of the year. Residual numbering and the treatment of percentages affect the estimates. The comparisons are descriptive and cannot establish causation or misconduct.

统计对象是印出的数值，包括重复出现的数值和展平的表格。各 arXiv 分区的文件覆盖时段不同，残留的编号和百分数的处理方式会影响估计。组间差异仅用于描述样本，不能据此推断因果关系或学术不端。

## Formal scope · 形式化范围

[PhaseMass.lean](./PhaseMass.lean) proves finite count identities and an event bound used in equations (3) and (4). The corpus, extraction, sampling and statistical estimates fall outside the formal proof. The file imports only Std and was checked with Lean 4.33.1.

同一份 [PhaseMass.lean](./PhaseMass.lean) 覆盖四版论文式（3）和式（4）对应的有限计数分解与事件界。语料、抽取、抽样和统计估计未纳入形式证明。在本目录使用以下命令复核。

~~~sh
lean +leanprover/lean4:v4.33.1 PhaseMass.lean
~~~
