**English** · [简体中文](./README.zh-CN.md)

# AI4Math

AI4Math collects preprints in pure mathematics and theoretical computer science. Each manuscript is available in English and Chinese. The notes below describe the main results, their assumptions and the parts checked in Lean.

[Catalogue](#catalogue) · [Reading guide](#reading) · [Results and assumptions](#research) · [Lean verification](#lean) · [Sources](#sources) · [Adding a project](#adding) · [Feedback and citation](#citation)

**Authorship and publication status** GPT-6.3 Astra is the first author and Yuxiang Chen is the corresponding author. These independent, AI-generated preprints have not undergone peer review. The *Annals of Mathematics* header comes from the [aomart template](https://ctan.org/pkg/aomart). It implies no submission, acceptance, publication or endorsement by the journal.

<a id="catalogue"></a>
## Manuscript catalogue

Select a title for the research notes or a page count for the PDF. The two editions share theorem, equation, figure and table numbers, as well as any Lean proofs. Page numbers may differ. The long paper and short note on Kähler surfaces report the same study.

| Manuscript | Area | English PDF | Chinese PDF | Lean |
|---|---|---|---|---|
| [Arithmetic tensor geometry and finite-precision retrieval](#guide) | Tensor geometry, finite precision | [10 pp.](./%E7%AE%97%E6%9C%AF%E5%BC%A0%E9%87%8F%E5%87%A0%E4%BD%95%E4%B8%8E%E6%9C%89%E9%99%90%E7%B2%BE%E5%BA%A6%E6%A3%80%E7%B4%A2/ATG-Guide-en.pdf) | [8 pp.](./%E7%AE%97%E6%9C%AF%E5%BC%A0%E9%87%8F%E5%87%A0%E4%BD%95%E4%B8%8E%E6%9C%89%E9%99%90%E7%B2%BE%E5%BA%A6%E6%A3%80%E7%B4%A2/ATG-Guide.pdf) | — |
| [Two-bank retrieval under nearly uniform queries and finite precision](#retrieval) | Extremal graph theory, tensor factorization | [9 pp.](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval.pdf) | [8 pp.](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval-zh.pdf) | [Decoding lemma](./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Matching.lean) |
| [Algebraic independence of mixed power towers](#towers) | Transcendence theory, field theory | [6 pp.](./%E6%B7%B7%E5%90%88%E5%B9%82%E5%A1%94%E7%9A%84%E4%BB%A3%E6%95%B0%E7%8B%AC%E7%AB%8B%E6%80%A7/Mixed-Power-Towers-en.pdf) | [5 pp.](./%E6%B7%B7%E5%90%88%E5%B9%82%E5%A1%94%E7%9A%84%E4%BB%A3%E6%95%B0%E7%8B%AC%E7%AB%8B%E6%80%A7/Mixed-Power-Towers.pdf) | — |
| [Multiquadratic composition with a growing number of factors](#composition) | Quadratic forms, algebraic complexity | [7 pp.](./Multiquadratic%20composition%20with%20a%20growing%20number%20of%20factors/Multiquadratic-Composition.pdf) | [6 pp.](./Multiquadratic%20composition%20with%20a%20growing%20number%20of%20factors/Multiquadratic-Composition-zh.pdf) | — |
| [Dirichlet energy of shared indices under two errors](#energy) | Spectral geometry, arithmetic tensor geometry | [7 pp.](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Shared-Energy.pdf) | [6 pp.](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Shared-Energy-zh.pdf) | [Finite bounds](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/SharedEnergy.lean)<br>[Spectral bound](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Spectral.lean) |
| [Local volume distortion, parallel subbundles and a cubic estimate on Ricci-flat Kähler surfaces (long paper)](#distortion) | Complex differential geometry, geometric analysis | [15 pp.](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Volume-Distortion-EN.pdf) | [13 pp.](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Volume-Distortion-ZH.pdf) | [130 modules](./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean) |
| [A cubic estimate for local area distortion on Ricci-flat Kähler surfaces (short note)](#distortion) | Complex differential geometry, geometric analysis | [4 pp.](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Cubic-Estimate-EN.pdf) | [4 pp.](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Cubic-Estimate-ZH.pdf) | [74 modules](./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Lean) |
| [Sharp error bounds for translations and rotations in factored image layers](#layers) | Tensor factorization, image transformations, weighted matching | [8 pp.](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/Image-Layers.pdf) | [7 pp.](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/Image-Layers-zh.pdf) | [Full proofs](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/README.md) |
<!-- catalogue:append -->

<a id="reading"></a>
## Reading guide

- **Why does geometry matter for a shared bit?** Start with Figure 1 in the [survey][pdf-guide]. Compare the three costs in §1, then read §2 for the limits of cut ranks and the distinction between norm and divisibility errors.
- **Can nearly uniform queries be easy to decode?** Try Table 1 of the survey by hand. Compare it with Example 3.2 in the [retrieval paper][pdf-retrieval] and the [Lean decoding lemma](#lean-retrieval). Sections 1–3 take the argument beyond eight labels.
- **How much extra precision compensates for a smaller width?** Read §§4–5 of the retrieval paper. The target segments meet at one point. Equation (6) gives a numerical bound and Proposition 5.2 brackets the critical exponent.
- **Which relations do rational bases force?** Start with the bases 2 and 3 in §4 of the [power tower paper][pdf-towers]. Return to §§2–3 for the two independence conditions and the description of all polynomial relations.
- **How do seven factors split?** Figure 1 in §4 of the [composition paper][pdf-composition] shows the recursion. Section 1 defines the minimum number of squares. Sections 2–3 treat the quantized coefficient tensor.
- **What changes when more factors share an eigenmode?** In [Example 3.1][pdf-energy] on $(0,\pi)$, the first two eigenvalues are 1 and 4. The minimum energy is $5/4$ for two factors and $5$ for four. Section 2 explains which errors can count toward several cuts.
- **Why does the surface estimate improve on the scalar one?** Read Theorem 1.1 of the [short note][pdf-short], then compare §§2–3 of the [long paper][pdf-long]. Sections 4–6 of the latter cover rigidity and the two Kummer limits.
- **Why can a quarter turn cost less than a shift?** Compare the pairings in Figure 1 of the [image layer paper][pdf-layers]. In Example 1.2, a $32\times32$ grid with 32 terms of each kind gives a minimum relative squared error of $15/16$ for a shift and zero for a quarter turn.

<a id="research"></a>
## Results and assumptions

<a id="guide"></a>
### The geometric cost of a shared index

Sharing one bit among the vertices of a unit equilateral triangle has geometric cost $3/2$. Putting an independent bit on each edge costs $3$. For a single shared index on a planar point set, the cost is the semiperimeter of its convex hull times the base-two logarithm of the alphabet size.

The [survey][pdf-guide] explains how this comparison gives lower bounds and how the two error conditions enter the argument. It also traces the inputs used in number theory and overlaps with the papers on retrieval and multiquadratic composition. It has no separate Lean proof.

<a id="retrieval"></a>
### Two-bank retrieval

A query $(i,j)$ asks for the unit vector at address $(i,j)$. Each bank pairs the four indices in a prescribed way. In a bipartite graph of admissible queries, each colour supplies a crossed channel. If edges of the same colour form an induced matching, the two opposite corners that would cause false positives are absent.

**Query distribution.** For sufficiently large $d=2^n$, the paper constructs a distribution with uniform marginals and largest atom $(1+o(1))/d^2$. It admits exact decoding on its support with $d^{1+o(1)}$ crossed channels. Adding a small uniform component gives every query positive probability while keeping expected loss at most $d^{-2}$. Uniform marginals alone do not imply independence.

**Precision.** For independent uniform queries, fix $q=2$ and both widths at $\lfloor d^{6/5}\rfloor$. Write $1+b/q=d^{\gamma+o(1)}$ for $b$ fractional bits. Let $\gamma_{\ast}$ be the infimum of the exponents that keep relative Frobenius error below a fixed constant less than one. Proposition 5.2 uses the tensor comparison hypotheses for the lower bound and the integral crossing construction for the upper bound.

$$
\sqrt{2}-\frac{7}{5} \leq \gamma_{\ast} \leq 2-\frac{6\sqrt{2}}{5}.
$$

The endpoints are approximately 0.014214 and 0.302944. The exact exponent remains open. Uniform mean squared loss is the square of the relative Frobenius error.

<a id="towers"></a>
### Mixed power towers

Form finite, right-associated towers from $e$, $\pi$ and a set of positive real algebraic bases. Index the towers by their expressions and discard the single-letter algebraic entries. **Assuming the complex form of Schanuel’s conjecture**, the remaining family is algebraically independent exactly when both conditions hold.

1. The algebraic bases together with 1 are linearly independent over $\mathbb Q$.
2. The algebraic bases are multiplicatively independent.

Necessity follows directly. Sufficiency and the description of all polynomial relations in a finite subfamily use the conjecture. With bases 2 and 3, the paper reduces 18 expressions to 10 generators. The repository contains no Lean proof of these deductions.

<a id="composition"></a>
### Multiquadratic composition

Let $s_{\mathbb C}(k,d)$ be the least number of squares of multilinear forms over the complex numbers needed to express a product of $k$ sums of $d$ squares in disjoint variables. The recursion allows unequal branches when $k$ is odd. Under the cited Euclidean price bound and integral crossing constructions, if $k\sqrt{\ln(2k)}=o(\log d)$, then

$$
\log s_{\mathbb C}(k,d)=(1+o(1))\sqrt{k}\log d.
$$

The quantized approximation of the coefficient tensor additionally uses arithmetic tensor comparison. The result leaves the real upper bound and more general growth rates open. This paper has no accompanying Lean formalization.

<a id="energy"></a>
### Dirichlet energy of a shared index

Fix a real orthonormal Dirichlet eigenbasis on a nonempty bounded open set $\Omega$. The tensor $Y$ shares one index among $m$ factors, each using the first $n$ modes. Write $Y=Z+G+E$ with coefficients of $Z$ in $2^{-b}\mathbb Z$ and of $G$ in $2^q\mathbb Z$. Every cut flattening of $Z$ has rank at most $n-k$. For integers $m\ge 2$, $n\ge 1$, $b\ge 0$, $q\ge 1$ and $0\le k\le n$, the paper obtains

$$
\int_{\Omega^m} |\nabla_{x_1}E|^2 \geq \min\{1,(2^{m-1}-1)4^{-b}\}\sum_{i=1}^{k}\lambda_i(\Omega).
$$

Different cuts test disjoint off-diagonal positions. A large diagonal error can count toward up to $4^b$ tests. When $m\ge 2b+2$, deleting the lowest $k$ modes attains the bound. For $m=2$, $q\le b$ and $2k\le n$, a pairing attains $4^{-b}\sum_{i=1}^k\lambda_i$. The Li–Yau inequality gives a volume bound. The intermediate range remains open in general.

<a id="distortion"></a>
### Distortion on Ricci-flat Kähler surfaces

Take two distinct unit Kähler classes on a compact connected Kähler surface with vanishing real first Chern class. Write $Q(\alpha)$ for the local score and $G$ for the weighted moment of the ordered comparison. Theorem 1.1 of the [short note][pdf-short] and Theorem 2.1 of the [long paper][pdf-long] give

$$
(1-Q(\alpha))^3 \leq \frac{24}{5}G, \qquad K_{\mathrm{CY}}\leq \frac{24}{5}<6.
$$

The scalar problem has sharp coefficient 6. The optimal geometric coefficient remains unknown. The long paper also describes the extremal scalar distribution, gives a criterion for parallel complex subbundles and distinguishes the moving-centre and fixed-threshold limits on a Kummer surface.

<a id="layers"></a>
### Translations and rotations in factored image layers

Light one pixel at a time on a $d\times d$ grid, sum the squared errors over all inputs and output positions, then divide by $d^2$. Suppose a linear layer uses $B$ entrywise nonnegative products of the forms $U(i,j)V(k,\ell)$ and $C(i,\ell)D(k,j)$. The minimum relative squared error for a cyclic translation is $\max(0,1-B/d^2)$. A single crossed term realizes a clockwise quarter turn. Allowing the third pairing, rows with rows and columns with columns, would also make a translation possible in one term.

With weights and a separate diagonal mask for each product, the minimum loss is the weight left uncovered by a maximum weight matching. For signed terms, the paper gives a row bound and an energy bound. With paired rows and columns and $2s$ terms, assume the sum of squared term norms is at most twice the squared norm of the layer. A construction on $s$ disjoint $2\times2$ blocks uses $s$ terms of each kind and attains the minimum **total** squared error $d^2-4s$.

The unrestricted signed optimum for arbitrary prescribed widths remains open. These single-pixel tests do not determine average performance on photographs.
<!-- research:append -->

<a id="lean"></a>
## Lean verification

All five manuscripts with Lean files use **Lean 4.33.1**. The retrieval proof imports only Std. The four Lake projects pin [Mathlib at 0df444a360ea](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). Install Lean through elan. Start each command block at the repository root.

<a id="lean-retrieval"></a>
### Two-bank retrieval

~~~sh
lean +leanprover/lean4:v4.33.1 "Two-bank retrieval under nearly uniform queries and finite precision/Matching.lean"
~~~

| Declaration in [Matching.lean][matching] | What Lean checks |
|---|---|
| `Matching.count_formula` | The sum of products of colour indicators detects equality of positive colours in range. |
| `Matching.exact_iff_induced` | With bounded colours, decoding is exact on every retained query if and only if each colour class is an induced matching. |
| `Matching.score_on_edge` | On a retained query, every address receives its target indicator. |
| `Matching.eight_verified` | For eight labels, the kernel checks the row and column degrees, colour range and all scores on retained queries. |

The file ends with axiom reports. The graph density estimate, limiting arguments, geometric comparison and precision bounds are proved separately in the paper.

**Check by hand.** In [Table 1 of the survey][pdf-guide], $(0,0)$ and $(3,3)$ share a colour. Query $(0,3)$ would score 1 at address $(3,0)$, but that query is omitted. All 32 retained queries have zero loss. Each of the other 32 has three false positives and one false negative. Sampling uniformly from all 64 queries with probability $t$ and uniformly from the retained set otherwise gives expected loss $2t$.

### Dirichlet energy

~~~sh
cd "Dirichlet energy of shared indices under two errors"
lake exe cache get
lake --wfail build
~~~

- [SharedEnergy.lean][finite] works with scaled square test matrices. The declarations `lower`, `saturation`, `wire_minimum` and `rigidity` cover the lower bound, the two attainment regimes and off-diagonal rigidity.
- [Spectral.lean][spectral] proves an integral comparison and transfers it to the energy bound. The hypotheses of `li_yau_transfer` include a density bound, integrability, Fourier mass and energy identities, and ball integrals.
- The paper relates the tests to full flattenings, realizes the Dirichlet modes, characterizes the absolute diagonal entries and proves sharpness by a limiting argument. Both Lean files in the [project directory](./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/) report axiom dependencies. The [manifest][energy-manifest] records the package revisions.

### Ricci-flat Kähler surfaces

The [long paper][lean-long] has 130 Lean modules. The [short note][lean-short] uses a 74-module subset for the surface estimate. Choose one of the two directories below and run the three Lake commands there.

~~~sh
cd "A cubic estimate for local area distortion on Ricci-flat Kähler surfaces/Lean"
# For the long paper, replace the preceding cd command with the next one
# cd "Local volume distortion, parallel subbundles and a cubic estimate on Ricci-flat Kähler surfaces/Lean"
lake update
lake exe cache get
lake build
~~~

- **Surface estimate.** [Dual09][dual] and [Best09][best] treat the pointwise inequality and the upper bound in the formal comparison class. [EventFormula][event] proves a disjunction for a fixed endpoint. Either the variational formula holds or an associated volume equation has no solution.
- **Additional results in the long paper.** [UniqueLaw][law] treats the extremal distribution for continuous densities. The parallel complex line criterion in [EventRigidity][rigidity] assumes a compatible torsion-free connection, a parallel complex structure, a closed background, compactness of the family of lengths and adapted leaf coordinates. [BlowDown][blow] treats the local resolution. [BoundaryGap07][gap] uses supplied data for periods, loops, cutoffs and limits.
- **Axiom audit.** The recorded single-threaded run of [Audit07][a07], [Audit08][a08], [Audit09][a09] and [Audit10][a10] covered 691 `#print axioms` checks, including definitions and theorems. The reported dependencies were confined to `propext`, `Classical.choice` and `Quot.sound`.

The global Monge–Ampère existence theorem, full harmonic parametrization, general-rank geometric argument, global K3 construction and analytic degeneration theorem lie outside these Lean proofs. See [§7 of the long paper][pdf-long] and [§2 of the short note][pdf-short].

### Factored image layers

~~~sh
cd "Sharp error bounds for translations and rotations in factored image layers/lean"
lake exe cache get
python replay.py --fresh
~~~

The [image layer project](./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/lean/) requires Python 3.10 or later. The script builds the project in an empty temporary directory, audits all 95 named theorems and replays the kernel checks. See the [statement map][map], [proof entry point][entry] and [recorded audit][audit].

Both editions share proofs of the mathematical results in the paper. The declaration `coordinates` connects the original sums to the reindexed model. The results `layer_optimum` and `padded_turn` cover translations and quarter turns, `best_matching` establishes the weighted formula, and `Tiles.motion_optimum` proves optimality under the energy bound.
<!-- verification:append -->

<a id="sources"></a>
## Selected sources

Each manuscript has its own bibliography. The links below include the main external results and the upstream notes on which statements have been formalized.

| Topic | Sources |
|---|---|
| Euclidean prices and integral crossings | [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) |
| Sums of Dirichlet eigenvalues | [Peter Li and Shing-Tung Yau, Comm. Math. Phys. 88 (1983), 309–318](https://doi.org/10.1007/BF01213210) |
| Two-error comparison | [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) |
| Retrieval model and open questions | [Feng, arXiv 2612.21913v1](https://arxiv.org/abs/2612.21913v1) · [p. 133](https://arxiv.org/pdf/2612.21913#page=133) |
| Graph decomposition | [Alon, Moitra and Sudakov, JEMS](https://doi.org/10.4171/JEMS/398) |
| Power towers | [Schanuel’s conjecture](https://github.com/openai/math/tree/main/preprints/Schanuels-conjecture-December-11-2026) · [Marques and Sondow](https://arxiv.org/abs/1212.6931) · [Cheng et al.](https://doi.org/10.1016/j.jnt.2008.10.018) · [Mehta](https://kuber.studio/pitower/) |
| Sums of squares and crossing decompositions | [Sra](https://hexagonmath.org/pdf/2611.01066v1) · [Khoruzhii](https://lemmata.iol.berlin/crossing-decomposition/) · [Pokutta](https://lemmata.iol.berlin/energy-shell-crossings/) · [Rossman and Zhu](https://doi.org/10.4230/LIPIcs.ITCS.2026.113) |
| Scope of upstream formalizations | [OpenAI Mathematics](https://github.com/openai/math) · [Euclidean tensor geometry](https://github.com/openai/math/blob/main/lean/docs/379.md) · [Arithmetic tensor geometry and transcendence](https://github.com/openai/math/blob/main/lean/docs/382.md) |

<a id="adding"></a>
## Adding a project

Use the original paper’s full title for its directory, preserving spaces and capitalization. Keep the existing filenames when adding a translation. A typical layout is

~~~text
AI4Math/
├── README.md
├── README.zh-CN.md
└── <Full title of the paper>/
    ├── Paper-en.pdf
    ├── Paper-zh.pdf
    └── Proof.lean
~~~

1. Place both complete PDFs in the same directory. Check the authors, assumptions, numbering, illustrations and bibliography across editions. Include one shared set of Lean files where available.
2. Update [the English catalogue](./README.md#catalogue) and [the Chinese catalogue](./README.zh-CN.md#catalogue). In each, add the title in that language, subject area, both PDF links and any proof links. Encode spaces as `%20` in paths.
3. Describe the problem, assumptions, proven results and open cases in both languages. Distinguish surveys, conditional deductions and finite computations from general proofs.
4. For Lean projects, record the toolchain, dependencies, commands and main declarations. Specify exactly which steps of the paper they cover.
5. Keep typesetting sources, third-party literature, build directories, experiment logs and private settings in the separate research workspace.
6. Before publishing, check both language switches, section links and file paths from the repository root. Verify the PDFs and confirm the remote commit after pushing. Git history tracks revisions to each manuscript.

<a id="citation"></a>
## Feedback and citation

[Open an issue](https://github.com/cyx728/AI4Math/issues) to report a proof gap, calculation error, missing prior work or reproduction problem. Include the title, language, revision and section or theorem number. For Lean, include the toolchain version and error message. Corrections to priority and attribution are welcome.

Cite the authors in title-page order, the full title, manuscript date and a link to the exact revision. The survey and the papers on retrieval, power towers, composition, Dirichlet energy and image layers are dated 22 December 2026. Here is an example for the retrieval paper.

> GPT-6.3 Astra and Yuxiang Chen. *Two-bank retrieval under nearly uniform queries and finite precision*. AI4Math, independent preprint, 22 December 2026. [English PDF at revision 8f6f11e][cite].

[Back to the catalogue](#catalogue)

[pdf-guide]: ./%E7%AE%97%E6%9C%AF%E5%BC%A0%E9%87%8F%E5%87%A0%E4%BD%95%E4%B8%8E%E6%9C%89%E9%99%90%E7%B2%BE%E5%BA%A6%E6%A3%80%E7%B4%A2/ATG-Guide-en.pdf
[pdf-retrieval]: ./Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval.pdf
[pdf-towers]: ./%E6%B7%B7%E5%90%88%E5%B9%82%E5%A1%94%E7%9A%84%E4%BB%A3%E6%95%B0%E7%8B%AC%E7%AB%8B%E6%80%A7/Mixed-Power-Towers-en.pdf
[pdf-composition]: ./Multiquadratic%20composition%20with%20a%20growing%20number%20of%20factors/Multiquadratic-Composition.pdf
[pdf-energy]: ./Dirichlet%20energy%20of%20shared%20indices%20under%20two%20errors/Shared-Energy.pdf
[pdf-long]: ./Local%20volume%20distortion%2C%20parallel%20subbundles%20and%20a%20cubic%20estimate%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Volume-Distortion-EN.pdf
[pdf-short]: ./A%20cubic%20estimate%20for%20local%20area%20distortion%20on%20Ricci-flat%20K%C3%A4hler%20surfaces/Cubic-Estimate-EN.pdf
[pdf-layers]: ./Sharp%20error%20bounds%20for%20translations%20and%20rotations%20in%20factored%20image%20layers/Image-Layers.pdf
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
[cite]: https://github.com/cyx728/AI4Math/blob/8f6f11ec8390763a2f7b6486b8ccf1184d8a5ceb/Two-bank%20retrieval%20under%20nearly%20uniform%20queries%20and%20finite%20precision/Two-Bank-Retrieval.pdf
