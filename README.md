**English** · [简体中文](./README.zh-CN.md)

# AI4Math

AI4Math collects preprints in pure mathematics and theoretical computer science. Each study offers short and standard editions in English and Chinese. The notes below describe the main results, their assumptions and the parts checked in Lean.

[Catalogue](#catalogue) · [Reading guide](#reading) · [Results and assumptions](#research) · [Lean verification](#lean) · [Sources](#sources) · [Adding a project](#adding) · [Feedback and citation](#citation)

**Authorship and publication status** GPT-6.3 Astra is the first author and Yuxiang Chen is the corresponding author. These independent, AI-generated preprints have not undergone peer review. The *Annals of Mathematics* header comes from the [aomart template](https://ctan.org/pkg/aomart). It implies no submission, acceptance, publication or endorsement by the journal.

<a id="catalogue"></a>
## Manuscript catalogue

Each study has a standard and a short edition in both languages. The short edition outlines the results and arguments. The standard edition gives the details and assumptions. Select a title to read the research notes or a page count to open the PDF. Theorem, equation and figure numbers agree where the material overlaps. Pages may differ. All editions of a study share its Lean files when available.

| Manuscript | Area | English PDF | Chinese PDF | Lean |
|---|---|---|---|---|
| [Arithmetic tensor geometry and finite-precision retrieval](#guide) | Tensor geometry, finite precision | [Standard · 10 pp.](./ATG-Guide%20%282026-12-22%29/ATG-Guide_Std_en.pdf)<br>[Short · 6 pp.](./ATG-Guide%20%282026-12-22%29/ATG-Guide_Short_en.pdf) | [Standard · 8 pp.](./ATG-Guide%20%282026-12-22%29/ATG-Guide_Std_zh-cn.pdf)<br>[Short · 5 pp.](./ATG-Guide%20%282026-12-22%29/ATG-Guide_Short_zh-cn.pdf) | — |
| [Two-bank retrieval under nearly uniform queries and finite precision](#retrieval) | Extremal graph theory, tensor factorization | [Standard · 9 pp.](./Two-Bank-Retrieval%20%282026-12-22%29/Two-Bank-Retrieval_Std_en.pdf)<br>[Short · 5 pp.](./Two-Bank-Retrieval%20%282026-12-22%29/Two-Bank-Retrieval_Short_en.pdf) | [Standard · 8 pp.](./Two-Bank-Retrieval%20%282026-12-22%29/Two-Bank-Retrieval_Std_zh-cn.pdf)<br>[Short · 4 pp.](./Two-Bank-Retrieval%20%282026-12-22%29/Two-Bank-Retrieval_Short_zh-cn.pdf) | [Decoding lemma](./Two-Bank-Retrieval%20%282026-12-22%29/Matching.lean) |
| [Algebraic independence of mixed power towers](#towers) | Transcendence theory, field theory | [Standard · 6 pp.](./Mixed-Power-Towers%20%282026-12-22%29/Mixed-Power-Towers_Std_en.pdf)<br>[Short · 4 pp.](./Mixed-Power-Towers%20%282026-12-22%29/Mixed-Power-Towers_Short_en.pdf) | [Standard · 5 pp.](./Mixed-Power-Towers%20%282026-12-22%29/Mixed-Power-Towers_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Mixed-Power-Towers%20%282026-12-22%29/Mixed-Power-Towers_Short_zh-cn.pdf) | — |
| [Multiquadratic composition with a growing number of factors](#composition) | Quadratic forms, algebraic complexity | [Standard · 7 pp.](./Multiquadratic-Composition%20%282026-12-22%29/Multiquadratic-Composition_Std_en.pdf)<br>[Short · 4 pp.](./Multiquadratic-Composition%20%282026-12-22%29/Multiquadratic-Composition_Short_en.pdf) | [Standard · 6 pp.](./Multiquadratic-Composition%20%282026-12-22%29/Multiquadratic-Composition_Std_zh-cn.pdf)<br>[Short · 4 pp.](./Multiquadratic-Composition%20%282026-12-22%29/Multiquadratic-Composition_Short_zh-cn.pdf) | — |
| [Dirichlet energy of shared indices under two errors](#energy) | Spectral geometry, arithmetic tensor geometry | [Standard · 7 pp.](./Shared-Index-Energy%20%282026-12-22%29/Shared-Index-Energy_Std_en.pdf)<br>[Short · 3 pp.](./Shared-Index-Energy%20%282026-12-22%29/Shared-Index-Energy_Short_en.pdf) | [Standard · 6 pp.](./Shared-Index-Energy%20%282026-12-22%29/Shared-Index-Energy_Std_zh-cn.pdf)<br>[Short · 3 pp.](./Shared-Index-Energy%20%282026-12-22%29/Shared-Index-Energy_Short_zh-cn.pdf) | [Finite bounds](./Shared-Index-Energy%20%282026-12-22%29/SharedEnergy.lean)<br>[Spectral bound](./Shared-Index-Energy%20%282026-12-22%29/Spectral.lean) |
| [Local volume distortion, parallel subbundles and a cubic estimate on Ricci-flat Kähler surfaces](#distortion)<br>Short title · [A cubic estimate for local area distortion on Ricci-flat Kähler surfaces](#distortion) | Complex differential geometry, geometric analysis | [Standard · 15 pp.](./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Std_en.pdf)<br>[Short · 5 pp.](./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Short_en.pdf) | [Standard · 13 pp.](./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Std_zh-cn.pdf)<br>[Short · 5 pp.](./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Short_zh-cn.pdf) | [130 modules](./Ricci-Flat-Distortion%20%282026-12-22%29/Lean) |
| [Sharp error bounds for translations and rotations in factored image layers](#layers) | Tensor factorization, image transformations, weighted matching | [Standard · 8 pp.](./Image-Layers%20%282026-12-22%29/Image-Layers_Std_en.pdf)<br>[Short · 6 pp.](./Image-Layers%20%282026-12-22%29/Image-Layers_Short_en.pdf) | [Standard · 7 pp.](./Image-Layers%20%282026-12-22%29/Image-Layers_Std_zh-cn.pdf)<br>[Short · 5 pp.](./Image-Layers%20%282026-12-22%29/Image-Layers_Short_zh-cn.pdf) | [Full proofs](./Image-Layers%20%282026-12-22%29/lean/README.md) |
| [Heat flow and cut formulas for shared-index prices](#heat-cuts) | Heat flow, hypergraph variation | [Standard · 6 pp.](./Heat-Cut-Prices%20%282026-12-22%29/Heat-Cut-Prices_Std_en.pdf)<br>[Short · 5 pp.](./Heat-Cut-Prices%20%282026-12-22%29/Heat-Cut-Prices_Short_en.pdf) | [Standard · 5 pp.](./Heat-Cut-Prices%20%282026-12-22%29/Heat-Cut-Prices_Std_zh-cn.pdf)<br>[Short · 4 pp.](./Heat-Cut-Prices%20%282026-12-22%29/Heat-Cut-Prices_Short_zh-cn.pdf) | [HeatCuts.lean](./Heat-Cut-Prices%20%282026-12-22%29/HeatCuts.lean) |
| [Radial constraints and shared indices on a star](#radial-star) | Convex geometry, support functions | [Standard · 5 pp.](./Radial-Star-Prices%20%282026-12-22%29/Radial-Star-Prices_Std_en.pdf)<br>[Short · 4 pp.](./Radial-Star-Prices%20%282026-12-22%29/Radial-Star-Prices_Short_en.pdf) | [Standard · 5 pp.](./Radial-Star-Prices%20%282026-12-22%29/Radial-Star-Prices_Std_zh-cn.pdf)<br>[Short · 4 pp.](./Radial-Star-Prices%20%282026-12-22%29/Radial-Star-Prices_Short_zh-cn.pdf) | [StarAngles.lean](./Radial-Star-Prices%20%282026-12-22%29/StarAngles.lean) |
| [Three-terminal tensor prices under a Dirichlet energy constraint](#terminal-energy) | Geometric analysis, electrical networks | [Standard · 6 pp.](./Three-Terminal-Energy%20%282026-12-22%29/Three-Terminal-Energy_Std_en.pdf)<br>[Short · 5 pp.](./Three-Terminal-Energy%20%282026-12-22%29/Three-Terminal-Energy_Short_en.pdf) | [Standard · 5 pp.](./Three-Terminal-Energy%20%282026-12-22%29/Three-Terminal-Energy_Std_zh-cn.pdf)<br>[Short · 4 pp.](./Three-Terminal-Energy%20%282026-12-22%29/Three-Terminal-Energy_Short_zh-cn.pdf) | [TerminalEnergy.lean](./Three-Terminal-Energy%20%282026-12-22%29/TerminalEnergy.lean) |
<!-- catalogue:append -->

<a id="reading"></a>
## Reading guide

- **Why does geometry matter for a shared bit?** Start with Figure 1 in the [survey][pdf-guide]. Compare the three costs in §1, then read §2 for the limits of cut ranks and the distinction between norm and divisibility errors.
- **Can nearly uniform queries be easy to decode?** Try Table 1 of the survey by hand. Compare it with Example 3.2 in the [retrieval paper][pdf-retrieval] and the [Lean decoding lemma](#lean-retrieval). Sections 1–3 take the argument beyond eight labels.
- **How much extra precision compensates for a smaller width?** Read §§4–5 of the retrieval paper. The target segments meet at one point. Equation (6) gives a numerical bound and Proposition 5.2 brackets the critical exponent.
- **Which relations do rational bases force?** Start with the bases 2 and 3 in §4 of the [power tower paper][pdf-towers]. Return to §§2–3 for the two independence conditions and the description of all polynomial relations.
- **How do seven factors split?** Figure 1 in §4 of the [composition paper][pdf-composition] shows the recursion. Section 1 defines the minimum number of squares. Sections 2–3 treat the quantized coefficient tensor.
- **What changes when more factors share an eigenmode?** In [Example 3.1][pdf-energy] on $`(0,\pi)`$, the first two eigenvalues are 1 and 4. The minimum energy is $`5/4`$ for two factors and $`5`$ for four. Section 2 explains which errors can count toward several cuts.
- **Why does the surface estimate improve on the scalar one?** Read Theorem 2.1 of the [short note][pdf-short], then compare §§2–3 of the [standard edition][pdf-long]. Sections 4–6 of the latter cover rigidity and the two Kummer limits.
- **Why can a quarter turn cost less than a shift?** Compare the pairings in Figure 1 of the [image layer paper][pdf-layers]. In Example 1.2, a $`32\times32`$ grid with 32 terms of each kind gives a minimum relative squared error of $`15/16`$ for a shift and zero for a quarter turn.
- **Which geometric constraint changes a wire bound?** Try the [three-site heat path](#heat-cuts), the [fourth disk at the threshold](#radial-star) or the [triangle that leaves a line](#terminal-energy). Each paper separates the geometric optimum from the tensor lower bound.

<a id="research"></a>
## Results and assumptions

<a id="guide"></a>

### The geometric cost of a shared index

Sharing one bit among the vertices of a unit equilateral triangle has geometric cost $`3/2`$. Putting an independent bit on each edge costs $`3`$. For a single shared index on a planar point set, the cost is the semiperimeter of its convex hull times the base-two logarithm of the alphabet size.

The [survey][pdf-guide] explains how this comparison gives lower bounds and how the two error conditions enter the argument. It also traces the inputs used in number theory and overlaps with the papers on retrieval and multiquadratic composition. It has no separate Lean proof.

<a id="retrieval"></a>

### Two-bank retrieval

A query $`(i,j)`$ asks for the unit vector at address $`(i,j)`$. Each bank pairs the four indices in a prescribed way. In a bipartite graph of admissible queries, each colour supplies a crossed channel. If edges of the same colour form an induced matching, the two opposite corners that would cause false positives are absent.

**Query distribution.** For sufficiently large $`d=2^n`$, the paper constructs a distribution with uniform marginals and largest atom $`(1+o(1))/d^2`$. It admits exact decoding on its support with $`d^{1+o(1)}`$ crossed channels. Adding a small uniform component gives every query positive probability while keeping expected loss at most $`d^{-2}`$. Uniform marginals alone do not imply independence.

**Precision.** For independent uniform queries, fix $`q=2`$ and both widths at $`\lfloor d^{6/5}\rfloor`$. Write $`1+b/q=d^{\gamma+o(1)}`$ for $`b`$ fractional bits. Let $`\gamma_{\ast}`$ be the infimum of the exponents that keep relative Frobenius error below a fixed constant less than one. Proposition 5.2 uses the tensor comparison hypotheses for the lower bound and the integral crossing construction for the upper bound.

```math
\sqrt{2}-\frac{7}{5} \leq \gamma_{\ast} \leq 2-\frac{6\sqrt{2}}{5}.
```

The endpoints are approximately 0.014214 and 0.302944. The exact exponent remains open. Uniform mean squared loss is the square of the relative Frobenius error.

<a id="towers"></a>

### Mixed power towers

Form finite, right-associated towers from $`e`$, $`\pi`$ and a set of positive real algebraic bases. Index the towers by their expressions and discard the single-letter algebraic entries. **Assuming the complex form of Schanuel’s conjecture**, the remaining family is algebraically independent exactly when both conditions hold.

1. The algebraic bases together with 1 are linearly independent over $`ℚ`$.
2. The algebraic bases are multiplicatively independent.

Necessity follows directly. Sufficiency and the description of all polynomial relations in a finite subfamily use the conjecture. With bases 2 and 3, the paper reduces 18 expressions to 10 generators. The repository contains no Lean proof of these deductions.

<a id="composition"></a>

### Multiquadratic composition

Let $`s_{ℂ}(k,d)`$ be the least number of squares of multilinear forms over the complex numbers needed to express a product of $`k`$ sums of $`d`$ squares in disjoint variables. The recursion allows unequal branches when $`k`$ is odd. Under the cited Euclidean price bound and integral crossing constructions, if $`k\sqrt{\ln(2k)}=o(\log d)`$, then

```math
\log\,s_{ℂ}(k,d)=(1+o(1))\sqrt{k}\,\log\,d.
```

The quantized approximation of the coefficient tensor additionally uses arithmetic tensor comparison. The result leaves the real upper bound and more general growth rates open. This paper has no accompanying Lean formalization.

<a id="energy"></a>

### Dirichlet energy of a shared index

Fix a real orthonormal Dirichlet eigenbasis on a nonempty bounded open set $`\Omega`$. The tensor $`Y`$ shares one index among $`m`$ factors, each using the first $`n`$ modes. Write $`Y=Z+G+E`$ with coefficients of $`Z`$ in $`2^{-b}ℤ`$ and of $`G`$ in $`2^qℤ`$. Every cut flattening of $`Z`$ has rank at most $`n-k`$. For integers $`m\ge 2`$, $`n\ge 1`$, $`b\ge 0`$, $`q\ge 1`$ and $`0\le k\le n`$, set $`\theta=\min\left\lbrace 1,(2^{m-1}-1)4^{-b}\right\rbrace`$. The energy in the first variable satisfies

```math
\int_{\Omega^m} \lvert\nabla_{x_1}E\rvert^2 \geq \theta\,\sum_{i=1}^{k}\lambda_i(\Omega).
```

Different cuts test disjoint off-diagonal positions. A large diagonal error can count toward up to $`4^b`$ tests. When $`m\ge 2b+2`$, deleting the lowest $`k`$ modes attains the bound. For $`m=2`$, $`q\le b`$ and $`2k\le n`$, a pairing attains $`4^{-b}\sum_{i=1}^k\lambda_i`$. The Li–Yau inequality gives a volume bound. The intermediate range remains open in general.

<a id="distortion"></a>

### Distortion on Ricci-flat Kähler surfaces

Take two distinct unit Kähler classes on a compact connected Kähler surface with vanishing real first Chern class. Write $`Q(\alpha)`$ for the local score and $`G`$ for the weighted moment of the ordered comparison. Theorem 2.1 in both the [short][pdf-short] and [standard][pdf-long] editions gives

```math
(1-Q(\alpha))^3 \leq \frac{24}{5}G.
```

It follows that $`K_{\mathrm{CY}}\leq \frac{24}{5}<6`$. The scalar problem has sharp coefficient 6. The optimal geometric coefficient remains unknown. The standard edition also describes the extremal scalar distribution, gives a criterion for parallel complex subbundles and distinguishes the moving-centre and fixed-threshold limits on a Kummer surface.

<a id="layers"></a>

### Translations and rotations in factored image layers

The [short edition](./Image-Layers%20%282026-12-22%29/Image-Layers_Short_en.pdf) retains all theorems, the example and the main proof steps. The [standard edition][pdf-layers] develops the rounding, projection and tiling arguments in detail. Section 5 of each edition maps the results to the shared Lean proofs.

Light one pixel at a time on a $`d\times d`$ grid, sum the squared errors over all inputs and output positions, then divide by $`d^2`$. Suppose a linear layer uses $`B`$ entrywise nonnegative products of the forms $`U(i,j)V(k,\ell)`$ and $`C(i,\ell)D(k,j)`$. The minimum relative squared error for a cyclic translation is $`\max(0,1-B/d^2)`$. A single crossed term realizes a clockwise quarter turn. Allowing the third pairing, rows with rows and columns with columns, would also make a translation possible in one term.

With weights and a separate diagonal mask for each product, the minimum loss is the weight left uncovered by a maximum weight matching. For signed terms, the paper gives a row bound and an energy bound. With paired rows and columns and $`2s`$ terms, assume the sum of squared term norms is at most twice the squared norm of the layer. A construction on $`s`$ disjoint $`2\times2`$ blocks uses $`s`$ terms of each kind and attains the minimum **total** squared error $`d^2-4s`$.

The unrestricted signed optimum for arbitrary prescribed widths remains open. These single-pixel tests do not determine average performance on photographs.

### Three geometric problems for shared indices

The next three studies use Theorem 1.1 of [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) as an external input. Each assumes a dyadic output given by a sum of sitewise images of wire products, an entrywise correction divisible by $`2^q`$ and a Frobenius residual. Section 3 specifies the joint error threshold. Sharpness refers to the geometric comparison. Attainment by a wire decomposition and priority over prior work are unverified.

<a id="heat-cuts"></a>

### Heat flow and cut formulas for shared-index prices

The sites of a shared-index tensor evolve by a finite heat equation. Every nontrivial cut must have positive weight. Theorem 1.1 computes the largest price ratio from cut indicators. Theorem 4.1 uses the inverse operator to compute the worst normalized lower estimate after the two errors and the number of summands are charged. On a tree of price edges, Corollary 4.2 needs just one test per edge, even if the heat generator uses a different graph.

On a three-site path with unit jump rates and price weights 1 and 4, the largest ratio rises to $`5\sqrt{5}/9`$ and then decays. The open question asks for an efficient inverse calculation on price graphs of bounded treewidth.

<a id="radial-star"></a>

### Radial constraints and shared indices on a star

Place one leaf in each of at least three concentric disks of positive radii. Theorem 1.1 determines the largest hull half-perimeter. A radius contributes a vertex precisely when it exceeds a common threshold. For radii $`(1,1,1,s)`$ the fourth leaf begins to contribute at $`s>1/2`$. Proposition 2.2 splits the deficit into angular and radial losses.

Only hub-to-leaf wires are allowed. Corollary 4.1 gives a lower bound on the largest radius-weighted budget among the summands. Proposition 4.2 identifies the first-order diameter correction. Minimizing diameter over cyclic orders for unequal radii without enumeration remains a further question.

<a id="terminal-energy"></a>

### Three-terminal tensor prices under a Dirichlet energy constraint

On a connected finite graph with positive conductances, mark three terminals and eliminate the other vertices. Order the reduced conductances as $`0\le a\le b\le c`$ with $`b>0`$. Theorem 1.1 shows that the optimal placement is collinear exactly when $`a\le bc/(b+c)`$.

Theorem 4.1 optimizes the finite lower estimate for a weighted quadratic wire budget over unit-energy placements. With conductances $`(1/4,1,1)`$, increasing the diameter penalty ratio from zero to $`1/3`$ changes the optimal sides at perimeter two from $`(1,1/2,1/2)`$ to $`(4/5,3/5,3/5)`$. Four terminals introduce a choice of hull order.

<!-- research:append -->

<a id="lean"></a>
## Lean verification

The seven studies with formal proofs use **Lean 4.33.1**. The retrieval proof imports only Std. The six Lake projects pin [Mathlib at 0df444a360ea](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). Install Lean through elan. Start each command block at the repository root.

<a id="lean-retrieval"></a>

### Two-bank retrieval

~~~sh
lean +leanprover/lean4:v4.33.1 "Two-Bank-Retrieval (2026-12-22)/Matching.lean"
~~~

| Declaration in [Matching.lean][matching] | What Lean checks |
|---|---|
| `Matching.count_formula` | The sum of products of colour indicators detects equality of positive colours in range. |
| `Matching.exact_iff_induced` | With bounded colours, decoding is exact on every retained query if and only if each colour class is an induced matching. |
| `Matching.score_on_edge` | On a retained query, every address receives its target indicator. |
| `Matching.eight_verified` | For eight labels, the kernel checks the row and column degrees, colour range and all scores on retained queries. |

The file ends with axiom reports. The graph density estimate, limiting arguments, geometric comparison and precision bounds are proved separately in the paper.

**Check by hand.** In [Table 1 of the survey][pdf-guide], $`(0,0)`$ and $`(3,3)`$ share a colour. Query $`(0,3)`$ would score 1 at address $`(3,0)`$, but that query is omitted. All 32 retained queries have zero loss. Each of the other 32 has three false positives and one false negative. Sampling uniformly from all 64 queries with probability $`t`$ and uniformly from the retained set otherwise gives expected loss $`2t`$.

### Dirichlet energy

~~~sh
cd "Shared-Index-Energy (2026-12-22)"
lake exe cache get
lake --wfail build
~~~

- [SharedEnergy.lean][finite] works with scaled square test matrices. The declarations `lower`, `saturation`, `wire_minimum` and `rigidity` cover the lower bound, the two attainment regimes and off-diagonal rigidity.
- [Spectral.lean][spectral] proves an integral comparison and transfers it to the energy bound. The hypotheses of `li_yau_transfer` include a density bound, integrability, Fourier mass and energy identities, and ball integrals.
- The paper relates the tests to full flattenings, realizes the Dirichlet modes, characterizes the absolute diagonal entries and proves sharpness by a limiting argument. Both Lean files in the [project directory](./Shared-Index-Energy%20%282026-12-22%29/) report axiom dependencies. The [manifest][energy-manifest] records the package revisions.

### Ricci-flat Kähler surfaces

All four editions share [one Lean project][lean-long] with 130 modules. Run the following commands from the repository root.

~~~sh
cd "Ricci-Flat-Distortion (2026-12-22)/Lean"
lake update
lake exe cache get
lake build
~~~

- **Surface estimate.** [Dual09][dual] and [Best09][best] treat the pointwise inequality and the upper bound in the formal comparison class. [EventFormula][event] proves a disjunction for a fixed endpoint. Either the variational formula holds or an associated volume equation has no solution.
- **Additional results in the standard edition.** [UniqueLaw][law] treats the extremal distribution for continuous densities. The parallel complex line criterion in [EventRigidity][rigidity] assumes a compatible torsion-free connection, a parallel complex structure, a closed background, compactness of the family of lengths and adapted leaf coordinates. [BlowDown][blow] treats the local resolution. [BoundaryGap07][gap] uses supplied data for periods, loops, cutoffs and limits.
- **Axiom audit.** The recorded single-threaded run of [Audit07][a07], [Audit08][a08], [Audit09][a09] and [Audit10][a10] covered 691 `#print axioms` checks, including definitions and theorems. The reported dependencies were confined to `propext`, `Classical.choice` and `Quot.sound`.

The global Monge–Ampère existence theorem, full harmonic parametrization, general-rank geometric argument, global K3 construction and analytic degeneration theorem lie outside these Lean proofs. See [§7 of the standard edition][pdf-long] and [§3 of the short note][pdf-short].

### Factored image layers

~~~sh
cd "Image-Layers (2026-12-22)/lean"
lake exe cache get
python replay.py --fresh
~~~

The [image layer project](./Image-Layers%20%282026-12-22%29/lean/) requires Python 3.10 or later. The script builds the project in an empty temporary directory, audits all 95 named theorems and replays the kernel checks. See the [statement map][map], [proof entry point][entry] and [recorded audit][audit].

All four editions use the same proofs of the mathematical results. The declaration `coordinates` connects the original sums to the reindexed model. The results `layer_optimum` and `padded_turn` cover translations and quarter turns, `best_matching` establishes the weighted formula, and `Tiles.motion_optimum` proves optimality under the energy bound.

### Heat flow, radial constraints and three terminals

Run the two Lake commands in each of the following project directories. The three builds check 14 named theorems using the pinned mathlib dependencies. The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The external two-error theorem is outside all three projects.

```sh
lake exe cache get
lake --wfail build
```

- [Heat-Cut-Prices (2026-12-22)](./Heat-Cut-Prices%20%282026-12-22%29/) · [HeatCuts.lean](./Heat-Cut-Prices%20%282026-12-22%29/HeatCuts.lean)　`cut_test` proves the scalar cut criterion for an abstract sublinear output that vanishes on constants. The proof includes the level decomposition. The planar projection, heat evolution and inverse formula are proved in the paper.
- [Radial-Star-Prices (2026-12-22)](./Radial-Star-Prices%20%282026-12-22%29/) · [StarAngles.lean](./Radial-Star-Prices%20%282026-12-22%29/StarAngles.lean)　`optimal` proves strict angular optimality assuming the threshold equations. `inactive` bounds one inactive angle's loss. Threshold existence, the support arcs, realization and first variation are analytic arguments in the paper.
- [Three-Terminal-Energy (2026-12-22)](./Three-Terminal-Energy%20%282026-12-22%29/) · [TerminalEnergy.lean](./Three-Terminal-Energy%20%282026-12-22%29/TerminalEnergy.lean)　`triangle`, `boundary` and `collapsed_minimum` cover the deficit identities and the collinear bound. `capped` checks optimality under a diameter cap. `stationary` checks the polynomial simplification. Graph elimination, geometric realization and differentiation are outside Lean.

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
| Hypergraph variation and oscillation | [Hein et al.](https://arxiv.org/abs/1312.5179) · [Gaubert and Qu](https://arxiv.org/abs/1307.4649) |
| Polygonal stability and network reduction | [Indrei and Nurbekyan](https://arxiv.org/abs/1402.4460) · [Dörfler and Bullo](https://arxiv.org/abs/1102.2950) |

<a id="adding"></a>
## Adding a project

Choose a short name of two to five words joined by hyphens. Use `<Short-Name> (YYYY-MM-DD)` for both the local project and the public directory. Name each PDF `<Short-Name>_<Short|Std>_<en|zh-cn>.pdf`. The shared-index study illustrates the public layout.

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

1. Place the English and Chinese short and standard PDFs together. Check the authors, assumptions, numbering, illustrations and bibliography across editions. Include one shared set of Lean files where available.
2. Update [the English catalogue](./README.md#catalogue) and [the Chinese catalogue](./README.zh-CN.md#catalogue). In each, add the title in that language, subject area, all four PDF links and any proof links. Encode spaces and parentheses as `%20`, `%28` and `%29` in paths.
3. Describe the problem, assumptions, proven results and open cases in both languages. Distinguish surveys, conditional deductions and finite computations from general proofs.
4. For Lean projects, record the toolchain, dependencies, commands and main declarations. Specify exactly which steps of the paper they cover.
5. Keep the four independent LaTeX files and matching PDFs together in the local `paper/<Full original title>/` directory. Use the original `aomart` class and `aomplain` bibliography style. **Never upload manuscript TeX sources to GitHub**, including in commits, archives or release attachments. Publish the PDFs and accompanying Lean work. Keep third-party papers, builds, logs and private settings local.
6. Before publishing, check both language switches, section links and file paths from the repository root. Verify the PDFs and confirm the remote commit after pushing. Git history tracks revisions to each manuscript.

<a id="citation"></a>
## Feedback and citation

[Open an issue](https://github.com/cyx728/AI4Math/issues) to report a proof gap, calculation error, missing prior work or reproduction problem. Include the title, language, revision and section or theorem number. For Lean, include the toolchain version and error message. Corrections to priority and attribution are welcome.

Cite the authors in title-page order, the full title, edition, language and manuscript date. For a permanent link, open the PDF at the cited commit on GitHub. The example below links to the current standard edition.

> GPT-6.3 Astra and Yuxiang Chen. *Two-bank retrieval under nearly uniform queries and finite precision*. AI4Math, independent preprint, 22 December 2026. [English standard edition][pdf-retrieval].

[Back to the catalogue](#catalogue)

[pdf-guide]: ./ATG-Guide%20%282026-12-22%29/ATG-Guide_Std_en.pdf
[pdf-retrieval]: ./Two-Bank-Retrieval%20%282026-12-22%29/Two-Bank-Retrieval_Std_en.pdf
[pdf-towers]: ./Mixed-Power-Towers%20%282026-12-22%29/Mixed-Power-Towers_Std_en.pdf
[pdf-composition]: ./Multiquadratic-Composition%20%282026-12-22%29/Multiquadratic-Composition_Std_en.pdf
[pdf-energy]: ./Shared-Index-Energy%20%282026-12-22%29/Shared-Index-Energy_Std_en.pdf
[pdf-long]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Std_en.pdf
[pdf-short]: ./Ricci-Flat-Distortion%20%282026-12-22%29/Ricci-Flat-Distortion_Short_en.pdf
[pdf-layers]: ./Image-Layers%20%282026-12-22%29/Image-Layers_Std_en.pdf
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
