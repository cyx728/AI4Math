# ImageLayers

**Sharp error bounds for translations and rotations in factored image layers**

[中文短版](../Image-Layers_Short_zh-cn.pdf) · [中文标准版](../Image-Layers_Std_zh-cn.pdf) · [Short English edition](../Image-Layers_Short_en.pdf) · [Standard English edition](../Image-Layers_Std_en.pdf)

[Proof entry point](ImageLayers.lean) · [Axiom queries](Audit.lean) · [Checked dependencies and axioms](axioms.txt)

All four editions share these proofs and the same theorem numbers. The layer has two fixed index pairings and no nonlinear output operation. The loss sums the squared response errors over every single-pixel input and all output locations. The relative squared loss divides by the target energy. All quantities in the proofs are finite sums over the reals.

## 复核 / Reproduction

Use Git, Python 3.10 or later and Lean via elan. Run from this directory. Lean is pinned to **4.33.1** and Mathlib to [0df444a360ea](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). Lake reads the dependency revisions in [lake-manifest.json](lake-manifest.json).

~~~sh
lake exe cache get
python replay.py --fresh
~~~

On Windows, `py replay.py --fresh` works with the Python launcher. An existing cache can be used with `--packages PATH` where PATH is the directory containing the nine dependency checkouts with their compiled libraries. The script checks each HEAD against the manifest. It compiles all seven project modules into an empty temporary directory with warnings treated as errors, checks that the audit covers every named theorem and calls `leanchecker --fresh -v ImageLayers`. The script uses the Python standard library. To compile and inspect the same declarations directly using Lake, run the following commands.

~~~sh
lake build ImageLayers
lake env lean Audit.lean
lake env leanchecker --fresh -v ImageLayers
~~~

本工程含 95 条具名定理。`Audit.lean` 对每一条执行 `#print axioms`。审计允许 Lean 的标准基础公理 `propext`、`Classical.choice` 和 `Quot.sound`。证明从 Mathlib 的有限和与实数不等式出发，不引入算术张量几何文献中的定理作为公理。`--fresh` 会重新检查传递导入的声明，耗时依赖本机环境。

## 论文对应表 / Statement map

All names below are in `ImageLayers`. The last section of each edition gives a shorter index.

| Paper | Main declarations | What the proof checks |
|---|---|---|
| §1 | `impulse_test`, `apply_move`, `move_energy`, `zero_error` | All input columns, the permutation action, normalization and zero loss |
| §1, the two sums | `Layer`, `ordinary_iff`, `crossed_iff`, `coordinates` | Equivalence between the physical sums indexed by `Fin m` and `Fin v` and the reindexed list of admissible terms |
| Theorem 1.1 | `layer_optimum`, `relative_shift`, `shift_fraction`, `layer_exact` | Attainment, optimality and exact width for translations, including zero and excess width |
| Theorem 1.1 | `exchange_one`, `padded_turn`, `quarter_exact`, `shift_one` | One crossed term suffices for a quarter turn. The omitted pairing would permit a one-term translation |
| Example 1.2 | `calibration32` | A one-pixel shift has minimum relative squared loss $`15/16`$ with 32 terms of each kind. A quarter turn is exact with the same allocation |
| Theorem 2.1 | `cover_iff_matching`, `matching_optimum`, `best_matching`, `any_optimizer` | Weighted uncovered loss, maximum matched weight, a realizing kernel for every optimal support |
| Lemmas 2.2 and 2.3 | `factor_trace_sq`, `one_gain`, `replace_one`, `round_with_offset` | Trace inequality, rounding with a nonnegative background, support of the rounded sum |
| Theorem 3.1 | `Slices.signed_motion`, `Slices.signed_motion_energy`, `signed_bound` | Unconditional row bound and the bound under the stated energy inequality |
| Lemma 3.2 | `Slices.identity_lower` | Outer-product approximation of the identity, including zero projection vectors |
| Theorem 4.1 | `Tiles.two_by_two`, `Tiles.energy_ratio`, `Tiles.motion_optimum`, `Tiles.exact_width`, `Tiles.motion_full` | Bit identity, term energies, sharpness under the factor-two energy bound and recovery on the full grid |

## 数学范围 / Scope

- `Layer` requires nonnegativity of each product as a kernel. Only imposing nonnegativity on their sum would change the model.
- A mask in Theorem 2.1 restricts diagonal support. Layouts permute all entries and fix each diagonal entry individually. The proof allows dense off-diagonal entries.
- Theorem 3.1 allows arbitrary signs for the row estimate. The energy estimate assumes $`\sum_b \lVert G_b\rVert_F^2 \le c\bigl\lVert \sum_b G_b\bigr\rVert_F^2`$ with $`c>0`$.
- Theorem 4.1 uses paired row and column labels `H × Bool` and a chosen set of $`s`$ blocks. Among all representations with $`2s`$ terms that satisfy the factor-two energy inequality, one with $`s`$ terms of each kind attains the minimum. The unrestricted signed optimum at an arbitrary prescribed split remains open here.

表中的非负性、能量上界和坐标配对是模型定义或各命题明示的量化条件。审核范围是论文的数学结论。自然图像上的平均性能、文献归属和结果的首创性不属于形式证明的结论。

## Sources

[Basic](ImageLayers/Basic.lean) · [Rounding](ImageLayers/Rounding.lean) · [Optimum](ImageLayers/Optimum.lean) · [Images](ImageLayers/Images.lean) · [Slices](ImageLayers/Slices.lean) · [Tiles](ImageLayers/Tiles.lean) · [ImageLayers](ImageLayers.lean)
