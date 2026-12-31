# Testing All Tensor Flattenings for Rank at Most Two with Logarithmically Many Cuts

**Fifteen matrix rank tests suffice for 64 axes. Fourteen never do.** The challenge is to choose those fifteen from $2^{63}-1$ nontrivial cuts, counted up to reversal, before seeing the tensor. One list works over every field and for every choice of dimensions at least two. Adding a 65th axis makes fifteen tests impossible.

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source with figures and tables](paper/main.tex) · [Lean 4 formalization](TensorFlatteningTests.lean)

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. None requires an unproved external theorem. The [transitive axiom dependencies](checks/Verify.lean) are limited to the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Which lists work?

A cut groups the tensor indices into rows and columns. The goal is to guarantee that **every** such matrix has rank at most two by checking only the listed cuts. We count matrices tested, regardless of their shape or the time needed to compute their rank.

To see what a test can miss, take a product of two binary diagonal tensors on two disjoint pairs of axes. Any cut keeping either pair together gives rank at most two. A cut separating the members of both pairs reveals a $4\times4$ identity matrix.

For $d\ge4$ axes, each of dimension at least two, Theorem 1.1 and Lemma 1.2 show that a list works exactly when it passes two local checks.

* **Four axes.** On every four axes, the cuts must realize at least two of the three balanced splits. Equivalently, for any two disjoint pairs, some single cut must separate the members of both.
* **Three axes.** In every triple, for each axis of dimension at least three, some cut must isolate that axis from the other two.

With three axes the triple condition is necessary and sufficient. For two axes the unique nonconstant cut up to reversal needs testing exactly when both dimensions are at least three.

The same criterion applies to all pairwise differences in an arbitrary set of tensors. **Proposition 5.2** shows that the first condition alone suffices for a passing tensor with at least four active axes, where an axis is active if its single-axis flattening has rank at least two. The proof uses a rank propagation rule for two cuts crossing on the active axes.

## How many tests?

Let $g$ count the axes of dimension at least three, and write $m=\lceil\log_2 d\rceil$. **Theorem 1.3** shows that the minimum length is nondecreasing in $d$ and $g$, depends only on these two counts, and satisfies

$$
m + \lceil\log_2(d-2)\rceil - 1 \le \tau(d,g) \le 5m - 2.
$$

A greedy selection of binary linear forms gives a single list of $5m-2$ nonconstant cuts for each $d$ that works across all fields and allowed dimensions. Repetitions are allowed. The minimum is $\Theta(\log d)$ even when the field and the dimensions vary with $d$.

For comparison, the cuts with one to three axes on one side number 43,744 at $d=64$. Michałek, Oeding and Zwiernik use that family to define the projective scheme in the case of complex projective lines. Our comparison of fifteen tests with the full family concerns equality of solution sets.

**Proposition 7.2** determines the exact value for all dimensions through eight axes. For example, at five axes the minimum is four if $g=0$, five if $1\le g\le4$, and six if $g=5$. **Theorem 1.4** gives a universal list of length fifteen exactly for $4\le d\le64$. At 64 axes this is optimal for every $g$.

## Which ordinary tensor ranks can pass?

Over $\mathbb F_q$, the companion preprint [*Rank Gaps for Tensors over Finite Fields with All Flattening Ranks at Most Two*](https://doi.org/10.5281/zenodo.25648219) ([Hexagon 2612.08196v2](https://hexagonmath.org/2612.08196v2), 26 December 2026, Theorems 1.1 and 1.2 and Corollary 6.1) determines the spectrum of ordinary tensor ranks under the full flattening bounds. Every list meeting the two conditions above gives the same spectrum, including our fifteen-cut lists for $4\le d\le64$. The first gap occurs at $d=q+2$, when the ranks are exactly $0,1,\ldots,q+2$ and $2q+2$.

## How many points can fifteen cuts handle?

Choose a fixed list of cuts of a finite set. For each two disjoint pairs of points, at least one cut must split both pairs. Encoding cuts by columns of a binary array gives each point a row. Write $D_{ij}$ for the set of columns on which rows $i$ and $j$ differ.

| Requirement | Maximum points with 15 cuts | Minimum cuts for 64 points |
| --- | ---: | ---: |
| $D_{ij} \cap D_{rs} \ne \varnothing$ for four distinct points | 64 | 15 |
| The same for every two pairs, including overlapping pairs | 64 | 15 |

**Theorem 8.4** isolates the role of separation. For minimum distance six alone, [Best et al., Table 1](https://ir.cwi.nl/pub/6624/6624D.pdf#page=24) list the maxima of 64, 128 and 256 rows at lengths 14, 15 and 16, respectively. We prove these values directly for comparison with the separation bounds. Shortening an explicit binary code gives nonlinear arrays of 64 rows on 14 columns and 65 rows on 15 columns. In the first, every row has 42, 7 and 14 neighbours at distances 6, 8 and 10. In both arrays the same two disjoint pairs have no common separating column.

No linearity is assumed. In the 65-row argument, each pair of rows at distance six forces majority votes on pairs of columns. These votes constrain the number of such neighbours. A positive kernel forces more neighbours than the local bound permits. With 64 rows and 14 columns, a different kernel forces distance counts incompatible with an injective projection. Concatenating a five-symbol outer code over the field of four elements with the binary simplex code gives 64 rows on 15 columns.

## Version and licenses

[YURI ODAGIRI](https://orcid.org/0009-0001-2250-1784) · Preprint

Version 1.0.0 · 26 December 2026 · [DOI 10.5281/zenodo.25648240](https://doi.org/10.5281/zenodo.25648240)

The preprint and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This license applies only to those two files.

The Lean code and the registration files are licensed under [Apache 2.0](LICENSE).

[Hexagon record 2612.08203](https://hexagonmath.org/2612.08203) · [Formalization metadata](formalization.yaml)

## Verification

The toolchain is Lean 4.35.0. Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679` in the Lake configuration and manifest. From the repository root run

```sh
lake exe cache get
lake build
lake env lean checks/Verify.lean
```

The first command obtains the Mathlib cache for a fresh environment. The last command prints types and axiom dependencies for all 331 explicit public declarations in the `TensorFlatteningTests` namespace. The proof of each finite check uses Lean kernel reduction. No solver certificates or external search results are needed.

| Subject | Source and selected declarations in `TensorFlatteningTests` |
| --- | --- |
| Universal tests | [Logarithmic](TensorFlatteningTests/Logarithmic.lean) proves `test_iff` for a single tensor and `locus_iff` for equality of solution sets |
| Four-axis splits and the number of cuts | [Quartets](TensorFlatteningTests/Quartets.lean) proves `four_iff_quartets`, `Four.crossing` and `cut_count` |
| Logarithmic bounds | [Parity](TensorFlatteningTests/Parity.lean) proves `quarter`, `greedy` and `parity_strong`. [Logarithmic](TensorFlatteningTests/Logarithmic.lean) proves `minimum_bounds` and `uniform_logarithmic` |
| Varying fields and dimensions | [Growth](TensorFlatteningTests/Growth.lean) proves `lengths_mono`, `minimum_mono`, `lengths_eq`, `universal_iff_strong` and `minimum_theta` |
| Exact counts for four through eight axes | [Five](TensorFlatteningTests/Five.lean) proves `four_bit_exclusion` and `three_anchors`. [Small](TensorFlatteningTests/Small.lean) proves `small_arrays` and `small_minimum` |
| Pairwise differences and the fifteen-test threshold | [Complete](TensorFlatteningTests/Complete.lean) proves `Sufficiency.detects_iff_four_triple`, `Sufficiency.detects_iff_hits`, `Sufficiency.detects_fifteen`, `Sufficiency.nonconstant_fifteen` and `Sufficiency.uniform_fifteen` |
| Coordinate tensors | [Flattening](TensorFlatteningTests/Flattening.lean) defines `flat`, `Pass` and `Detects` and proves `detects_iff` and `rank_of_two_products` |
| Local obstructions | [Obstructions](TensorFlatteningTests/Obstructions.lean) and [Triple](TensorFlatteningTests/Triple.lean) prove `bell_hit` and `triple_hit` |
| Consequences | [Mixed](TensorFlatteningTests/Mixed.lean), [Witness](TensorFlatteningTests/Witness.lean) and [Cuts](TensorFlatteningTests/Cuts.lean) prove `Detects.distance`, `Detects.lower`, `hits_fifteen` and `Four.irredundant` |
| Active axes | [Factor](TensorFlatteningTests/Factor.lean) and [Active](TensorFlatteningTests/Active.lean) prove `Sufficiency.rank_split` and `Sufficiency.rank_active_cut` |
| Crossing cuts | [PivotExistence](TensorFlatteningTests/PivotExistence.lean), [Propagation](TensorFlatteningTests/Propagation.lean), [Crossing](TensorFlatteningTests/Crossing.lean) and [Complete](TensorFlatteningTests/Complete.lean) prove the contraction step `Sufficiency.propagate_with_contraction` and the general rule `Sufficiency.cross_rank` |
| Proposition 5.2 | [Complete](TensorFlatteningTests/Complete.lean) proves `Sufficiency.cross_on_active` and `Sufficiency.four_active`. For at most three active axes see `Sufficiency.few_active` in [Active](TensorFlatteningTests/Active.lean) |
| Generating all cuts | [Closure](TensorFlatteningTests/Closure.lean) and [Join](TensorFlatteningTests/Join.lean) prove `Sufficiency.all_cuts` and `Sufficiency.assemble` |
| Binary rows | [Labels](TensorFlatteningTests/Labels.lean) and [Separation](TensorFlatteningTests/Separation.lean) prove `Four.project` and `simultaneous_iff` |
| Fifteen columns | [Majority](TensorFlatteningTests/Majority.lean), [Packing](TensorFlatteningTests/Packing.lean) and [Kernel](TensorFlatteningTests/Kernel.lean) prove `Four.max_rows` |
| Fourteen columns | [Equality](TensorFlatteningTests/Equality.lean) and [Capacity](TensorFlatteningTests/Capacity.lean) prove `distribution` and `Four.max_rows14` |
| Boundary cases, comparison and exact witness ranks | [Comparison](TensorFlatteningTests/Comparison.lean) proves `detects_two`, `detects_three`, `shortCuts_count_64`, `bell_exact` and `triple_exact` |
| Distance alone | [Shortening](TensorFlatteningTests/Shortening.lean) proves `code16_distance`, `shortening`, `short14_profile` and `short_fail`. [Distance](TensorFlatteningTests/Distance.lean) proves `distance_max`, `moments`, `certificate_factors` and `test14_factors` |
| Construction | [Construction](TensorFlatteningTests/Construction.lean) proves `example_strong` and `fifteen_iff` |

To typeset the manuscript, use a TeX installation with TikZ and run

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## Comparing the statements with the proofs

The [Challenge](FlatteningReview/Challenge.lean) states 16 results using only Mathlib. It includes all mathematical definitions needed to read the statements, with one deliberate placeholder per theorem. The [Solution](FlatteningReview/Solution.lean) proves them using the [proof library of the preprint](https://github.com/ixixi/tensor-flattening-tests/tree/93f923cf548d3808aac4ce6cd2d9876ea9473706). The two modules compile independently. The [configuration](comparator.json) lists the declarations in the namespace **FlatteningReview** and permits only the three standard axioms listed above.

On Linux with bubblewrap available, run

~~~sh
lake build FlatteningReview.Solution
lake comparator
~~~

| Paper | Compared theorem | Scope |
|---|---|---|
| Lemma 1.2 | `balanced_splits` | At least two of the three balanced splits occur on every quartet exactly when W holds. |
| Theorem 1.1 and Lemma 2.1 | `universal_tests` | Both the W and T criterion and the characterization by the two families of witnesses, including pairwise differences. |
| Section 2, two and three axes | `boundary_tests` | For two axes a nonconstant test is necessary exactly when both dimensions exceed two. |
| Proposition 4.1 | `crossing` | Arbitrary Boolean combinations of cuts under the four block rank hypotheses. |
| Proposition 5.2 | `four_active` | For a single passing tensor with four or more active axes, W suffices. |
| Theorem 1.3 | `logarithmic_bounds` | Existence of the minimum and both explicit bounds in terms of binary ceiling logarithms. |
| Theorem 1.3 | `large_dimensions` | The stronger lower bound applies to every feasible length when all dimensions are at least three. |
| Theorem 1.3 | `monotonicity` | Monotonicity for two arbitrary fields. Equality at fixed counts follows by applying it in both directions. |
| Theorem 1.3 | `common_list` | One list chosen before the field and dimensions, satisfying S and containing no constant test. |
| Theorem 1.3 | `growth` | Logarithmic order when the field and dimensions vary with the number of axes. |
| Theorem 1.4 | `fifteen` | Equivalence, a common list for all fields and dimensions, and the lower bounds at 64 and beyond. |
| Proposition 7.2 | `small_minimum` | All entries in the table of minimum lengths for four through eight axes. |
| Theorem 8.1 | `separation_threshold` | The common sharp threshold for W and S, without assuming at least four rows. |
| Theorem 8.1 | `capacities` | Upper bounds for arrays satisfying W with at most 15 and at most 14 columns. |
| Theorem 8.4 | `distance_bound` | Distance six alone bounds the row count by 64 times two to the number of columns beyond fourteen. |
| Theorem 8.4 | `distance_witnesses` | Sharp examples with 64, 128 and 256 rows. Nonlinear examples at 64 and 65 rows violate W, with the stated distance profile at 64. |

## AI assistance

Yuri Odagiri directed the research and checked and understood parts of the paper. AI generated most of the text. OpenAI Codex (GPT-6.3 Astra) developed and checked the Lean proofs from the research notes, revised the mathematical arguments, checked references and prepared the manuscript, figures and comparison modules. Gemini provided feedback on the paper. Only AI agents reviewed the Lean content. The author has not checked the Lean formalization personally.
