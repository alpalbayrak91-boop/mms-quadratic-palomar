# The Manickam-Miklos-Singhi Conjecture for `n >= 8k^2` (Chowdhury-Sarkis-Shahriari 2014) in Lean 4

Complete, zero-`sorry` Lean 4 formalization of Theorem 1.4 of Chowdhury, Sarkis, and Shahriari (*Journal of Combinatorial Theory, Series A* 128 (2014), 84-103, [`arXiv:1309.2212`](https://arxiv.org/abs/1309.2212)), verifying the 1988 Manickam-Miklos-Singhi conjecture for `n >= 8 * k ^ 2`, structured for mechanical verification with [`comparator`](https://github.com/leanprover/comparator) and submission to the [Palomar formalization registry](https://submit.palomar-registry.org/).

## Formalized Statements

`Challenge.lean` reproduces `ManickamMiklosSinghiConjecture.nonnegSubsetCount` and the target declaration verbatim from [`FormalConjectures/Paper/ManickamMiklosSinghiConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/4cd9f908559b43f5c381bd90efdee87d94377ad2/FormalConjectures/Paper/ManickamMiklosSinghiConjecture.lean) in `google-deepmind/formal-conjectures`:

- `ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.quadratic`: for `1 <= k`, `8 * k ^ 2 <= n`, and `x : Fin n -> ℝ` with `∑ i, x i = 0`, `(n - 1).choose (k - 1) <= nonnegSubsetCount n k x`.
- `ManickamMiklosSinghiConjecture.mms_quadratic_star_equality` (`MMSQuadratic/MainTheorem.lean`): proves the accompanying star equality characterization of Chowdhury-Sarkis-Shahriari Theorem 1.4 (`2 <= k`, `8 * k ^ 2 <= n`).

Every declaration compiles with zero `sorry` and depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Proof Architecture

1. **Integer Binomial Telescoping & Bose-Mesner Double-Counting (`MMSQuadratic/DoubleCount.lean`)**:
   Replaces association-scheme eigenvector algebra by direct `Finset` double-counting over `univ.powersetCard k` (`sum_powersetCard_not_disjoint_eq`, `sum_powersetCard_inter_card_one_eq`) and a single integer telescoping bound `choose_le_add_mul_pred` (`a.choose r <= b.choose r + (a - b) * (a - 1).choose (r - 1)`) together with `(n - 1) * (n - 2).choose (k - 2) = (k - 1) * (n - 1).choose (k - 1)`, keeping a uniform factor `n - 1` throughout without rational fractions.
2. **Inductive Bipartite Double-Counting for Divisible Sets (`MMSQuadratic/Averaging.lean`)**:
   Proves the divisible `k | m` Manickam-Singhi theorem (`card_nonneg_powersetCard_mul`) directly on any `Finset` of size `q * k` by induction on `q` and bipartite double-counting between negative and nonnegative disjoint `k`-subsets, then extends any negative `k`-subset `T` to size `k + (n % k)` (`exists_superset_card_neg_sum`) to obtain `(n - 2 * k).choose (k - 1)` nonnegative `k`-subsets disjoint from `T` (`card_nonneg_disjoint_of_neg_sum`).
3. **Antitone Pivot Reduction, Inclusion-Exclusion Fibers & Closure (`MMSQuadratic/MainTheorem.lean`)**:
   Reduces to `Antitone` weights via `Tuple.sort`, proves via separating-pivot inequalities (`sum_le_sum_of_card_eq_of_pivot`) that `A = {0, ..., k - 1}` maximizes the weight sum over all `k`-subsets and that `C = {0, k, ..., 2k - 2}` maximizes it over the `k`-subsets meeting `A` in exactly one element (this bound is what controls the sums of those subsets), and counts exact fibers outside `0` via inclusion-exclusion (`card_fiber_in_symm`, `card_fiber_outside`). The final count splits into two cases: if every `k`-subset containing `0` has nonnegative sum, those subsets already give the bound; otherwise Lean picks a negative-sum `k`-subset `T` containing `0`, so the subsets containing `0` and the subsets disjoint from `T` form two disjoint families whose nonnegative members are counted together, using `(8 * k - 4) * (k - 1) < n - 1` for all `n >= 8 * k ^ 2`, `k >= 2`.

## Verification

```bash
lake build
bash scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
```

## License

Released under the Apache-2.0 License (see `LICENSE`).
