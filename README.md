# Erdős Problem #197 — Structural Obstructions & DEGS Formalization (Lean 4)

Partial result on **Erdős Problem #197** (*"Can `ℕ` be partitioned into two sets, each admitting an ω-permutation avoiding monotone 3-term arithmetic progressions?"*). **The general 2-set problem remains OPEN.**

## What is proved (100% Lean 4, zero `sorry`, standard axioms only)

### Original theorem — Universal Guard-Pair Negabinary Contraction Amplifier
- **`Erdos197.no_3AP_free_order_two_guards`** (`Erdos197/IntervalObstruction.lean`): For **any** `d ≥ 1`, `n ≥ 1`, and `p : ℕ`, there is no 3-AP-free linear order on `[p + (3n + 1)d, p + (12n + 3)d]` satisfying both guard precedences `p + 2x ≺ p + x` and `p + (2x - d) ≺ p + x`. Completely elementary backward negabinary contraction proof — zero SAT, zero parity case-splits.
- **`Erdos197.permutable_no_quadrupling_blocks`**: Every 3-permutable `S ⊆ ℕ` containing `p < q` (`d = q - p`) eventually contains no full interval `[p + (3n+1)d, p + (12n+3)d]`.
- **`Erdos197.permutable_no_large_ratio_intervals`**: Every 3-permutable `S ⊆ ℕ` has constants `L₀, C` such that no `[L, 4L + C]` (`L ≥ L₀`) lies in `S`.
- **`Erdos197.permutable_no_ratio_gt_four_intervals`**: No 3-permutable `S ⊆ ℕ` contains arbitrarily large `[L, ⌊rL⌋]` for any real `r > 4`.
- **`Erdos197.no_superexponential_alternating_partition`**, **`Erdos197.no_geometric_block_partition_gt_four`**, **`Erdos197.no_int_geometric_block_partition_ge_five`**: Rules out **all** alternating geometric block partitions `[⌊r^m⌋, ⌊r^(m+1)⌋)` for every real `r > 4` (including integer bases `b ≥ 5`) and **all** super-exponential alternating block partitions.

### Additional partition obstructions (`Erdos197/PartitionObstructions.lean`)
- **`Erdos197.permutable_density_le_complement_banach`**: General upper-density vs. complement upper-Banach-density inequality (`α ≤ β`).
- **`Erdos197.no_irrational_beatty_partition`** & **`Erdos197.not_permutable_beatty_two`**: Rules out all homogeneous Beatty partitions for `α > 1` (irrational via Banach density, `α = 2` via infinite AP).
- **`Erdos197.no_thueMorse_partition`**: Rules out both halves of the Thue–Morse partition (`even` via doubling closure `0, M, 2M`; `odd` via `{1, 2}` forcing `2M - 2, 2M - 1` of opposite parity).
- **`Erdos197.not_permutable_rudinShapiro_even`**: Rules out the even Rudin–Shapiro set.

### Classical baseline (`Erdos197/Basic.lean`, `Erdos197/ThreeSetDEGS.lean`)
- Exact upstream `HasMonotoneAP` characterization (`Erdos197/Statement.lean`, copied verbatim from `google-deepmind/formal-conjectures`).
- **`Erdos197.not_permutable_univ`** & **`Erdos197.not_permutable_of_contains_infinite_AP`**: Davis–Entringer–Graham–Simmons (1977) impossibility of `ℕ` and any set containing an infinite AP.
- **`Erdos197.erdos_197_three_sets`**: Full constructive proof of the DEGS (1977) 3-set partition of `ℕ` via Fibonacci blocks grouped modulo 3.

## Literature attribution
- J. Davis, R. Entringer, R. Graham, G. Simmons (1977): Original 3-set partition and impossibility of `ℕ`.
- J. Geneson (`arXiv:2608.12604`, 2026): Density lower bound `α_ℕ(3) ≥ 2/3` using ratio-4 doubling blocks with bottom slivers removed (ratio `< 2`).
- W. Kasel (`arXiv:2609.02939`, 2026): Disproof of the canonical dyadic set `S_A = ⋃_{k≥2 even} (2^{k-1}, 2^k]` (`r = 2`), orbit obstruction, balance law, and ray piercing. Our negabinary contraction amplifier covers the disjoint regime `r > 4` and arbitrary super-exponential alternating partitions with a purely elementary order-theoretic proof.

## Verification
```bash
PATH="$HOME/.elan/bin:$PATH" lake build
```
All modules build with 0 errors, 0 warnings, 0 `sorry`, and depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
