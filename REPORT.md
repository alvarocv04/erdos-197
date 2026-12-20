# Report — Erdős Problem #197 (Partial Result, Lean 4)

- **Problem:** Erdős Problem #197 (Davis–Entringer–Graham–Simmons / Erdős–Graham): *Can `ℕ` be partitioned into two sets, each admitting an ω-permutation free of monotone 3-term arithmetic progressions?*
- **Status:** **Partial result.** The full 2-set question remains open.
- **Exact formalization target:** `reference_197.lean` (verbatim from `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/197.lean`).
- **Lean toolchain:** `leanprover/lean4:v4.34.1` with Mathlib `v4.34.1`.

## Summary of Main Theorems

| Module | Theorem | Status |
|---|---|---|
| `Erdos197/Basic.lean` | `hasMonotoneAP_three_iff_of_injective` | Exact characterization for injective `g : ℕ → ℕ` |
| `Erdos197/Basic.lean` | `record_max_reflection`, `exists_record_max_after`, `forced_guard_precedence` | Core reflection & guard laws |
| `Erdos197/Basic.lean` | `not_permutable_univ`, `not_permutable_of_contains_infinite_AP`, `not_permutable_of_doubling_closed` | DEGS (1977) + doubling-closure kill |
| `Erdos197/IntervalObstruction.lean` | **`no_3AP_free_order_two_guards`** | **Original:** universal negabinary contraction amplifier for all `d ≥ 1, n ≥ 1` |
| `Erdos197/IntervalObstruction.lean` | **`permutable_no_large_ratio_intervals`**, **`permutable_no_ratio_gt_four_intervals`** | **Original:** no 3-permutable `S` contains arbitrarily large `[L, 4L + C]` or `[L, ⌊rL⌋]` (`r > 4`) |
| `Erdos197/IntervalObstruction.lean` | **`no_superexponential_alternating_partition`**, **`no_geometric_block_partition_gt_four`** | **Original:** kills all alternating geometric partitions (`r > 4`) and all super-exponential block partitions |
| `Erdos197/PartitionObstructions.lean` | `permutable_density_le_complement_banach`, `no_irrational_beatty_partition`, `not_permutable_beatty_two` | Banach-density bound & all Beatty partitions (`α > 1`) |
| `Erdos197/PartitionObstructions.lean` | `no_thueMorse_partition`, `not_permutable_rudinShapiro_even` | Thue–Morse (both halves) & Rudin–Shapiro color 0 |
| `Erdos197/ThreeSetDEGS.lean` | `exists_finset_order_no_3AP`, `erdos_197_three_sets` | Full DEGS (1977) 3-set partition via Fibonacci blocks mod 3 |

## Proof Sketch of the Universal Guard-Pair Amplifier
Let `p < q` be any two elements of a 3-permutable set `S` with gap `d = q - p ≥ 1`. Once both `p, q` are placed in `f : ℕ ≃ S`, every sufficiently large element `x ∈ S` satisfies `pos (2x - p) < pos x` and `pos (2x - q) < pos x` whenever those reflections lie in `S`. Writing `R(u) = pos(p + u)` on `[lo, hi] = [(3n+1)d, (12n+3)d]` and `c = (6n+2)d`:
1. **Seed:** For `a₀ = (4n+1)d`, `G₀(a₀)` gives `R(2a₀) < R(a₀)`; the AP `(a₀, 2a₀, 3a₀)` gives `R(2a₀) < R(3a₀)`; `G_d(c)` gives `R(3a₀) < R(c)` (since `2c - d = 3a₀`); hence `R(2a₀) < R(c)`, and the AP `(2a₀, c, (4n+2)d)` gives `R((4n+2)d) < R(c)`.
2. **Contraction induction:** For every `q ∈ [3n+1, 5n+2]`, put `q' = (6n+2) - ⌊q/2⌋` and `ε = q mod 2`. The measure `μ(q) = 2|q - (4n+2)| + [q > 4n+2]` strictly decreases at each step, and the AP `((2q'-ε)d, c, qd)` combined with `G₀(q'd)` or `G_d(q'd)` propagates `R(q'd) < R(c)` to `R(qd) < R(c)`.
3. **Contradiction:** At `q = 3n+1`, we obtain `R(lo) < R(c)`, contradicting `G₀(lo) : R(c) < R(lo)`.

## Non-duplication & Attribution
- Checked `teorth/erdosproblems`, `erdosproblemaday.com` (0 prior attempts on #197), `google-deepmind/formal-conjectures` (0 solution PRs on #197), and 2026 arXiv preprints:
  - Jesse Geneson, `arXiv:2608.12604` (2026)
  - William Kasel, `arXiv:2609.02939` (2026) — handles the canonical dyadic set (`r = 2`), orbit obstruction, balance law, and ray piercing. Our negabinary contraction amplifier works for every `d ≥ 1` and every `r > 4` (plus all super-exponential alternating partitions) without SAT or dyadic residue assumptions.

## Verification
Verified with `lake build`, `#print axioms` (all 15 main theorems use only `[propext, Classical.choice, Quot.sound]`), and hygiene grep (0 code hits for `sorry|admit|axiom|opaque|partial|unsafe|implemented_by|extern|native_decide|set_option`).
