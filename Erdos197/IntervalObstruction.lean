/-
Original Result: Universal Guard-Pair Negabinary Contraction Amplifier.

For ANY two distinct elements `p < q` in a subset `S ⊆ ℕ` (gap `d = q - p ≥ 1`)
and ANY `n ≥ 1`, there is NO 3-AP-free linear order on the interval
`[p + (3n + 1)d, p + (12n + 3)d]` satisfying the two guard precedences:
  `p + 2x < p + x`   and   `p + (2x - d) < p + x`
whenever both endpoints lie in the interval.

Consequences (all proved unconditionally with zero SAT and zero sorry):
- `permutable_no_quadrupling_blocks`
- `permutable_no_large_ratio_intervals`: no permutable `S` contains arbitrarily
  large intervals `[L, 4L + C]` (for a constant `C` depending only on `S`).
- `permutable_no_ratio_gt_four_intervals`: no permutable `S` contains arbitrarily
  large intervals `[L, ⌊rL⌋]` for any real `r > 4`.
- `no_superexponential_alternating_partition`: no alternating block partition with
  `a(m+1) / a(m) → ∞` (or eventually `≥ 5 * a(m)`) solves Erdős #197.
- `no_geometric_block_partition_gt_four`: no alternating geometric block partition
  `[⌊r^m⌋, ⌊r^(m+1)⌋)` with ANY real `r > 4` solves Erdős #197.
- `no_int_geometric_block_partition_ge_five`: integer base `b ≥ 5`.
-/
import Erdos197.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith

namespace Erdos197

/-- **Universal Guard-Pair Interval Obstruction (Negabinary Contraction Amplifier).**

Let `d ≥ 1`, `n ≥ 1`, `p : ℕ`, `lo := (3n + 1)d`, `hi := (12n + 3)d`.
No function `rank : ℕ → ℕ` can satisfy the symmetric 3-AP-free order rule on
`Icc (p + lo) (p + hi)` together with the two shifted guard precedences
`rank (p + 2x) < rank (p + x)` and `rank (p + (2x - d)) < rank (p + x)`. -/
theorem no_3AP_free_order_two_guards {p d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (rank : ℕ → ℕ)
    (hAP : ∀ u v w : ℕ,
      (3 * n + 1) * d ≤ u → u ≤ (12 * n + 3) * d →
      (3 * n + 1) * d ≤ v → v ≤ (12 * n + 3) * d →
      (3 * n + 1) * d ≤ w → w ≤ (12 * n + 3) * d →
      u + w = 2 * v → u ≠ w →
      (rank (p + u) < rank (p + v) → rank (p + w) < rank (p + v)) ∧
      (rank (p + v) < rank (p + u) → rank (p + v) < rank (p + w)))
    (hG0 : ∀ x : ℕ,
      (3 * n + 1) * d ≤ x → 2 * x ≤ (12 * n + 3) * d →
      rank (p + 2 * x) < rank (p + x))
    (hGd : ∀ x : ℕ,
      (3 * n + 1) * d ≤ x → 2 * x - d ≤ (12 * n + 3) * d → d ≤ 2 * x →
      rank (p + (2 * x - d)) < rank (p + x)) : False := by
  let R : ℕ → ℕ := fun u ↦ rank (p + u)
  let c : ℕ := (6 * n + 2) * d
  -- Step 0: Seed inequality `R ((4n + 2)d) < R c`.
  have hseed : R ((4 * n + 2) * d) < R c := by
    let a0 : ℕ := (4 * n + 1) * d
    have ha0_lo : (3 * n + 1) * d ≤ a0 := by dsimp [a0]; nlinarith
    have ha0_hi : a0 ≤ (12 * n + 3) * d := by dsimp [a0]; nlinarith
    have h2a0_lo : (3 * n + 1) * d ≤ 2 * a0 := by dsimp [a0]; nlinarith
    have h2a0_hi : 2 * a0 ≤ (12 * n + 3) * d := by dsimp [a0]; nlinarith
    have h3a0_lo : (3 * n + 1) * d ≤ 3 * a0 := by dsimp [a0]; nlinarith
    have h3a0_hi : 3 * a0 ≤ (12 * n + 3) * d := by dsimp [a0]; nlinarith
    have hc_lo : (3 * n + 1) * d ≤ c := by dsimp [c]; nlinarith
    have hc_hi : c ≤ (12 * n + 3) * d := by dsimp [c]; nlinarith
    have h1 : R (2 * a0) < R a0 := hG0 a0 ha0_lo h2a0_hi
    have h2 : R (2 * a0) < R (3 * a0) :=
      (hAP a0 (2 * a0) (3 * a0) ha0_lo ha0_hi h2a0_lo h2a0_hi h3a0_lo h3a0_hi
        (by omega) (by dsimp [a0]; nlinarith)).2 h1
    have h3 : R (3 * a0) < R c := by
      have heq : 2 * c - d = 3 * a0 := by
        dsimp [c, a0]
        have : 2 * ((6 * n + 2) * d) = 3 * ((4 * n + 1) * d) + d := by ring
        omega
      have hg := hGd c hc_lo (by rw [heq]; exact h3a0_hi) (by dsimp [c]; nlinarith)
      simpa [heq] using hg
    have h2c : R (2 * a0) < R c := lt_trans h2 h3
    exact (hAP (2 * a0) c ((4 * n + 2) * d) h2a0_lo h2a0_hi hc_lo hc_hi
      (by nlinarith) (by nlinarith)
      (by dsimp [c, a0]; ring) (by dsimp [a0]; nlinarith)).1 h2c
  -- Step 1: Backward negabinary contraction on `q ∈ [3n + 1, 5n + 2]`.
  let μ : ℕ → ℕ := fun q ↦
    2 * ((q - (4 * n + 2)) + ((4 * n + 2) - q)) + if 4 * n + 2 < q then 1 else 0
  have hamp : ∀ m : ℕ, ∀ q : ℕ, μ q = m → 3 * n + 1 ≤ q → q ≤ 5 * n + 2 → R (q * d) < R c := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro q hmq hq_lo hq_hi
      by_cases hbase : q = 4 * n + 2
      · subst hbase; exact hseed
      · let eps : ℕ := q % 2
        let q' : ℕ := (6 * n + 2) - q / 2
        have hq'_lo : 3 * n + 1 ≤ q' := by dsimp [q']; omega
        have hq'_hi : q' ≤ 5 * n + 2 := by dsimp [q']; omega
        have hμ_lt : μ q' < m := by
          rw [← hmq]
          dsimp [μ, q']
          split_ifs <;> omega
        have hih : R (q' * d) < R c := ih (μ q') hμ_lt q' rfl hq'_lo hq'_hi
        let z : ℕ := (2 * q' - eps) * d
        have hz_lo : (3 * n + 1) * d ≤ z := by
          dsimp [z, eps]
          exact Nat.mul_le_mul_right d (by omega)
        have hz_hi : z ≤ (12 * n + 3) * d := by
          dsimp [z, eps]
          exact Nat.mul_le_mul_right d (by dsimp [q']; omega)
        have hz_lt_q' : R z < R (q' * d) := by
          by_cases hpar : q % 2 = 0
          · have heps : eps = 0 := hpar
            have hzeq : z = 2 * (q' * d) := by dsimp [z]; rw [heps, Nat.sub_zero]; ring
            have hg := hG0 (q' * d) (Nat.mul_le_mul_right d hq'_lo) (by rw [← hzeq]; exact hz_hi)
            simpa [hzeq] using hg
          · have heps : eps = 1 := by dsimp [eps]; omega
            have hzeq : z = 2 * (q' * d) - d := by
              dsimp [z]; rw [heps, Nat.sub_mul, one_mul, mul_assoc]
            have hle : d ≤ 2 * (q' * d) := by nlinarith
            have hg := hGd (q' * d) (Nat.mul_le_mul_right d hq'_lo) (by rw [← hzeq]; exact hz_hi) hle
            simpa [hzeq] using hg
        have hzc : R z < R c := lt_trans hz_lt_q' hih
        have hsum_q : z + q * d = 2 * c := by
          have h1 : (2 * q' - eps) + q = 12 * n + 4 := by dsimp [q', eps]; omega
          calc z + q * d = ((2 * q' - eps) + q) * d := by dsimp [z]; ring
            _ = (12 * n + 4) * d := by rw [h1]
            _ = 2 * c := by dsimp [c]; ring
        have hne_q : z ≠ q * d := by
          intro h
          have : 2 * q' - eps = q := Nat.eq_of_mul_eq_mul_right hd (by simpa [z] using h)
          dsimp [q', eps] at this
          omega
        exact (hAP z c (q * d)
          hz_lo hz_hi
          (by dsimp [c]; nlinarith) (by dsimp [c]; nlinarith)
          (Nat.mul_le_mul_right d hq_lo) (by nlinarith)
          hsum_q hne_q).1 hzc
  -- Step 2: Apply at `q = 3n + 1` and contradict Guard 0 on `(3n + 1)d`!
  have hlo : R ((3 * n + 1) * d) < R c := hamp (μ (3 * n + 1)) (3 * n + 1) rfl (by omega) (by omega)
  have hrev : R c < R ((3 * n + 1) * d) := by
    have heq : 2 * ((3 * n + 1) * d) = c := by dsimp [c]; ring
    have hg := hG0 ((3 * n + 1) * d) le_rfl (by rw [heq]; dsimp [c]; nlinarith)
    simpa [heq] using hg
  exact lt_asymm hlo hrev

/-- **No Quadrupling Blocks Theorem:**
If `S` is 3-permutable and contains two distinct elements `p < q` (`d = q - p`),
then for all sufficiently large `n`, `S` cannot contain the full interval
`[p + (3n + 1)d, p + (12n + 3)d]`. -/
theorem permutable_no_quadrupling_blocks {S : Set ℕ} (hS : Permutable S)
    {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hpq : p < q) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ¬(Set.Icc (p + (3 * n + 1) * (q - p)) (p + (12 * n + 3) * (q - p)) ⊆ S) := by
  classical
  obtain ⟨f, hf⟩ := hS
  let d : ℕ := q - p
  have hd : 1 ≤ d := by dsimp [d]; omega
  let F : Finset S := {⟨p, hp⟩, ⟨q, hq⟩}
  obtain ⟨M₀, hM₀⟩ := forced_guard_precedence hf F
  refine ⟨M₀ + 1, fun n hn hsub ↦ ?_⟩
  let rank : ℕ → ℕ := fun x ↦ if hx : x ∈ S then f.symm ⟨x, hx⟩ else 0
  have hmem : ∀ u : ℕ, (3 * n + 1) * d ≤ u → u ≤ (12 * n + 3) * d → p + u ∈ S := by
    intro u hlo hhi
    exact hsub ⟨by dsimp [d] at hlo; omega, by dsimp [d] at hhi; omega⟩
  have hge_M₀ : ∀ u : ℕ, (3 * n + 1) * d ≤ u → M₀ ≤ p + u := by
    intro u hlo; nlinarith
  apply no_3AP_free_order_two_guards (p := p) (d := d) (n := n) hd (by omega) rank
  · intro u v w hu1 hu2 hv1 hv2 hw1 hw2 hsum hne
    have hmu := hmem u hu1 hu2
    have hmv := hmem v hv1 hv2
    have hmw := hmem w hw1 hw2
    have hrule := not_hasMonotoneAP_three_order_rule hf ⟨p + u, hmu⟩ ⟨p + v, hmv⟩ ⟨p + w, hmw⟩
      (by change (p + u) + (p + w) = 2 * (p + v); omega)
      (fun h ↦ hne (by
        have hval : p + u = p + w := congrArg Subtype.val h
        omega))
    simpa [rank, hmu, hmv, hmw] using hrule
  · intro x hx1 hx2
    have hmx := hmem x hx1 (by omega)
    have hm2 := hmem (2 * x) (by omega) hx2
    have hprec := (hM₀ ⟨p + x, hmx⟩ (hge_M₀ x hx1) ⟨p, hp⟩ (by simp [F])).2
    have heq : 2 * (p + x) - p = p + 2 * x := by omega
    have hlt := hprec (by simpa [heq] using hm2)
    simpa [rank, hmx, hm2, heq] using hlt
  · intro x hx1 hx2 hdx
    have hmx := hmem x hx1 (by
      have : x + d ≤ 2 * x := by nlinarith
      exact le_trans (Nat.le_sub_of_add_le this) hx2)
    have h2x_ge : (3 * n + 1) * d ≤ 2 * x - d := by
      have : (3 * n + 1) * d + d ≤ 2 * x := by nlinarith
      exact Nat.le_sub_of_add_le this
    have hm2 := hmem (2 * x - d) h2x_ge hx2
    have hprec := (hM₀ ⟨p + x, hmx⟩ (hge_M₀ x hx1) ⟨q, hq⟩ (by simp [F])).2
    have heq : 2 * (p + x) - q = p + (2 * x - d) := by dsimp [d]; omega
    have hlt := hprec (by simpa [heq] using hm2)
    simpa [rank, hmx, hm2, heq] using hlt

/-- **No Large-Ratio Intervals Theorem (Universal):**
For EVERY 3-permutable set `S ⊆ ℕ`, there exist constants `L₀, C : ℕ` such that
`S` contains NO interval `[L, 4L + C]` with `L ≥ L₀`. -/
theorem permutable_no_large_ratio_intervals {S : Set ℕ} (hS : Permutable S) :
    ∃ L₀ C : ℕ, ∀ L : ℕ, L₀ ≤ L → ¬(Set.Icc L (4 * L + C) ⊆ S) := by
  have hinf : S.Infinite := permutable_infinite hS
  obtain ⟨p, hp⟩ := hinf.nonempty
  obtain ⟨q, hq, hpq⟩ := hinf.exists_gt p
  let d : ℕ := q - p
  have hd : 1 ≤ d := by dsimp [d]; omega
  obtain ⟨N₀, hN₀⟩ := permutable_no_quadrupling_blocks hS hp hq hpq
  refine ⟨p + (3 * N₀ + 1) * d, 15 * d, fun L hL hsub ↦ ?_⟩
  let n : ℕ := (L - p) / (3 * d) + 1
  have hn_ge : N₀ ≤ n := by
    have h1 : (3 * N₀ + 1) * d ≤ L - p := by
      exact Nat.le_sub_of_add_le (by simpa [add_comm] using hL)
    have h2 : N₀ * (3 * d) ≤ L - p := by nlinarith
    have h3 : N₀ ≤ (L - p) / (3 * d) := (Nat.le_div_iff_mul_le (show 0 < 3 * d by omega)).mpr h2
    exact Nat.le_trans h3 (Nat.le_succ _)
  have hL_le : L ≤ p + (3 * n + 1) * d := by
    have hdiv : L - p < 3 * d * ((L - p) / (3 * d) + 1) :=
      Nat.lt_mul_div_succ (L - p) (by dsimp [d]; omega)
    have h3 : (3 * n + 1) * d = 3 * d * ((L - p) / (3 * d) + 1) + d := by dsimp [n]; ring
    have hpL : p ≤ L := by omega
    rw [h3]
    omega
  have hhi_le : p + (12 * n + 3) * d ≤ 4 * L + 15 * d := by
    have hdiv : (L - p) / (3 * d) * (3 * d) ≤ L - p := Nat.div_mul_le_self (L - p) (3 * d)
    dsimp [n]
    have h12 : (12 * ((L - p) / (3 * d) + 1) + 3) * d =
        4 * ((L - p) / (3 * d) * (3 * d)) + 15 * d := by ring
    rw [h12]
    omega
  have hsub' : Set.Icc (p + (3 * n + 1) * d) (p + (12 * n + 3) * d) ⊆ S :=
    fun x hx ↦ hsub ⟨le_trans hL_le hx.1, le_trans hx.2 hhi_le⟩
  exact hN₀ n hn_ge hsub'

/-- **No Ratio-`> 4` Intervals Theorem:**
For EVERY 3-permutable set `S ⊆ ℕ` and EVERY real `r > 4`, there exists `L₀`
such that `S` contains NO interval `[L, ⌊r · L⌋]` with `L ≥ L₀`. -/
theorem permutable_no_ratio_gt_four_intervals {S : Set ℕ} (hS : Permutable S)
    {r : ℝ} (hr : 4 < r) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ¬(Set.Icc L ⌊r * (L : ℝ)⌋₊ ⊆ S) := by
  obtain ⟨L₁, C, hC⟩ := permutable_no_large_ratio_intervals hS
  have hdiff : 0 < r - 4 := sub_pos.mpr hr
  obtain ⟨L₂, hL₂⟩ := exists_nat_gt (((C : ℝ) + 1) / (r - 4))
  refine ⟨max L₁ L₂, fun L hL hsub ↦ ?_⟩
  have hL_ge1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL_ge2 : L₂ ≤ L := le_trans (le_max_right _ _) hL
  have hfloor : 4 * L + C ≤ ⌊r * (L : ℝ)⌋₊ := by
    have h1 : ((C : ℝ) + 1) / (r - 4) < (L : ℝ) :=
      lt_of_lt_of_le hL₂ (Nat.cast_le.mpr hL_ge2)
    have h2 : (C : ℝ) + 1 < (r - 4) * (L : ℝ) := by
      have := (div_lt_iff₀ hdiff).mp h1
      linarith
    have h3 : ((4 * L + C : ℕ) : ℝ) ≤ r * (L : ℝ) := by push_cast; linarith
    exact Nat.le_floor h3
  exact hC L hL_ge1 (fun x hx ↦ hsub ⟨hx.1, le_trans hx.2 hfloor⟩)

/-- Alternating block union generated by a boundary sequence `a : ℕ → ℕ`:
even blocks `[a (2k), a (2k+1))`. -/
def alternatingBlocksEven (a : ℕ → ℕ) : Set ℕ :=
  {x : ℕ | ∃ k : ℕ, a (2 * k) ≤ x ∧ x < a (2 * k + 1)}

/-- Odd alternating blocks `[a (2k+1), a (2k+2))`. -/
def alternatingBlocksOdd (a : ℕ → ℕ) : Set ℕ :=
  {x : ℕ | ∃ k : ℕ, a (2 * k + 1) ≤ x ∧ x < a (2 * k + 2)}

/-- **No Super-Exponential Alternating Block Partition:**
If `a : ℕ → ℕ` grows faster than factor `4` (specifically, for every `C`,
eventually `4 * a m + C + 1 ≤ a (m + 1)`), then NEITHER half of the alternating
block partition is 3-permutable. -/
theorem no_superexponential_alternating_partition {a : ℕ → ℕ}
    (ha_unbdd : ∀ B : ℕ, ∃ K : ℕ, ∀ m : ℕ, K ≤ m → B ≤ a m)
    (ha_gap : ∀ C : ℕ, ∃ K : ℕ, ∀ m : ℕ, K ≤ m → 4 * a m + C + 1 ≤ a (m + 1)) :
    ¬Permutable (alternatingBlocksEven a) ∧ ¬Permutable (alternatingBlocksOdd a) := by
  constructor
  · intro hP
    obtain ⟨L₀, C, hC⟩ := permutable_no_large_ratio_intervals hP
    obtain ⟨K₁, hK₁⟩ := ha_unbdd L₀
    obtain ⟨K₂, hK₂⟩ := ha_gap C
    let k : ℕ := max K₁ K₂
    have hL : L₀ ≤ a (2 * k) := hK₁ (2 * k) (by omega)
    have hgap : 4 * a (2 * k) + C + 1 ≤ a (2 * k + 1) := hK₂ (2 * k) (by omega)
    exact hC (a (2 * k)) hL (fun x hx ↦ ⟨k, hx.1, lt_of_le_of_lt hx.2 (by omega)⟩)
  · intro hP
    obtain ⟨L₀, C, hC⟩ := permutable_no_large_ratio_intervals hP
    obtain ⟨K₁, hK₁⟩ := ha_unbdd L₀
    obtain ⟨K₂, hK₂⟩ := ha_gap C
    let k : ℕ := max K₁ K₂
    have hL : L₀ ≤ a (2 * k + 1) := hK₁ (2 * k + 1) (by omega)
    have hgap : 4 * a (2 * k + 1) + C + 1 ≤ a (2 * k + 2) := hK₂ (2 * k + 1) (by omega)
    exact hC (a (2 * k + 1)) hL (fun x hx ↦ ⟨k, hx.1, lt_of_le_of_lt hx.2 (by omega)⟩)

/-- **No Geometric Alternating Block Partition for ANY Real Ratio `r > 4`:**
For every real `r > 4`, setting `a m = ⌊r^m⌋₊`, NEITHER half of the alternating
block partition is 3-permutable. -/
theorem no_geometric_block_partition_gt_four {r : ℝ} (hr : 4 < r) :
    let a : ℕ → ℕ := fun m ↦ ⌊r ^ m⌋₊
    ¬Permutable (alternatingBlocksEven a) ∧ ¬Permutable (alternatingBlocksOdd a) := by
  have hr_pos : 0 < r := by linarith
  have h1 : 1 < r := by linarith
  have hpow_unbdd : ∀ B : ℕ, ∃ K : ℕ, ∀ m : ℕ, K ≤ m → B ≤ ⌊r ^ m⌋₊ := by
    intro B
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / ((B : ℝ) + 1) by positivity)
      (inv_lt_one_of_one_lt₀ h1)
    refine ⟨K, fun m hm ↦ ?_⟩
    have hle_pow : r ^ K ≤ r ^ m := pow_le_pow_right₀ (le_of_lt h1) hm
    have hgt : (B : ℝ) < r ^ K := by
      have hpos_rK : 0 < r ^ K := pow_pos hr_pos K
      rw [inv_pow] at hK
      have h2 : (r ^ K)⁻¹ * (r ^ K) < (1 / ((B : ℝ) + 1)) * (r ^ K) :=
        mul_lt_mul_of_pos_right hK hpos_rK
      rw [inv_mul_cancel₀ (ne_of_gt hpos_rK)] at h2
      have h3 : (B : ℝ) + 1 < r ^ K := by
        have := (one_div_mul_eq_div ((B : ℝ) + 1) (r ^ K))
        rw [this] at h2
        exact (one_lt_div (by positivity)).mp h2
      linarith
    exact Nat.le_floor (le_of_lt (lt_of_lt_of_le hgt hle_pow))
  apply no_superexponential_alternating_partition hpow_unbdd
  intro C
  have hdiff : 0 < r - 4 := sub_pos.mpr hr
  obtain ⟨B, hB⟩ := exists_nat_gt (((C : ℝ) + 2) / (r - 4))
  obtain ⟨K, hK⟩ := hpow_unbdd B
  refine ⟨K, fun m hm ↦ ?_⟩
  have hBm : B ≤ ⌊r ^ m⌋₊ := hK m hm
  have hfl : (⌊r ^ m⌋₊ : ℝ) ≤ r ^ m := Nat.floor_le (by positivity)
  have hnext : r ^ (m + 1) = r * r ^ m := by rw [pow_succ']
  have hstep : ((4 * ⌊r ^ m⌋₊ + C + 1 : ℕ) : ℝ) ≤ r ^ (m + 1) - 1 := by
    have hB_lt : ((C : ℝ) + 2) / (r - 4) < (⌊r ^ m⌋₊ : ℝ) :=
      lt_of_lt_of_le hB (Nat.cast_le.mpr hBm)
    have hmul : (C : ℝ) + 2 < (r - 4) * (⌊r ^ m⌋₊ : ℝ) := by
      have := (div_lt_iff₀ hdiff).mp hB_lt; linarith
    have hrm : 4 * (⌊r ^ m⌋₊ : ℝ) + (C : ℝ) + 2 < r * (⌊r ^ m⌋₊ : ℝ) := by linarith
    have hrm2 : r * (⌊r ^ m⌋₊ : ℝ) ≤ r * r ^ m := mul_le_mul_of_nonneg_left hfl (le_of_lt hr_pos)
    push_cast; linarith
  have hle_fl : 4 * ⌊r ^ m⌋₊ + C + 1 ≤ ⌊r ^ (m + 1)⌋₊ := Nat.le_floor (by linarith)
  exact hle_fl

/-- Corollary for integer bases `b ≥ 5`: alternating `b`-adic block partition fails. -/
theorem no_int_geometric_block_partition_ge_five {b : ℕ} (hb : 5 ≤ b) :
    ¬Permutable (alternatingBlocksEven (fun m ↦ b ^ m)) ∧
    ¬Permutable (alternatingBlocksOdd (fun m ↦ b ^ m)) := by
  have heq : (fun m : ℕ ↦ ⌊((b : ℝ) ^ m)⌋₊) = (fun m : ℕ ↦ b ^ m) := by
    ext m; rw [show (b : ℝ) ^ m = ((b ^ m : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  have hr : (4 : ℝ) < (b : ℝ) := by exact_mod_cast (show 4 < b by omega)
  simpa [heq] using no_geometric_block_partition_gt_four hr

end Erdos197
