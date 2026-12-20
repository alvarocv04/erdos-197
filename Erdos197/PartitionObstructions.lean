/-
Obstructions for structured 2-partitions of `ℕ`:
1. Discrepancy / Banach-density bound (`permutable_density_le_complement_banach`)
2. Beatty / Sturmian partitions (all `α > 1` fail!)
3. Thue–Morse partition (both halves fail!)
4. Rudin–Shapiro color-0 (fails!)
-/
import Erdos197.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith

namespace Erdos197

/-- **Asymptotic / Banach-density reflection inequality.**
If `S` is permutable, has upper density at least `α` (up to an additive constant `C₁`),
and its complement `Sᶜ` has upper Banach density at most `β` (up to `C₂`), then `α ≤ β`. -/
theorem permutable_density_le_complement_banach {S : Set ℕ} [DecidablePred (· ∈ S)]
    (hS : Permutable S)
    {α β C₁ C₂ : ℝ}
    (hupper : ∀ L₀ : ℕ, ∃ L : ℕ, L₀ ≤ L ∧
      α * (L : ℝ) - C₁ ≤ (((Finset.range L).filter (· ∈ S)).card : ℝ))
    (hbanach : ∀ a L : ℕ,
      (((Finset.Ico a (a + L)).filter (· ∉ S)).card : ℝ) ≤ β * (L : ℝ) + C₂) :
    α ≤ β := by
  classical
  obtain ⟨f, hf⟩ := hS
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < α - β := sub_pos.mpr hlt
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((C₁ + C₂) / (α - β))
  obtain ⟨L, hL_ge, hcard_S⟩ := hupper L₀
  -- Place every element of `S ∩ [0, L)` before time `T`.
  let pref : Finset ℕ := (Finset.range L).filter (· ∈ S)
  let T : ℕ := pref.sup (fun x ↦ if hx : x ∈ S then f.symm ⟨x, hx⟩ else 0)
  obtain ⟨t, ht_gt, hM_ge, hrec⟩ := exists_record_max_after f T L
  let M : ℕ := (f t : ℕ)
  -- The reflection `x ↦ 2 * M - x` maps `pref` injectively into `[2M - L + 1, 2M + 1) ∩ Sᶜ`.
  have hmaps : ∀ x ∈ pref, 2 * M - x ∈ (Finset.Ico (2 * M - L + 1) (2 * M + 1)).filter (· ∉ S) := by
    intro x hx
    have hx_lt : x < L := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).2
    have hpos_x : f.symm ⟨x, hxS⟩ < t := by
      have h1 : f.symm ⟨x, hxS⟩ ≤ T := by
        have hle := Finset.le_sup (f := fun y ↦ if hy : y ∈ S then f.symm ⟨y, hy⟩ else 0) hx
        simpa [hxS] using hle
      exact lt_of_le_of_lt h1 ht_gt
    have href : 2 * M - x ∉ S := by
      have h := record_max_reflection hf hrec hpos_x
      simpa [M] using h
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, href⟩
  have hinj : Set.InjOn (fun x ↦ 2 * M - x) (pref : Set ℕ) := by
    intro x hx y hy hxy
    have hx_lt : x < L := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hy_lt : y < L := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    dsimp only at hxy
    omega
  have hcard_le : pref.card ≤ ((Finset.Ico (2 * M - L + 1) (2 * M + 1)).filter (· ∉ S)).card :=
    Finset.card_le_card_of_injOn (fun x ↦ 2 * M - x) hmaps hinj
  have hL_eq : (2 * M - L + 1) + L = 2 * M + 1 := by omega
  have hban := hbanach (2 * M - L + 1) L
  rw [hL_eq] at hban
  have hcard_leR : (pref.card : ℝ) ≤ (((Finset.Ico (2 * M - L + 1) (2 * M + 1)).filter (· ∉ S)).card : ℝ) :=
    Nat.cast_le.mpr hcard_le
  have hmain : (α - β) * (L : ℝ) ≤ C₁ + C₂ := by linarith
  have hcontra : C₁ + C₂ < (α - β) * (L : ℝ) := by
    have h1 : (C₁ + C₂) / (α - β) < (L₀ : ℝ) := hL₀
    have h2 : (L₀ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL_ge
    have h3 : (C₁ + C₂) / (α - β) < (L : ℝ) := lt_of_lt_of_le h1 h2
    exact (div_lt_iff₀ hdiff).mp h3 |>.trans_eq (mul_comm _ _)
  linarith

/-- Homogeneous Beatty sequence `B(α) = { ⌊α · (n + 1)⌋ | n ∈ ℕ }`. -/
def beattySet (α : ℝ) : Set ℕ :=
  {m : ℕ | ∃ n : ℕ, m = ⌊α * ((n : ℝ) + 1)⌋₊}

/-- Discrepancy bound for any Beatty set with `α > 1`: every interval `[a, a + L)`
contains between `L / α - 3` and `L / α + 3` elements of `beattySet α`. -/
lemma beattySet_card_Ico_bounds {α : ℝ} [DecidablePred (· ∈ beattySet α)]
    (hα : 1 < α) (a L : ℕ) :
    (L : ℝ) / α - 3 ≤ (((Finset.Ico a (a + L)).filter (· ∈ beattySet α)).card : ℝ) ∧
    (((Finset.Ico a (a + L)).filter (· ∈ beattySet α)).card : ℝ) ≤ (L : ℝ) / α + 3 := by
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  let b : ℕ → ℕ := fun n ↦ ⌊α * ((n : ℝ) + 1)⌋₊
  have hb_strict : StrictMono b := by
    intro i j hij
    have h1 : ((i : ℝ) + 1) + 1 ≤ (j : ℝ) + 1 := by
      have : i + 1 ≤ j := Nat.succ_le_of_lt hij
      exact_mod_cast Nat.succ_le_succ this
    have h2 : α * ((i : ℝ) + 1) + 1 < α * ((j : ℝ) + 1) := by nlinarith
    have h3 : (b i : ℝ) ≤ α * ((i : ℝ) + 1) := Nat.floor_le (by positivity)
    have h4 : α * ((j : ℝ) + 1) - 1 < (b j : ℝ) := by
      have := Nat.lt_floor_add_one (α * ((j : ℝ) + 1)); linarith
    have h5 : (b i : ℝ) < (b j : ℝ) := by linarith
    exact_mod_cast h5
  have hmem_iff : ∀ m : ℕ, m ∈ (Finset.Ico a (a + L)).filter (· ∈ beattySet α) ↔
      ∃ n : ℕ, b n = m ∧ a ≤ b n ∧ b n < a + L := by
    intro m
    rw [Finset.mem_filter, Finset.mem_Ico]
    simp only [beattySet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ha, hL⟩, n, rfl⟩; exact ⟨n, rfl, ha, hL⟩
    · rintro ⟨n, rfl, ha, hL⟩; exact ⟨⟨ha, hL⟩, n, rfl⟩
  let S_idx : Finset ℕ := (Finset.range (a + L + 1)).filter (fun n ↦ a ≤ b n ∧ b n < a + L)
  have hcard_eq : ((Finset.Ico a (a + L)).filter (· ∈ beattySet α)).card = S_idx.card := by
    refine (Finset.card_bij (fun n _ ↦ b n) ?_ ?_ ?_).symm
    · intro n hn
      have h := (Finset.mem_filter.mp hn).2
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨h, n, rfl⟩
    · intro i _ j _ h; exact hb_strict.injective h
    · intro m hm
      obtain ⟨n, rfl, ha, hL⟩ := (hmem_iff m).mp hm
      have hn_le : n < a + L + 1 := by
        have h1 : (n : ℝ) ≤ α * ((n : ℝ) + 1) - 1 := by nlinarith
        have h2 : α * ((n : ℝ) + 1) - 1 < (b n : ℝ) := by
          have := Nat.lt_floor_add_one (α * ((n : ℝ) + 1)); linarith
        have h3 : n < b n := by exact_mod_cast (lt_of_le_of_lt h1 h2)
        omega
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_le, ha, hL⟩, rfl⟩
  rw [hcard_eq]
  -- Exact interval sandwich for `S_idx` with 1-element cushion on each side.
  let lo_in : ℕ := ⌈(a : ℝ) / α⌉₊
  let hi_in : ℕ := ⌊((a + L : ℕ) : ℝ) / α⌋₊ - 1
  let lo_out : ℕ := ⌊(a : ℝ) / α⌋₊ - 1
  let hi_out : ℕ := ⌈((a + L : ℕ) : ℝ) / α⌉₊
  have hsub_in : Finset.Ico lo_in hi_in ⊆ S_idx := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have h1 : (a : ℝ) / α ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn1)
    have h1' : (a : ℝ) ≤ α * (n : ℝ) := ((div_le_iff₀ hα_pos).mp h1).trans_eq (mul_comm _ _)
    have hba : a ≤ b n := Nat.le_floor (by linarith)
    have h2n : n + 2 ≤ ⌊((a + L : ℕ) : ℝ) / α⌋₊ := by omega
    have h2 : (n : ℝ) + 2 ≤ ((a + L : ℕ) : ℝ) / α :=
      le_trans (by exact_mod_cast h2n) (Nat.floor_le (by positivity))
    have h2' : α * ((n : ℝ) + 1) < ((a + L : ℕ) : ℝ) := by
      have hm : ((n : ℝ) + 2) * α ≤ ((a + L : ℕ) : ℝ) := (le_div_iff₀ hα_pos).mp h2
      nlinarith
    have hbL : b n < a + L := by
      have hfl : (b n : ℝ) ≤ α * ((n : ℝ) + 1) := Nat.floor_le (by positivity)
      exact_mod_cast (lt_of_le_of_lt hfl h2')
    have hnr : n < a + L + 1 := by
      have h1r : (n : ℝ) ≤ α * ((n : ℝ) + 1) - 1 := by nlinarith
      have hfl : α * ((n : ℝ) + 1) - 1 < (b n : ℝ) := by
        have := Nat.lt_floor_add_one (α * ((n : ℝ) + 1)); linarith
      have : n < b n := by exact_mod_cast (lt_of_le_of_lt h1r hfl)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnr, hba, hbL⟩
  have hsub_out : S_idx ⊆ Finset.Ico lo_out hi_out := by
    intro n hn
    obtain ⟨hba, hbL⟩ := (Finset.mem_filter.mp hn).2
    have h1 : (a : ℝ) ≤ α * ((n : ℝ) + 1) := by
      have hfl : (b n : ℝ) ≤ α * ((n : ℝ) + 1) := Nat.floor_le (by positivity)
      exact le_trans (by exact_mod_cast hba) hfl
    have h1' : (a : ℝ) / α ≤ (n : ℝ) + 1 := (div_le_iff₀ hα_pos).mpr (by linarith)
    have hlo_n : lo_out ≤ n := by
      have hfl : (⌊(a : ℝ) / α⌋₊ : ℝ) ≤ (a : ℝ) / α := Nat.floor_le (by positivity)
      have hnat : ⌊(a : ℝ) / α⌋₊ ≤ n + 1 := by exact_mod_cast (le_trans hfl h1')
      dsimp [lo_out]; omega
    have h2 : α * ((n : ℝ) + 1) < ((a + L : ℕ) : ℝ) + 1 := by
      have hfl := Nat.lt_floor_add_one (α * ((n : ℝ) + 1))
      have hlt : (b n : ℝ) + 1 ≤ ((a + L : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hbL)
      linarith
    have h2' : (n : ℝ) < ((a + L : ℕ) : ℝ) / α := by
      have hm : α * (n : ℝ) < ((a + L : ℕ) : ℝ) := by nlinarith
      exact (lt_div_iff₀ hα_pos).mpr (by linarith)
    have hhi_n : n < hi_out := by
      have hcl : ((a + L : ℕ) : ℝ) / α ≤ (hi_out : ℝ) := Nat.le_ceil _
      exact_mod_cast (lt_of_lt_of_le h2' hcl)
    exact Finset.mem_Ico.mpr ⟨hlo_n, hhi_n⟩
  have hdiv_diff : ((a + L : ℕ) : ℝ) / α - (a : ℝ) / α = (L : ℝ) / α := by
    push_cast; ring
  constructor
  · have hc : hi_in - lo_in ≤ S_idx.card := by
      have := Finset.card_le_card hsub_in; rwa [Nat.card_Ico] at this
    have hcR : ((hi_in : ℝ) - (lo_in : ℝ)) ≤ (S_idx.card : ℝ) := by
      by_cases hle : lo_in ≤ hi_in
      · have : ((hi_in - lo_in : ℕ) : ℝ) = (hi_in : ℝ) - (lo_in : ℝ) := Nat.cast_sub hle
        rw [← this]; exact Nat.cast_le.mpr hc
      · have : (hi_in : ℝ) - (lo_in : ℝ) ≤ 0 := by
          have : (hi_in : ℝ) < (lo_in : ℝ) := Nat.cast_lt.mpr (lt_of_not_ge hle)
          linarith
        exact le_trans this (Nat.cast_nonneg _)
    have hlo_ub : (lo_in : ℝ) < (a : ℝ) / α + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hhi_lb : ((a + L : ℕ) : ℝ) / α - 2 < (hi_in : ℝ) := by
      have hfl := Nat.lt_floor_add_one (((a + L : ℕ) : ℝ) / α)
      have hsub : (⌊((a + L : ℕ) : ℝ) / α⌋₊ : ℝ) - 1 ≤ (hi_in : ℝ) := by
        dsimp [hi_in]
        cases h : ⌊((a + L : ℕ) : ℝ) / α⌋₊ with
        | zero => simp
        | succ k => simp
      linarith
    linarith
  · have hc : S_idx.card ≤ hi_out - lo_out := by
      have := Finset.card_le_card hsub_out; rwa [Nat.card_Ico] at this
    have hle_lh : lo_out ≤ hi_out := by
      have h1 : (lo_out : ℝ) ≤ (a : ℝ) / α :=
        le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.floor_le (by positivity))
      have h2 : (a : ℝ) / α ≤ ((a + L : ℕ) : ℝ) / α := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hα_pos)
        exact_mod_cast (Nat.le_add_right a L)
      have h3 : ((a + L : ℕ) : ℝ) / α ≤ (hi_out : ℝ) := Nat.le_ceil _
      exact_mod_cast (le_trans (le_trans h1 h2) h3)
    have hcR : (S_idx.card : ℝ) ≤ (hi_out : ℝ) - (lo_out : ℝ) := by
      have : ((hi_out - lo_out : ℕ) : ℝ) = (hi_out : ℝ) - (lo_out : ℝ) := Nat.cast_sub hle_lh
      rw [← this]; exact Nat.cast_le.mpr hc
    have hhi_ub : (hi_out : ℝ) < ((a + L : ℕ) : ℝ) / α + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlo_lb : (a : ℝ) / α - 2 < (lo_out : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((a : ℝ) / α)
      have hsub : (⌊(a : ℝ) / α⌋₊ : ℝ) - 1 ≤ (lo_out : ℝ) := by
        dsimp [lo_out]
        cases h : ⌊(a : ℝ) / α⌋₊ with
        | zero => simp
        | succ k => simp
      linarith
    linarith

/-- For any irrational `α > 1`, the Beatty set `beattySet α` and its complement cannot
both be 3-permutable. -/
theorem no_irrational_beatty_partition {α : ℝ} (hα : 1 < α) (hirr : Irrational α) :
    ¬(Permutable (beattySet α) ∧ Permutable (beattySet α)ᶜ) := by
  rintro ⟨hA, hB⟩
  classical
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  -- Apply Banach-density bound to `beattySet α`.
  have h1 : 1 / α ≤ 1 - 1 / α := by
    refine permutable_density_le_complement_banach hA (C₁ := 3) (C₂ := 3) ?_ ?_
    · intro L₀
      refine ⟨L₀, le_rfl, ?_⟩
      have hb := (beattySet_card_Ico_bounds hα 0 L₀).1
      have hset : Finset.Ico 0 (0 + L₀) = Finset.range L₀ := by simp [Nat.Ico_zero_eq_range]
      rw [hset] at hb
      have : (L₀ : ℝ) / α = (1 / α) * (L₀ : ℝ) := by ring
      linarith
    · intro a L
      have hb := (beattySet_card_Ico_bounds hα a L).1
      have hpart :
          ((Finset.Ico a (a + L)).filter (· ∈ beattySet α)).card +
          ((Finset.Ico a (a + L)).filter (· ∉ beattySet α)).card =
          (Finset.Ico a (a + L)).card :=
        Finset.card_filter_add_card_filter_not (· ∈ beattySet α)
      have hlen : (Finset.Ico a (a + L)).card = L := by simp
      have hsumR :
          (((Finset.Ico a (a + L)).filter (· ∈ beattySet α)).card : ℝ) +
          (((Finset.Ico a (a + L)).filter (· ∉ beattySet α)).card : ℝ) = (L : ℝ) := by
        exact_mod_cast (hpart.trans hlen)
      have : (L : ℝ) / α = (1 / α) * (L : ℝ) := by ring
      linarith
  -- Apply Banach-density bound to `(beattySet α)ᶜ`.
  have h2 : 1 - 1 / α ≤ 1 / α := by
    refine permutable_density_le_complement_banach hB (C₁ := 3) (C₂ := 3) ?_ ?_
    · intro L₀
      refine ⟨L₀, le_rfl, ?_⟩
      have hb := (beattySet_card_Ico_bounds hα 0 L₀).2
      have hset : Finset.Ico 0 (0 + L₀) = Finset.range L₀ := by simp [Nat.Ico_zero_eq_range]
      rw [hset] at hb
      have hpart :
          ((Finset.range L₀).filter (· ∈ beattySet α)).card +
          ((Finset.range L₀).filter (· ∈ (beattySet α)ᶜ)).card =
          (Finset.range L₀).card := by
        simpa [Set.mem_compl_iff] using
          Finset.card_filter_add_card_filter_not (s := Finset.range L₀) (· ∈ beattySet α)
      have hsumR :
          (((Finset.range L₀).filter (· ∈ beattySet α)).card : ℝ) +
          (((Finset.range L₀).filter (· ∈ (beattySet α)ᶜ)).card : ℝ) = (L₀ : ℝ) := by
        exact_mod_cast (hpart.trans (Finset.card_range L₀))
      have : (L₀ : ℝ) / α = (1 / α) * (L₀ : ℝ) := by ring
      linarith
    · intro a L
      have hb := (beattySet_card_Ico_bounds hα a L).2
      have hEq : (Finset.Ico a (a + L)).filter (· ∉ (beattySet α)ᶜ) =
          (Finset.Ico a (a + L)).filter (· ∈ beattySet α) := by
        ext x; simp [Set.mem_compl_iff]
      rw [hEq]
      have : (L : ℝ) / α = (1 / α) * (L : ℝ) := by ring
      linarith
  have heq : 1 / α = 1 / 2 := by linarith
  have hα2 : α = 2 := by
    have : (1 : ℝ) * 2 = 1 * α := (div_eq_div_iff (ne_of_gt hα_pos) (by norm_num)).mp heq
    linarith
  subst hα2
  exact hirr ⟨2, by norm_num⟩

/-- No Beatty set with `α = 2` is permutable (it is the positive even numbers). -/
theorem not_permutable_beatty_two : ¬Permutable (beattySet 2) := by
  apply not_permutable_of_contains_infinite_AP (a := 2) (d := 2) (by omega)
  intro n
  refine ⟨n, ?_⟩
  have : (2 : ℝ) * ((n : ℝ) + 1) = ((2 + 2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [this, Nat.floor_natCast]

/-- Binary digit sum (popcount) helper. -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

lemma popcount_two_mul (m : ℕ) : popcount (2 * m) = popcount m := by
  cases m with
  | zero => simp [popcount]
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, popcount]
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hmod, hdiv, zero_add]

lemma popcount_two_mul_add_one (m : ℕ) : popcount (2 * m + 1) = 1 + popcount m := by
  rw [popcount]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv]

/-- Even Thue–Morse set: `{n | popcount n % 2 = 0}`. -/
def thueMorseEven : Set ℕ := {n : ℕ | popcount n % 2 = 0}

/-- Odd Thue–Morse set: `{n | popcount n % 2 = 1}`. -/
def thueMorseOdd : Set ℕ := {n : ℕ | popcount n % 2 = 1}

theorem isCompl_thueMorse : IsCompl thueMorseEven thueMorseOdd := by
  constructor
  · rw [Set.disjoint_left]
    intro n h1 h2
    simp only [thueMorseEven, thueMorseOdd, Set.mem_ofPred_eq] at h1 h2
    omega
  · rw [codisjoint_iff_le_sup]
    intro n _
    change popcount n % 2 = 0 ∨ popcount n % 2 = 1
    omega

/-- The even Thue–Morse set is not 3-permutable (3-line proof via doubling closure!). -/
theorem not_permutable_thueMorse_even : ¬Permutable thueMorseEven := by
  apply not_permutable_of_doubling_closed
  · simp [thueMorseEven, popcount]
  · intro m hm
    simp only [thueMorseEven, Set.mem_ofPred_eq] at hm ⊢
    rw [popcount_two_mul]; exact hm

/-- The odd Thue–Morse set is not 3-permutable (2-line proof via `{1, 2} ⊆ B`!). -/
theorem not_permutable_thueMorse_odd : ¬Permutable thueMorseOdd := by
  rintro ⟨f, hf⟩
  have h1 : (1 : ℕ) ∈ thueMorseOdd := by change popcount 1 % 2 = 1; decide +kernel
  have h2 : (2 : ℕ) ∈ thueMorseOdd := by change popcount 2 % 2 = 1; decide +kernel
  let T : ℕ := max (f.symm ⟨1, h1⟩) (f.symm ⟨2, h2⟩)
  obtain ⟨t, ht_gt, hM_ge, hrec⟩ := exists_record_max_after f T 3
  have hs1 : f.symm ⟨1, h1⟩ < t := lt_of_le_of_lt (le_max_left _ _) ht_gt
  have hs2 : f.symm ⟨2, h2⟩ < t := lt_of_le_of_lt (le_max_right _ _) ht_gt
  have href1 : 2 * (f t : ℕ) - 1 ∉ thueMorseOdd := by
    simpa using record_max_reflection hf hrec hs1
  have href2 : 2 * (f t : ℕ) - 2 ∉ thueMorseOdd := by
    simpa using record_max_reflection hf hrec hs2
  let k : ℕ := (f t : ℕ) - 1
  have heq2 : 2 * (f t : ℕ) - 2 = 2 * k := by omega
  have heq1 : 2 * (f t : ℕ) - 1 = 2 * k + 1 := by omega
  rw [heq2] at href2
  rw [heq1] at href1
  simp only [thueMorseOdd, Set.mem_ofPred_eq] at href1 href2
  rw [popcount_two_mul] at href2
  rw [popcount_two_mul_add_one] at href1
  omega

/-- Neither part of the Thue–Morse partition is 3-permutable. -/
theorem no_thueMorse_partition :
    ¬(Permutable thueMorseEven ∨ Permutable thueMorseOdd) := by
  rintro (h | h)
  · exact not_permutable_thueMorse_even h
  · exact not_permutable_thueMorse_odd h

/-- Number of overlapping `"11"` pairs in the binary expansion of `n`. -/
def rudinShapiroCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (if (n + 1) % 4 = 3 then 1 else 0) + rudinShapiroCount ((n + 1) / 2)

lemma rudinShapiroCount_two_mul (m : ℕ) : rudinShapiroCount (2 * m) = rudinShapiroCount m := by
  cases m with
  | zero => simp [rudinShapiroCount]
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, rudinShapiroCount]
    have hmod : (2 * k + 1 + 1) % 4 ≠ 3 := by omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    simp [hmod, hdiv]

/-- Even Rudin–Shapiro set: `{n | rudinShapiroCount n % 2 = 0}`. -/
def rudinShapiroEven : Set ℕ := {n : ℕ | rudinShapiroCount n % 2 = 0}

/-- The even Rudin–Shapiro set is not 3-permutable. -/
theorem not_permutable_rudinShapiro_even : ¬Permutable rudinShapiroEven := by
  apply not_permutable_of_doubling_closed
  · simp [rudinShapiroEven, rudinShapiroCount]
  · intro m hm
    simp only [rudinShapiroEven, Set.mem_ofPred_eq] at hm ⊢
    rw [rudinShapiroCount_two_mul]; exact hm

end Erdos197
