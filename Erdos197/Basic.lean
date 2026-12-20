/-
Core reflection, record-maximum, restriction, affine invariance, and basic
obstruction lemmas for monotone-3-AP-free ω-permutations.
-/
import Erdos197.Statement
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos197

/-- For an injective sequence `g : ℕ → ℕ`, avoiding monotone 3-term arithmetic
progressions is equivalent to having no `i < j < k` with `g i + g k = 2 * g j`. -/
theorem hasMonotoneAP_three_iff_of_injective {g : ℕ → ℕ} (hg : Function.Injective g) :
    HasMonotoneAP g 3 ↔ ∃ i j k : ℕ, i < j ∧ j < k ∧ g i + g k = 2 * g j := by
  constructor
  · rintro ⟨l, ⟨a, d, hAP⟩, hpw⟩
    have hlen : l.length = 3 := by
      rcases hAP with h | h
      · have h1 := congrArg List.length h; simpa using h1
      · have h1 := congrArg List.length h; simpa using h1
    match l, hlen with
    | [i, j, k], _ =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
      refine ⟨i, j, k, hpw.1.1, hpw.2.1, ?_⟩
      rcases hAP with h | h
      · simp only [List.map_cons, List.map_nil, List.range_succ, List.range_zero,
          List.nil_append, List.cons_append, List.cons.injEq,
          and_true, nsmul_eq_mul, Nat.cast_id] at h
        obtain ⟨hi, hj, hk⟩ := h
        omega
      · simp only [List.map_cons, List.map_nil, List.range_succ, List.range_zero,
          List.nil_append, List.cons_append, List.reverse_cons,
          List.reverse_nil, List.cons.injEq, and_true, nsmul_eq_mul, Nat.cast_id] at h
        obtain ⟨hi, hj, hk⟩ := h
        omega
  · rintro ⟨i, j, k, hij, hjk, hsum⟩
    have hik : i < k := lt_trans hij hjk
    have hne : g i ≠ g k := fun h ↦ absurd (hg h) (ne_of_lt hik)
    refine ⟨[i, j, k], ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨g i, g j - g i, Or.inl ?_⟩
        simp only [List.map_cons, List.map_nil, List.range_succ, List.range_zero,
          List.nil_append, List.cons_append, List.cons.injEq,
          and_true, nsmul_eq_mul, Nat.cast_id]
        omega
      · refine ⟨g k, g j - g k, Or.inr ?_⟩
        simp only [List.map_cons, List.map_nil, List.range_succ, List.range_zero,
          List.nil_append, List.cons_append, List.reverse_cons,
          List.reverse_nil, List.cons.injEq, and_true, nsmul_eq_mul, Nat.cast_id]
        omega
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨hij, hik⟩, hjk, fun _ h ↦ h.elim⟩

/-- Symmetric characterization of `¬HasMonotoneAP (Subtype.val ∘ f) 3` as an order rule
on positions `f.symm : S → ℕ`. -/
theorem not_hasMonotoneAP_three_order_rule {S : Set ℕ} {f : ℕ ≃ S}
    (hf : ¬HasMonotoneAP (Subtype.val ∘ f) 3) :
    ∀ a b c : S, (a : ℕ) + (c : ℕ) = 2 * (b : ℕ) → a ≠ c →
      (f.symm a < f.symm b → f.symm c < f.symm b) ∧
      (f.symm b < f.symm a → f.symm b < f.symm c) := by
  have hinj : Function.Injective (Subtype.val ∘ f) := Subtype.val_injective.comp f.injective
  have hno : ∀ i j k : ℕ, i < j → j < k → (f i : ℕ) + (f k : ℕ) ≠ 2 * (f j : ℕ) := by
    intro i j k hij hjk hsum
    exact hf ((hasMonotoneAP_three_iff_of_injective hinj).mpr ⟨i, j, k, hij, hjk, hsum⟩)
  intro a b c hsum hne
  have hbc : b ≠ c := by
    intro h; subst h; apply hne; apply Subtype.ext; omega
  have hcb_ne : f.symm c ≠ f.symm b := fun h ↦ hbc (f.symm.injective h).symm
  constructor
  · intro hab
    by_contra h
    have hbc_lt : f.symm b < f.symm c := lt_of_le_of_ne (le_of_not_gt h) hcb_ne.symm
    exact hno (f.symm a) (f.symm b) (f.symm c) hab hbc_lt (by simpa using hsum)
  · intro hba
    by_contra h
    have hcb_lt : f.symm c < f.symm b := lt_of_le_of_ne (le_of_not_gt h) hcb_ne
    exact hno (f.symm c) (f.symm b) (f.symm a) hcb_lt hba (by simpa [add_comm] using hsum)

/-- Any permutable subset of `ℕ` is infinite. -/
theorem permutable_infinite {S : Set ℕ} (hS : Permutable S) : S.Infinite := by
  obtain ⟨f, _⟩ := hS
  exact Set.infinite_coe_iff.mp (Infinite.of_injective f f.injective)

/-- Record-maximum reflection law: whenever `t` is a strict record maximum of an
admissible ω-permutation `f : ℕ ≃ S`, for every earlier index `s < t`,
the reflection `2 * f t - f s` cannot lie in `S`. -/
theorem record_max_reflection {S : Set ℕ} {f : ℕ ≃ S}
    (hf : ¬HasMonotoneAP (Subtype.val ∘ f) 3)
    {t : ℕ} (ht : ∀ s < t, (f s : ℕ) < (f t : ℕ))
    {s : ℕ} (hs : s < t) :
    2 * (f t : ℕ) - (f s : ℕ) ∉ S := by
  intro hz
  have hst : (f s : ℕ) < (f t : ℕ) := ht s hs
  have hz_gt : (f t : ℕ) < 2 * (f t : ℕ) - (f s : ℕ) := by omega
  let z : S := ⟨2 * (f t : ℕ) - (f s : ℕ), hz⟩
  have hz_pos : t < f.symm z := by
    by_contra hle
    have hle' : f.symm z ≤ t := le_of_not_gt hle
    rcases lt_or_eq_of_le hle' with hlt | heq
    · have := ht (f.symm z) hlt
      simp only [Equiv.apply_symm_apply] at this
      exact absurd hz_gt (not_lt.mpr (le_of_lt this))
    · have : (f (f.symm z) : ℕ) = (f t : ℕ) := by rw [heq]
      simp only [Equiv.apply_symm_apply] at this
      change 2 * (f t : ℕ) - (f s : ℕ) = (f t : ℕ) at this
      omega
  have hsum : (f s : ℕ) + (z : ℕ) = 2 * (f t : ℕ) := by
    dsimp [z]; omega
  have hne : f s ≠ z := by
    intro h
    have : (f s : ℕ) = (z : ℕ) := congrArg Subtype.val h
    omega
  have hrule := (not_hasMonotoneAP_three_order_rule hf (f s) (f t) z hsum hne).1
  have hlt1 : f.symm (f s) < f.symm (f t) := by simpa using hs
  have hlt2 : f.symm z < f.symm (f t) := hrule hlt1
  simp only [Equiv.symm_apply_apply] at hlt2
  exact absurd hz_pos (not_lt.mpr (le_of_lt hlt2))

/-- After any finite index `T` and any bound `B`, an admissible permutation (indeed,
any bijection `ℕ ≃ S`) hits a strict record maximum `t > T` with `f t ≥ B`. -/
theorem exists_record_max_after {S : Set ℕ} (f : ℕ ≃ S) (T B : ℕ) :
    ∃ t : ℕ, T < t ∧ B ≤ (f t : ℕ) ∧ ∀ s < t, (f s : ℕ) < (f t : ℕ) := by
  classical
  let M : ℕ := max B ((Finset.range (T + 1)).sup (fun s ↦ (f s : ℕ)))
  have hinf : S.Infinite := Set.infinite_coe_iff.mp (Infinite.of_injective f f.injective)
  have hex : ∃ n : ℕ, M < (f n : ℕ) := by
    obtain ⟨x, hxS, hxgt⟩ := hinf.exists_gt M
    exact ⟨f.symm ⟨x, hxS⟩, by simpa using hxgt⟩
  let t : ℕ := Nat.find hex
  have ht_gt : M < (f t : ℕ) := Nat.find_spec hex
  have ht_min : ∀ s < t, (f s : ℕ) ≤ M := fun s hs ↦
    le_of_not_gt (Nat.find_min hex hs)
  refine ⟨t, ?_, ?_, ?_⟩
  · by_contra hle
    have hmem : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
    have h1 : (f t : ℕ) ≤ (Finset.range (T + 1)).sup (fun s ↦ (f s : ℕ)) :=
      Finset.le_sup (f := fun s ↦ (f s : ℕ)) hmem
    have h2 : (Finset.range (T + 1)).sup (fun s ↦ (f s : ℕ)) ≤ M := le_max_right _ _
    omega
  · exact le_trans (le_max_left _ _) (le_of_lt ht_gt)
  · intro s hs
    exact lt_of_le_of_lt (ht_min s hs) ht_gt

/-- Forced guard precedence: for any finite guard set `F ⊆ S` in an admissible
permutation `f : ℕ ≃ S`, there exists a threshold `N₀` such that every `x ∈ S` with
`x ≥ N₀` comes after every `g ∈ F`, and moreover `2 * x - g` precedes `x` whenever
`2 * x - g ∈ S`. -/
theorem forced_guard_precedence {S : Set ℕ} {f : ℕ ≃ S}
    (hf : ¬HasMonotoneAP (Subtype.val ∘ f) 3) (F : Finset S) :
    ∃ N₀ : ℕ, ∀ x : S, N₀ ≤ (x : ℕ) → ∀ g ∈ F,
      f.symm g < f.symm x ∧
      (∀ hz : 2 * (x : ℕ) - (g : ℕ) ∈ S,
        f.symm ⟨2 * (x : ℕ) - (g : ℕ), hz⟩ < f.symm x) := by
  classical
  let T : ℕ := F.sup (fun g ↦ f.symm g)
  let N₀ : ℕ := 1 + max (F.sup (fun g ↦ (g : ℕ)))
    ((Finset.range (T + 1)).sup (fun s ↦ (f s : ℕ)))
  refine ⟨N₀, fun x hx g hg ↦ ?_⟩
  have hg_le : (g : ℕ) ≤ F.sup (fun h : S ↦ (h : ℕ)) := Finset.le_sup (f := fun h : S ↦ (h : ℕ)) hg
  have hg_lt_x : (g : ℕ) < (x : ℕ) := by omega
  have hpos_g : f.symm g ≤ T := Finset.le_sup (f := fun g ↦ f.symm g) hg
  have hpos_x : T < f.symm x := by
    by_contra hle
    have hmem : f.symm x ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
    have h1 : (f (f.symm x) : ℕ) ≤ (Finset.range (T + 1)).sup (fun s ↦ (f s : ℕ)) :=
      Finset.le_sup (f := fun s ↦ (f s : ℕ)) hmem
    simp only [Equiv.apply_symm_apply] at h1
    omega
  have hgx : f.symm g < f.symm x := lt_of_le_of_lt hpos_g hpos_x
  refine ⟨hgx, fun hz ↦ ?_⟩
  let z : S := ⟨2 * (x : ℕ) - (g : ℕ), hz⟩
  have hsum : (g : ℕ) + (z : ℕ) = 2 * (x : ℕ) := by dsimp [z]; omega
  have hne : g ≠ z := by
    intro h
    have : (g : ℕ) = (z : ℕ) := congrArg Subtype.val h
    omega
  exact (not_hasMonotoneAP_three_order_rule hf g x z hsum hne).1 hgx

/-- Any infinite subset of a permutable set is permutable (by induced order). -/
theorem permutable_subset_infinite {S T : Set ℕ} (hS : Permutable S)
    (hTS : T ⊆ S) (hinf : T.Infinite) : Permutable T := by
  obtain ⟨f, hf⟩ := hS
  let U : Set ℕ := {n : ℕ | (f n : ℕ) ∈ T}
  have hU_inf : U.Infinite := by
    let incl : T → ℕ := fun x ↦ f.symm ⟨x.1, hTS x.2⟩
    have hinj : Function.Injective incl := by
      intro x y h
      have h1 : (f (incl x) : ℕ) = (f (incl y) : ℕ) := congrArg (fun n ↦ (f n : ℕ)) h
      simp only [incl, Equiv.apply_symm_apply] at h1
      exact Subtype.ext h1
    have hsub : Set.range incl ⊆ U := by
      rintro _ ⟨x, rfl⟩
      simp [U, incl, x.2]
    have : Infinite T := Set.infinite_coe_iff.mpr hinf
    exact (Set.infinite_range_of_injective hinj).mono hsub
  have : Infinite U := Set.infinite_coe_iff.mpr hU_inf
  let e : ℕ ≃o U := Nat.Subtype.orderIsoOfNat U
  let g : ℕ → T := fun n ↦ ⟨(f (e n)).1, (e n).2⟩
  have hg_bij : Function.Bijective g := by
    constructor
    · intro i j hij
      have h1 : (f (e i) : ℕ) = (f (e j) : ℕ) := by
        simpa [g] using congrArg Subtype.val hij
      have h2 : e i = e j := Subtype.ext (f.injective (Subtype.ext h1))
      exact e.injective h2
    · intro y
      let m : ℕ := f.symm ⟨y.1, hTS y.2⟩
      have hm : m ∈ U := by simp [U, m, y.2]
      refine ⟨e.symm ⟨m, hm⟩, ?_⟩
      apply Subtype.ext
      simp [g, m]
  refine ⟨Equiv.ofBijective g hg_bij, ?_⟩
  intro hAP
  have hinj_g : Function.Injective (Subtype.val ∘ Equiv.ofBijective g hg_bij) :=
    Subtype.val_injective.comp (Equiv.ofBijective g hg_bij).injective
  obtain ⟨i, j, k, hij, hjk, hsum⟩ := (hasMonotoneAP_three_iff_of_injective hinj_g).mp hAP
  have hinj_f : Function.Injective (Subtype.val ∘ f) := Subtype.val_injective.comp f.injective
  have he_strict : StrictMono (fun n ↦ (e n : ℕ)) := fun _ _ h ↦ e.strictMono h
  exact hf ((hasMonotoneAP_three_iff_of_injective hinj_f).mpr
    ⟨(e i : ℕ), (e j : ℕ), (e k : ℕ), he_strict hij, he_strict hjk, hsum⟩)

/-- Permutability is preserved under positive affine maps `n ↦ a + d * n` (`d > 0`). -/
theorem permutable_affine_iff {S : Set ℕ} {a d : ℕ} (hd : 0 < d) :
    Permutable S ↔ Permutable ((fun n ↦ a + d * n) '' S) := by
  let φ : ℕ → ℕ := fun n ↦ a + d * n
  have hφ_inj : Function.Injective φ := fun x y h ↦ by
    dsimp [φ] at h
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  let eqvS : S ≃ (φ '' S) := Equiv.Set.image φ S hφ_inj
  have hiff : ∀ f : ℕ ≃ S,
      HasMonotoneAP (Subtype.val ∘ f) 3 ↔ HasMonotoneAP (Subtype.val ∘ (f.trans eqvS)) 3 := by
    intro f
    have hinj1 : Function.Injective (Subtype.val ∘ f) := Subtype.val_injective.comp f.injective
    have hinj2 : Function.Injective (Subtype.val ∘ (f.trans eqvS)) :=
      Subtype.val_injective.comp (f.trans eqvS).injective
    rw [hasMonotoneAP_three_iff_of_injective hinj1, hasMonotoneAP_three_iff_of_injective hinj2]
    constructor
    · rintro ⟨i, j, k, hij, hjk, hsum⟩
      refine ⟨i, j, k, hij, hjk, ?_⟩
      change (f i : ℕ) + (f k : ℕ) = 2 * (f j : ℕ) at hsum
      change (a + d * (f i : ℕ)) + (a + d * (f k : ℕ)) = 2 * (a + d * (f j : ℕ))
      calc (a + d * (f i : ℕ)) + (a + d * (f k : ℕ))
          = 2 * a + d * ((f i : ℕ) + (f k : ℕ)) := by ring
        _ = 2 * a + d * (2 * (f j : ℕ)) := by rw [hsum]
        _ = 2 * (a + d * (f j : ℕ)) := by ring
    · rintro ⟨i, j, k, hij, hjk, hsum⟩
      refine ⟨i, j, k, hij, hjk, ?_⟩
      change (a + d * (f i : ℕ)) + (a + d * (f k : ℕ)) = 2 * (a + d * (f j : ℕ)) at hsum
      change (f i : ℕ) + (f k : ℕ) = 2 * (f j : ℕ)
      have : 2 * a + d * ((f i : ℕ) + (f k : ℕ)) = 2 * a + d * (2 * (f j : ℕ)) := by
        calc 2 * a + d * ((f i : ℕ) + (f k : ℕ))
            = (a + d * (f i : ℕ)) + (a + d * (f k : ℕ)) := by ring
          _ = 2 * (a + d * (f j : ℕ)) := hsum
          _ = 2 * a + d * (2 * (f j : ℕ)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel this)
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.trans eqvS, fun h ↦ hf ((hiff f).mpr h)⟩
  · rintro ⟨g, hg⟩
    refine ⟨g.trans eqvS.symm, fun h ↦ hg ?_⟩
    have := (hiff (g.trans eqvS.symm)).mp h
    simpa [Equiv.trans_assoc] using this

/-- Davis–Entringer–Graham–Simmons (1977): `ℕ` itself is not 3-permutable. -/
theorem not_permutable_univ : ¬Permutable (Set.univ : Set ℕ) := by
  rintro ⟨f, hf⟩
  obtain ⟨t, ht0, _, hrec⟩ := exists_record_max_after f 0 0
  exact record_max_reflection hf hrec ht0 (Set.mem_univ _)

/-- No permutable subset of `ℕ` can contain an infinite arithmetic progression. -/
theorem not_permutable_of_contains_infinite_AP {S : Set ℕ} {a d : ℕ} (hd : 0 < d)
    (hAP : ∀ n : ℕ, a + d * n ∈ S) : ¬Permutable S := by
  intro hS
  let T : Set ℕ := (fun n ↦ a + d * n) '' Set.univ
  have hTS : T ⊆ S := by
    rintro _ ⟨n, _, rfl⟩
    exact hAP n
  have hinj : Function.Injective (fun n : ℕ ↦ a + d * n) := fun x y h ↦
    Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  have hT_inf : T.Infinite := by
    have := Set.infinite_range_of_injective hinj
    simpa [T, Set.image_univ] using this
  have hT_perm : Permutable T := permutable_subset_infinite hS hTS hT_inf
  exact not_permutable_univ ((permutable_affine_iff hd).mpr hT_perm)

/-- If `0 ∈ S` and `S` is closed under doubling (`m ∈ S → 2 * m ∈ S`),
then `S` is not 3-permutable. -/
theorem not_permutable_of_doubling_closed {S : Set ℕ}
    (h0 : 0 ∈ S) (hdouble : ∀ m ∈ S, 2 * m ∈ S) : ¬Permutable S := by
  rintro ⟨f, hf⟩
  let z0 : S := ⟨0, h0⟩
  let s0 : ℕ := f.symm z0
  obtain ⟨t, ht_gt, _, hrec⟩ := exists_record_max_after f s0 0
  have href := record_max_reflection hf hrec ht_gt
  have hval : (f s0 : ℕ) = 0 := by simp [s0, z0]
  rw [hval, Nat.sub_zero] at href
  exact href (hdouble (f t).1 (f t).2)

end Erdos197
