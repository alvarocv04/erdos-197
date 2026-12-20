/-
Classical positive baseline: Davis–Entringer–Graham–Simmons (1977) 3-set partition
of `ℕ` into three 3-permutable sets, via Fibonacci blocks grouped modulo 3.
-/
import Erdos197.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max

namespace Erdos197

/-- A list `L : List ℕ` avoids monotone 3-term arithmetic progressions (in index order). -/
def ListNo3AP (L : List ℕ) : Prop :=
  ∀ (i j k : ℕ) (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
    i < j → j < k → L[i] + L[k] ≠ 2 * L[j]

/-- Every finite set `s : Finset ℕ` admits a duplicate-free list ordering avoiding
monotone 3-term arithmetic progressions (parity-split recursion!). -/
theorem exists_finset_order_no_3AP (s : Finset ℕ) :
    ∃ L : List ℕ, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ s) ∧ ListNo3AP L := by
  classical
  -- Strong induction on `(s.card, s.sup id)` via nested induction.
  have hmain : ∀ B : ℕ, ∀ s : Finset ℕ, s.sup id ≤ B →
      ∃ L : List ℕ, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ s) ∧ ListNo3AP L := by
    intro B
    induction B using Nat.strong_induction_on with
    | _ B ih =>
      intro s hB
      by_cases hcard : s.card ≤ 1
      · refine ⟨s.toList, s.nodup_toList, fun x ↦ Finset.mem_toList, ?_⟩
        intro i j k hi hj hk hij hjk
        have hlen : s.toList.length = s.card := Finset.length_toList s
        omega
      · have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        let m : ℕ := s.min' hne
        let s' : Finset ℕ := s.image (· - m)
        have h0 : 0 ∈ s' := Finset.mem_image.mpr ⟨m, Finset.min'_mem s hne, Nat.sub_self m⟩
        have hsup_pos : 0 < s'.sup id := by
          by_contra hzero
          have hall0 : ∀ x ∈ s', x = 0 := fun x hx ↦ by
            have := Finset.le_sup (f := id) hx
            dsimp [id] at this; omega
          have hsub : s ⊆ {m} := by
            intro x hx
            have hx' : x - m ∈ s' := Finset.mem_image.mpr ⟨x, hx, rfl⟩
            have hxm : x - m = 0 := hall0 _ hx'
            have hmle : m ≤ x := Finset.min'_le s x hx
            exact Finset.mem_singleton.mpr (by omega)
          have := Finset.card_le_card hsub
          simp at this
          omega
        have hs'_le : s'.sup id ≤ B := by
          refine Finset.sup_le fun y hy ↦ ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact le_trans (Nat.sub_le x m) (le_trans (Finset.le_sup (f := id) hx) hB)
        let evens : Finset ℕ := (s'.filter (fun x ↦ x % 2 = 0)).image (· / 2)
        let odds : Finset ℕ := (s'.filter (fun x ↦ x % 2 = 1)).image (· / 2)
        have hev_lt : evens.sup id < B := by
          have h1 : evens.sup id ≤ s'.sup id / 2 := by
            refine Finset.sup_le fun y hy ↦ ?_
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            have hx' : x ∈ s' := (Finset.mem_filter.mp hx).1
            exact Nat.div_le_div_right (Finset.le_sup (f := id) hx')
          omega
        have hod_lt : odds.sup id < B := by
          have h1 : odds.sup id ≤ s'.sup id / 2 := by
            refine Finset.sup_le fun y hy ↦ ?_
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            have hx' : x ∈ s' := (Finset.mem_filter.mp hx).1
            exact Nat.div_le_div_right (Finset.le_sup (f := id) hx')
          omega
        obtain ⟨Le, hLe_nd, hLe_mem, hLe_ap⟩ := ih (evens.sup id) (lt_of_lt_of_le hev_lt le_rfl) evens le_rfl
        obtain ⟨Lo, hLo_nd, hLo_mem, hLo_ap⟩ := ih (odds.sup id) (lt_of_lt_of_le hod_lt le_rfl) odds le_rfl
        let L1 : List ℕ := Lo.map (fun y ↦ m + (2 * y + 1))
        let L2 : List ℕ := Le.map (fun y ↦ m + 2 * y)
        refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
        · -- Nodup
          have hnd1 : L1.Nodup := hLo_nd.map (fun x y h ↦ by omega)
          have hnd2 : L2.Nodup := hLe_nd.map (fun x y h ↦ by omega)
          refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
          intro x hx1 y hy2 hxy
          obtain ⟨y1, _, hy1⟩ := List.mem_map.mp hx1
          obtain ⟨y2, _, hy2⟩ := List.mem_map.mp hy2
          have : m + (2 * y1 + 1) = m + 2 * y2 := hy1.trans (hxy.trans hy2.symm)
          omega
        · -- Membership
          intro x
          simp only [List.mem_append, L1, L2, List.mem_map]
          constructor
          · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
            · have hy' : y ∈ odds := (hLo_mem y).mp hy
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy'
              have hz_s' : z ∈ s' := (Finset.mem_filter.mp hz).1
              have hz_mod : z % 2 = 1 := (Finset.mem_filter.mp hz).2
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz_s'
              have hwm : m ≤ w := Finset.min'_le s w hw
              convert hw using 1; omega
            · have hy' : y ∈ evens := (hLe_mem y).mp hy
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy'
              have hz_s' : z ∈ s' := (Finset.mem_filter.mp hz).1
              have hz_mod : z % 2 = 0 := (Finset.mem_filter.mp hz).2
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz_s'
              have hwm : m ≤ w := Finset.min'_le s w hw
              convert hw using 1; omega
          · intro hx
            have hxm : m ≤ x := Finset.min'_le s x hx
            have hx' : x - m ∈ s' := Finset.mem_image.mpr ⟨x, hx, rfl⟩
            by_cases hpar : (x - m) % 2 = 1
            · left
              refine ⟨(x - m) / 2, (hLo_mem _).mpr ?_, by omega⟩
              exact Finset.mem_image.mpr ⟨x - m, Finset.mem_filter.mpr ⟨hx', hpar⟩, rfl⟩
            · right
              have hpar0 : (x - m) % 2 = 0 := by omega
              refine ⟨(x - m) / 2, (hLe_mem _).mpr ?_, by omega⟩
              exact Finset.mem_image.mpr ⟨x - m, Finset.mem_filter.mpr ⟨hx', hpar0⟩, rfl⟩
        · -- No monotone 3-AP
          intro i j k hi hj hk hij hjk hsum
          simp only [List.length_append] at hi hj hk
          by_cases hkj : k < L1.length
          · have hi1 : i < L1.length := lt_trans hij (lt_trans hjk hkj)
            have hj1 : j < L1.length := lt_trans hjk hkj
            rw [List.getElem_append_left hi1, List.getElem_append_left hj1,
                List.getElem_append_left hkj] at hsum
            simp only [L1, List.length_map, List.getElem_map] at hi1 hj1 hkj hsum
            exact hLo_ap i j k hi1 hj1 hkj hij hjk (by omega)
          · by_cases hi1 : i < L1.length
            · have hk2 : k - L1.length < L2.length := by omega
              rw [List.getElem_append_left hi1, List.getElem_append_right (le_of_not_gt hkj)] at hsum
              by_cases hj1 : j < L1.length
              · rw [List.getElem_append_left hj1] at hsum
                simp only [L1, L2, List.getElem_map] at hsum
                omega
              · have hj2 : j - L1.length < L2.length := by omega
                rw [List.getElem_append_right (le_of_not_gt hj1)] at hsum
                simp only [L1, L2, List.getElem_map] at hsum
                omega
            · have hj1' : ¬(j < L1.length) := fun h ↦ hi1 (lt_trans hij h)
              have hj2 : j - L1.length < L2.length := by omega
              have hk2 : k - L1.length < L2.length := by omega
              have hi2 : i - L1.length < L2.length := by omega
              rw [List.getElem_append_right (le_of_not_gt hi1),
                  List.getElem_append_right (le_of_not_gt hj1'),
                  List.getElem_append_right (le_of_not_gt hkj)] at hsum
              simp only [L2, List.length_map, List.getElem_map] at hi2 hj2 hk2 hsum
              exact hLe_ap (i - L1.length) (j - L1.length) (k - L1.length) hi2 hj2 hk2
                (by omega) (by omega) (by omega)
  exact hmain (s.sup id) s le_rfl

/-- Fibonacci blocks partitioning `ℕ`:
`fibBlock 0 = {0}`, `fibBlock (m+1) = [F_{m+2}, F_{m+3})`. -/
def fibBlock : ℕ → Finset ℕ
  | 0 => {0}
  | m + 1 => Finset.Ico (Nat.fib (m + 2)) (Nat.fib (m + 3))

lemma fib_strictMono_from_two {m : ℕ} : Nat.fib (m + 2) < Nat.fib (m + 3) := by
  have h1 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have h2 : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  omega

lemma fibBlock_nonempty (m : ℕ) : (fibBlock m).Nonempty := by
  cases m with
  | zero => exact ⟨0, by simp [fibBlock]⟩
  | succ k =>
    exact ⟨Nat.fib (k + 2), Finset.mem_Ico.mpr ⟨le_rfl, fib_strictMono_from_two⟩⟩

lemma fibBlock_bounds {m x : ℕ} (hx : x ∈ fibBlock m) :
    (m = 0 → x = 0) ∧ (0 < m → Nat.fib (m + 1) ≤ x ∧ x < Nat.fib (m + 2)) := by
  cases m with
  | zero =>
    simp [fibBlock] at hx
    exact ⟨fun _ ↦ hx, fun h ↦ absurd h (by omega)⟩
  | succ k =>
    simp [fibBlock] at hx
    exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ hx⟩

lemma fibBlock_upper {m x : ℕ} (hx : x ∈ fibBlock m) : x < Nat.fib (m + 2) := by
  cases m with
  | zero =>
    simp [fibBlock] at hx; subst hx; decide
  | succ k =>
    exact (Finset.mem_Ico.mp hx).2

lemma fibBlock_mono_lt {i j x y : ℕ} (hij : i < j) (hx : x ∈ fibBlock i) (hy : y ∈ fibBlock j) :
    x < y := by
  have h1 : x < Nat.fib (i + 2) := fibBlock_upper hx
  have hjpos : 0 < j := by omega
  have h2 : Nat.fib (j + 1) ≤ y := ((fibBlock_bounds hy).2 hjpos).1
  have h3 : Nat.fib (i + 2) ≤ Nat.fib (j + 1) := Nat.fib_mono (by omega)
  omega

lemma fibBlock_disjoint {i j : ℕ} (hij : i ≠ j) : Disjoint (fibBlock i) (fibBlock j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact absurd (fibBlock_mono_lt hlt hxi hxj) (lt_irrefl x)
  · exact absurd (fibBlock_mono_lt hgt hxj hxi) (lt_irrefl x)

lemma fibBlock_cover (x : ℕ) : ∃ m : ℕ, x ∈ fibBlock m := by
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [fibBlock, hx0]⟩
  · have hex : ∃ n : ℕ, x < Nat.fib (n + 3) := by
      have hge : ∀ y : ℕ, y + 1 ≤ Nat.fib (y + 3) := by
        intro y
        induction y with
        | zero => decide
        | succ k ih =>
          have h1 : Nat.fib (k + 1 + 3) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
            have := @Nat.fib_add_two (k + 2)
            have he : k + 2 + 2 = k + 1 + 3 := by omega
            rw [he] at this
            exact this
          have h2 : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
          rw [h1]
          exact add_comm (Nat.fib (k + 2)) (Nat.fib (k + 3)) ▸ Nat.add_le_add ih h2
      exact ⟨x, by have := hge x; omega⟩
    let k : ℕ := Nat.find hex
    have hk_lt : x < Nat.fib (k + 3) := Nat.find_spec hex
    refine ⟨k + 1, Finset.mem_Ico.mpr ⟨?_, hk_lt⟩⟩
    cases hk : k with
    | zero =>
      simp only [zero_add, Nat.fib_two]; omega
    | succ r =>
      have := Nat.find_min hex (show r < k by omega)
      exact le_of_not_gt this

/-- Key gap lemma: within a single residue class modulo 3 of Fibonacci blocks,
no 3-term arithmetic progression can span more than one block. -/
lemma fibBlock_no_cross_AP {i j k x y z : ℕ}
    (_hij : i ≤ j) (hjk : j ≤ k) (hik : i < k)
    (hmod1 : i % 3 = j % 3) (hmod2 : j % 3 = k % 3)
    (hx : x ∈ fibBlock i) (hy : y ∈ fibBlock j) (hz : z ∈ fibBlock k) :
    x + z ≠ 2 * y := by
  by_cases hjlt : j < k
  · -- k ≥ j + 3: z ≥ F_{j+4} = 2 F_{j+2} + F_{j+1} > 2y
    have hkge : j + 3 ≤ k := by omega
    have hy_lt : y < Nat.fib (j + 2) := fibBlock_upper hy
    have hz_ge : Nat.fib (j + 4) ≤ z :=
      le_trans (Nat.fib_mono (by omega)) ((fibBlock_bounds hz).2 (by omega)).1
    have hfib : Nat.fib (j + 4) = 2 * Nat.fib (j + 2) + Nat.fib (j + 1) := by
      have e1 : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) := Nat.fib_add_two
      have e2 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
      omega
    omega
  · -- j = k and i + 3 ≤ j: x < F_{j-1}, y ≥ F_{j+1}, z < F_{j+2}
    have hjeq : j = k := le_antisymm hjk (le_of_not_gt hjlt)
    subst hjeq
    have hige : i + 3 ≤ j := by omega
    have hx_lt : x < Nat.fib (i + 2) := fibBlock_upper hx
    have hxi : x < Nat.fib (j - 1) := lt_of_lt_of_le hx_lt (Nat.fib_mono (by omega))
    have hy_ge : Nat.fib (j + 1) ≤ y := ((fibBlock_bounds hy).2 (by omega)).1
    have hz_lt : z < Nat.fib (j + 2) := fibBlock_upper hz
    have hfib : Nat.fib (j + 2) + Nat.fib (j - 1) = 2 * Nat.fib (j + 1) := by
      have e1 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
      have e2 : Nat.fib (j + 1) = Nat.fib (j - 1) + Nat.fib j := by
        have := @Nat.fib_add_two (j - 1)
        have hsub1 : j - 1 + 2 = j + 1 := by omega
        have hsub2 : j - 1 + 1 = j := by omega
        rw [hsub1, hsub2] at this
        exact this
      omega
    omega

/-- Team `r` (`r ∈ {0, 1, 2}`): union of all Fibonacci blocks with index `≡ r (mod 3)`. -/
def fibTeam (r : Fin 3) : Set ℕ :=
  {x : ℕ | ∃ n : ℕ, x ∈ fibBlock (3 * n + r.val)}

/-- Each Fibonacci team `fibTeam r` is 3-permutable. -/
theorem fibTeam_permutable (r : Fin 3) : Permutable (fibTeam r) := by
  classical
  -- Choose a finite 3-AP-free ordering for every block `3n + r`.
  let L : ℕ → List ℕ := fun n ↦ (exists_finset_order_no_3AP (fibBlock (3 * n + r.val))).choose
  have hL_nd : ∀ n, (L n).Nodup := fun n ↦
    (exists_finset_order_no_3AP (fibBlock (3 * n + r.val))).choose_spec.1
  have hL_mem : ∀ n x, x ∈ L n ↔ x ∈ fibBlock (3 * n + r.val) := fun n x ↦
    (exists_finset_order_no_3AP (fibBlock (3 * n + r.val))).choose_spec.2.1 x
  have hL_ap : ∀ n, ListNo3AP (L n) := fun n ↦
    (exists_finset_order_no_3AP (fibBlock (3 * n + r.val))).choose_spec.2.2
  have hL_pos : ∀ n, 0 < (L n).length := by
    intro n
    obtain ⟨x, hx⟩ := fibBlock_nonempty (3 * n + r.val)
    exact List.length_pos_of_mem ((hL_mem n x).mpr hx)
  -- Cumulative offset function (strictly increasing since every block is nonempty).
  let off : ℕ → ℕ := fun n ↦ (Finset.range n).sum (fun t ↦ (L t).length)
  have hoff_zero : off 0 = 0 := by simp [off]
  have hoff_succ : ∀ n, off (n + 1) = off n + (L n).length := fun n ↦ by
    simp [off, Finset.sum_range_succ]
  have hoff_strict : StrictMono off := by
    intro i j hij
    induction j with
    | zero => omega
    | succ k ih =>
      rw [hoff_succ]
      have hpos := hL_pos k
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · omega
      · have := ih hlt; omega
  have hoff_unbdd : ∀ m, ∃ n, m < off (n + 1) := by
    intro m
    refine ⟨m, ?_⟩
    have hge : ∀ k, k ≤ off k := by
      intro k
      induction k with
      | zero => simp [hoff_zero]
      | succ t ih => rw [hoff_succ]; have := hL_pos t; omega
    have := hge (m + 1)
    omega
  -- Locate the unique block `blk m` containing index `m`.
  let blk : ℕ → ℕ := fun m ↦ Nat.find (hoff_unbdd m)
  have hblk_hi : ∀ m, m < off (blk m + 1) := fun m ↦ Nat.find_spec (hoff_unbdd m)
  have hblk_lo : ∀ m, off (blk m) ≤ m := by
    intro m
    cases hb : blk m with
    | zero => simp [hoff_zero]
    | succ k =>
      have := Nat.find_min (hoff_unbdd m) (show k < blk m by omega)
      exact le_of_not_gt this
  have hblk_unique : ∀ m n, off n ≤ m → m < off (n + 1) → blk m = n := by
    intro m n hlo hhi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hoff_strict.monotone (show blk m + 1 ≤ n by omega)
      have := hblk_hi m; omega
    · have := hoff_strict.monotone (show n + 1 ≤ blk m by omega)
      have := hblk_lo m; omega
  have hblk_mono : Monotone blk := by
    intro m₁ m₂ hm
    by_contra hgt
    push Not at hgt
    have := hoff_strict.monotone (show blk m₂ + 1 ≤ blk m₁ by omega)
    have := hblk_hi m₂
    have := hblk_lo m₁
    omega
  let idxIn : ∀ m, m - off (blk m) < (L (blk m)).length := fun m ↦ by
    have h1 := hblk_hi m
    have h2 := hblk_lo m
    rw [hoff_succ] at h1
    omega
  let val : ℕ → ℕ := fun m ↦ (L (blk m))[m - off (blk m)]'(idxIn m)
  have hval_mem : ∀ m, val m ∈ fibTeam r := fun m ↦
    ⟨blk m, (hL_mem _ _).mp (List.getElem_mem _)⟩
  let g : ℕ → fibTeam r := fun m ↦ ⟨val m, hval_mem m⟩
  have hg_bij : Function.Bijective g := by
    constructor
    · intro m₁ m₂ heq
      have hveq : val m₁ = val m₂ := congrArg Subtype.val heq
      have h1 : val m₁ ∈ fibBlock (3 * blk m₁ + r.val) :=
        (hL_mem _ _).mp (List.getElem_mem _)
      have h2 : val m₂ ∈ fibBlock (3 * blk m₂ + r.val) :=
        (hL_mem _ _).mp (List.getElem_mem _)
      rw [hveq] at h1
      have hbeq : blk m₁ = blk m₂ := by
        by_contra hne
        have hne' : 3 * blk m₁ + r.val ≠ 3 * blk m₂ + r.val := by omega
        exact Finset.disjoint_left.mp (fibBlock_disjoint hne') h1 h2
      have hget : (L (blk m₁))[m₁ - off (blk m₁)]'(idxIn m₁) =
          (L (blk m₁))[m₂ - off (blk m₁)]'(by rw [hbeq]; exact idxIn m₂) := by
        simpa [val, hbeq] using hveq
      have hsub := (List.nodup_iff_injective_getElem.mp (hL_nd (blk m₁)))
        (a₁ := ⟨m₁ - off (blk m₁), idxIn m₁⟩)
        (a₂ := ⟨m₂ - off (blk m₁), by rw [hbeq]; exact idxIn m₂⟩) hget
      have hlo1 := hblk_lo m₁
      have hlo2 := hblk_lo m₂
      rw [hbeq] at hlo1
      simp only [Fin.mk.injEq] at hsub
      have hsub' : m₁ - off (blk m₂) = m₂ - off (blk m₂) := by
        simpa [hbeq] using hsub
      omega
    · rintro ⟨x, n, hx⟩
      have hxL : x ∈ L n := (hL_mem n x).mpr hx
      obtain ⟨t, ht, hxt⟩ := List.getElem_of_mem hxL
      refine ⟨off n + t, ?_⟩
      have hlo : off n ≤ off n + t := by omega
      have hhi : off n + t < off (n + 1) := by rw [hoff_succ]; omega
      have hbn : blk (off n + t) = n := hblk_unique (off n + t) n hlo hhi
      apply Subtype.ext
      change val (off n + t) = x
      simp only [val, hbn, Nat.add_sub_cancel_left]
      exact hxt
  refine ⟨Equiv.ofBijective g hg_bij, ?_⟩
  intro hAP
  have hinj : Function.Injective (Subtype.val ∘ Equiv.ofBijective g hg_bij) :=
    Subtype.val_injective.comp (Equiv.ofBijective g hg_bij).injective
  obtain ⟨i, j, k, hij, hjk, hsum⟩ := (hasMonotoneAP_three_iff_of_injective hinj).mp hAP
  have hbi : blk i ≤ blk j := hblk_mono (le_of_lt hij)
  have hbj : blk j ≤ blk k := hblk_mono (le_of_lt hjk)
  change val i + val k = 2 * val j at hsum
  by_cases heq : blk i = blk k
  · have hbj_eq : blk j = blk i := by omega
    have hli := hblk_lo i
    have hlj := hblk_lo j
    have hlk := hblk_lo k
    have hi' : i - off (blk i) < (L (blk i)).length := idxIn i
    have hj' : j - off (blk i) < (L (blk i)).length := by rw [← hbj_eq]; exact idxIn j
    have hk' : k - off (blk i) < (L (blk i)).length := by rw [heq]; exact idxIn k
    have hsum' : (L (blk i))[i - off (blk i)]'hi' + (L (blk i))[k - off (blk i)]'hk' =
        2 * (L (blk i))[j - off (blk i)]'hj' := by
      simpa [val, hbj_eq, heq] using hsum
    exact hL_ap (blk i) _ _ _ hi' hj' hk' (by rw [hbj_eq] at hlj; omega)
      (by rw [hbj_eq] at hlj; rw [← heq] at hlk; omega) hsum'
  · have hlt : 3 * blk i + r.val < 3 * blk k + r.val := by omega
    have hxi : val i ∈ fibBlock (3 * blk i + r.val) := (hL_mem _ _).mp (List.getElem_mem _)
    have hyj : val j ∈ fibBlock (3 * blk j + r.val) := (hL_mem _ _).mp (List.getElem_mem _)
    have hzk : val k ∈ fibBlock (3 * blk k + r.val) := (hL_mem _ _).mp (List.getElem_mem _)
    exact fibBlock_no_cross_AP (by omega) (by omega) hlt (by omega) (by omega) hxi hyj hzk hsum

/-- **Davis–Entringer–Graham–Simmons (1977):** `ℕ` can be partitioned into three
sets, each admitting an ω-permutation free of monotone 3-term arithmetic progressions. -/
theorem erdos_197_three_sets :
    ∃ A B C : Set ℕ,
      A ∪ B ∪ C = Set.univ ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Permutable A ∧ Permutable B ∧ Permutable C := by
  have hdisj : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → Disjoint (fibTeam r₁) (fibTeam r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨n₁, hx1⟩ ⟨n₂, hx2⟩
    have hne' : 3 * n₁ + r₁.val ≠ 3 * n₂ + r₂.val := by
      intro heq
      apply hne; apply Fin.ext; omega
    exact Finset.disjoint_left.mp (fibBlock_disjoint hne') hx1 hx2
  refine ⟨fibTeam 0, fibTeam 1, fibTeam 2, ?_,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide),
    fibTeam_permutable 0, fibTeam_permutable 1, fibTeam_permutable 2⟩
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨m, hm⟩ := fibBlock_cover x
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · left; left; exact ⟨m / 3, by convert hm using 2; simp; omega⟩
  · left; right; exact ⟨m / 3, by convert hm using 2; simp; omega⟩
  · right; exact ⟨m / 3, by convert hm using 2; simp; omega⟩

end Erdos197
