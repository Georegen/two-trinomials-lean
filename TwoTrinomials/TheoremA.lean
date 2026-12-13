module

public import TwoTrinomials.Shapes

@[expose] public section

/-!
# Theorem A as one statement: sign chains

Theorem A of the paper: for nonzero exponents without a common turning point,
`max_{γ₁,γ₂>0} Z(f) = 1 + k + r`, where `k` is the number of intervals of the mixed set
`M = {λ ∈ (0,1) | ℓ₁(λ) ℓ₂(λ) < 0}` and `r` the number of sign changes of the cubic `N` in `M`.

**Sign chains.** Instead of counting intervals and sign changes, we use chains: a *sign chain* of
length `n` is a strictly increasing sequence `y 0 < ⋯ < y (n-1)` of points of `M` with
`N(y i) ≠ 0`, such that `N` has opposite signs at two consecutive points whenever the closed
interval between them lies in `M` (`IsChain`).  On an interval of `M` with `r₀` sign changes of
`N`, an alternating sequence has at most `r₀ + 1` points, and `r₀ + 1` are possible; points in
different intervals are not related.  So the longest chain has length `k + r`, and Theorem A
says: `Z(f) ≥ n + 1` for some coefficients if and only if there is a chain of length `n`
(`theorem_A`).

* **Upper bound** (`chain_of_zerosGE`): `n + 1` zeros of `f` give `n` critical points
  `c 0 < ⋯ < c (n-1)` (Rolle), all in `M`.  We build a chain `y i ≤ c i` inductively: if
  `[c (i-1), c i] ⊆ M`, then `N` changes sign in `(c (i-1), c i)`
  (`N_eq_zero_of_crit_of_no_sign_change`), and we take for `y i` a point there where `N` has the
  sign opposite to `N (y (i-1))`; otherwise we take a point `y i ∈ (c (i-1), c i]` close to
  `c i` with `N (y i) ≠ 0` and `[y i, c i] ⊆ M`; then `[y (i-1), y i]` contains a point outside
  `M`.
* **Attainment** (`attains`), row by row, with the symmetries `Attains.swap` (exchanging the
  terms changes the sign of `N`) and `Attains.reflect` (`λ ↦ 1 - λ`).  In each row we bound the
  length of a chain by the signs of `N` (the sign rule, the concave rule, the values of `N` at
  the turning points and at `0`, `1`, and the fact that a nonzero cubic has no four sign
  changes), and use the attainment results of `Shapes.lean`; a chain of length `3` or `4` for a
  hump plus an increasing term gives three zeros of `N` in `(λ₁*, 1)`, hence five zeros of `f`
  (`five_of_three_zeros`).
-/

open Real Set Filter Topology

namespace SignChar

variable {α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ}

/-! ## The mixed set and sign chains -/

/-- The mixed set `M = {λ ∈ (0,1) | ℓ₁(λ) ℓ₂(λ) < 0}`, where one term rises and the other
falls. -/
def mixed (α₁ β₁ α₂ β₂ : ℝ) : Set ℝ := {t | 0 < t ∧ t < 1 ∧ ℓ α₁ β₁ t * ℓ α₂ β₂ t < 0}

/-- A **sign chain** of length `n`: points `y 0 < ⋯ < y (n-1)` of the mixed set with `N ≠ 0`,
such that `N` has opposite signs at consecutive points whenever the closed interval between
them lies in the mixed set.  The longest chain has length `k + r`. -/
def IsChain (α₁ β₁ α₂ β₂ : ℝ) {n : ℕ} (y : Fin n → ℝ) : Prop :=
  StrictMono y ∧ (∀ i, y i ∈ mixed α₁ β₁ α₂ β₂ ∧ N α₁ β₁ α₂ β₂ (y i) ≠ 0) ∧
    ∀ i j : Fin n, (j : ℕ) = i + 1 → Icc (y i) (y j) ⊆ mixed α₁ β₁ α₂ β₂ →
      N α₁ β₁ α₂ β₂ (y i) * N α₁ β₁ α₂ β₂ (y j) < 0

/-! ## Small tools -/

theorem ZerosGE.mono {g : ℝ → ℝ} {m n : ℕ} (h : ZerosGE g m) (hnm : n ≤ m) : ZerosGE g n := by
  obtain ⟨t, ht, hz⟩ := h
  obtain ⟨u, hut, hu⟩ := Finset.exists_subset_card_eq (show n ≤ t.card by omega)
  exact ⟨u, hu, fun x hx => hz x (hut hx)⟩

/-- `Z(g) ≥ n` as a statement about the number of elements of the zero set. -/
theorem zerosGE_iff_le_encard {g : ℝ → ℝ} {n : ℕ} :
    ZerosGE g n ↔ (n : ℕ∞) ≤ {x : ℝ | 0 < x ∧ x < 1 ∧ g x = 0}.encard := by
  refine ⟨ZerosGE.le_encard, fun h => ?_⟩
  obtain ⟨T, hT, hTc⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hTc
  refine ⟨hfin.toFinset, ?_, fun x hx => hT (hfin.mem_toFinset.mp hx)⟩
  have : (hfin.toFinset.card : ℕ∞) = (n : ℕ∞) := by
    rw [← hfin.encard_eq_coe_toFinset_card, hTc]
  exact_mod_cast this

/-- `Z(g) = n` from `Z(g) ≥ n` and `Z(g) ≤ n`. -/
theorem encard_eq_of_zerosGE {g : ℝ → ℝ} {n : ℕ} (h1 : ZerosGE g n) (h2 : ZerosLE g n) :
    {x : ℝ | 0 < x ∧ x < 1 ∧ g x = 0}.encard = n :=
  le_antisymm h2.encard_le h1.le_encard

/-- `Z(f) ≥ 1` for suitable coefficients, whatever the exponents: make `f(1/2) = 0`. -/
theorem attain_one_any (α₁ β₁ α₂ β₂ : ℝ) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1 := by
  have h1 := s_pos α₁ β₁ (x := 1 / 2) (by norm_num) (by norm_num)
  have h2 := s_pos α₂ β₂ (x := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨1 / (2 * s α₁ β₁ (1 / 2)), 1 / (2 * s α₂ β₂ (1 / 2)), by positivity, by positivity,
    {1 / 2}, by simp, fun x hx => ?_⟩
  rw [Finset.mem_singleton.mp hx]
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp only [f]
  field_simp
  ring

/-- A sign change of `N` gives a zero in between. -/
theorem exists_N_zero_of_mul_neg {a b : ℝ} (hab : a < b)
    (h : N α₁ β₁ α₂ β₂ a * N α₁ β₁ α₂ β₂ b < 0) :
    ∃ w, a < w ∧ w < b ∧ N α₁ β₁ α₂ β₂ w = 0 := by
  have hc := (continuous_N α₁ β₁ α₂ β₂).continuousOn (s := Icc a b)
  rcases lt_or_gt_of_ne (show N α₁ β₁ α₂ β₂ a ≠ 0 by rintro h'; rw [h', zero_mul] at h; linarith)
    with ha | ha
  · have hb : 0 < N α₁ β₁ α₂ β₂ b := by nlinarith
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Ioo hab.le hc ⟨ha, hb⟩
    exact ⟨w, hw.1, hw.2, hw0⟩
  · have hb : N α₁ β₁ α₂ β₂ b < 0 := by nlinarith
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Ioo' hab.le hc ⟨hb, ha⟩
    exact ⟨w, hw.1, hw.2, hw0⟩

/-- **Four sign changes**: a cubic with four sign changes vanishes identically. -/
theorem N_eq_zero_of_four_sign_changes {p₀ p₁ p₂ p₃ p₄ : ℝ} (h01 : p₀ < p₁) (h12 : p₁ < p₂)
    (h23 : p₂ < p₃) (h34 : p₃ < p₄)
    (s01 : N α₁ β₁ α₂ β₂ p₀ * N α₁ β₁ α₂ β₂ p₁ < 0)
    (s12 : N α₁ β₁ α₂ β₂ p₁ * N α₁ β₁ α₂ β₂ p₂ < 0)
    (s23 : N α₁ β₁ α₂ β₂ p₂ * N α₁ β₁ α₂ β₂ p₃ < 0)
    (s34 : N α₁ β₁ α₂ β₂ p₃ * N α₁ β₁ α₂ β₂ p₄ < 0) (x : ℝ) : N α₁ β₁ α₂ β₂ x = 0 := by
  obtain ⟨w₁, a1, b1, z1⟩ := exists_N_zero_of_mul_neg h01 s01
  obtain ⟨w₂, a2, b2, z2⟩ := exists_N_zero_of_mul_neg h12 s12
  obtain ⟨w₃, a3, b3, z3⟩ := exists_N_zero_of_mul_neg h23 s23
  obtain ⟨w₄, a4, b4, z4⟩ := exists_N_zero_of_mul_neg h34 s34
  exact N_eq_zero_of_four_zeros (b1.trans a2) (b2.trans a3) (b3.trans a4) z1 z2 z3 z4 x

theorem N_swap (α₁ β₁ α₂ β₂ x : ℝ) : N α₂ β₂ α₁ β₁ x = -N α₁ β₁ α₂ β₂ x := by
  simp only [N, ℓ]; ring

theorem mixed_swap (α₁ β₁ α₂ β₂ : ℝ) : mixed α₂ β₂ α₁ β₁ = mixed α₁ β₁ α₂ β₂ := by
  ext x; simp only [mixed, mem_ofPred_eq, mul_comm]

theorem ℓ_reflect (α β x : ℝ) : ℓ β α x = -ℓ α β (1 - x) := by
  simp only [ℓ]; ring

theorem N_reflect (α₁ β₁ α₂ β₂ x : ℝ) : N β₁ α₁ β₂ α₂ x = -N α₁ β₁ α₂ β₂ (1 - x) := by
  simp only [N, ℓ]; ring

theorem mem_mixed_reflect {x : ℝ} : x ∈ mixed β₁ α₁ β₂ α₂ ↔ 1 - x ∈ mixed α₁ β₁ α₂ β₂ := by
  show (0 < x ∧ x < 1 ∧ ℓ β₁ α₁ x * ℓ β₂ α₂ x < 0) ↔
    (0 < 1 - x ∧ 1 - x < 1 ∧ ℓ α₁ β₁ (1 - x) * ℓ α₂ β₂ (1 - x) < 0)
  rw [ℓ_reflect α₁ β₁ x, ℓ_reflect α₂ β₂ x, neg_mul_neg]
  constructor
  · rintro ⟨h0, h1, h⟩; exact ⟨by linarith, by linarith, h⟩
  · rintro ⟨h0, h1, h⟩; exact ⟨by linarith, by linarith, h⟩

/-- Exchanging the two terms: chains stay chains (`N` changes sign). -/
theorem IsChain.swap {n : ℕ} {y : Fin n → ℝ} (h : IsChain α₁ β₁ α₂ β₂ y) :
    IsChain α₂ β₂ α₁ β₁ y := by
  obtain ⟨hm, hM, hc⟩ := h
  refine ⟨hm, fun i => ?_, fun i j hij hI => ?_⟩
  · rw [mixed_swap, N_swap α₁ β₁ α₂ β₂]; exact ⟨(hM i).1, neg_ne_zero.mpr (hM i).2⟩
  · rw [mixed_swap] at hI
    rw [N_swap α₁ β₁ α₂ β₂, N_swap α₁ β₁ α₂ β₂, neg_mul_neg]; exact hc i j hij hI

/-- Reflection `λ ↦ 1 - λ`: `y ↦ 1 - y ∘ rev` maps chains to chains. -/
theorem IsChain.reflect {n : ℕ} {y : Fin n → ℝ} (h : IsChain α₁ β₁ α₂ β₂ y) :
    IsChain β₁ α₁ β₂ α₂ (fun i => 1 - y i.rev) := by
  obtain ⟨hm, hM, hc⟩ := h
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij hI => ?_⟩
  · have := hm (Fin.rev_lt_rev.mpr hij); simp only; linarith
  · rw [mem_mixed_reflect, N_reflect α₁ β₁ α₂ β₂, sub_sub_cancel]
    exact ⟨(hM _).1, neg_ne_zero.mpr (hM _).2⟩
  · have hji : (i.rev : ℕ) = j.rev + 1 := by simp only [Fin.val_rev]; omega
    have hsub : Icc (y j.rev) (y i.rev) ⊆ mixed α₁ β₁ α₂ β₂ := by
      intro x hx
      have := hI (show 1 - x ∈ Icc (1 - y i.rev) (1 - y j.rev) from
        ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      rwa [mem_mixed_reflect, sub_sub_cancel] at this
    have := hc j.rev i.rev hji hsub
    rw [N_reflect α₁ β₁ α₂ β₂, N_reflect α₁ β₁ α₂ β₂, sub_sub_cancel, sub_sub_cancel,
      neg_mul_neg, mul_comm]
    exact this

/-! ## Upper bound: from zeros of `f` to a chain -/

/-- `n + 1` zeros of `f` give `n` critical points `c 0 < ⋯ < c (n-1)` in `(0,1)`. -/
theorem crit_of_zerosGE {n : ℕ} (h : ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (n + 1)) :
    ∃ c : Fin n → ℝ, StrictMono c ∧ ∀ i, 0 < c i ∧ c i < 1 ∧ crit α₁ β₁ α₂ β₂ γ₁ γ₂ (c i) = 0 := by
  obtain ⟨t, ht, hz⟩ := h
  set e := t.orderEmbOfFin ht
  have he : StrictMono e := e.strictMono
  have hze : ∀ i, 0 < e i ∧ e i < 1 ∧ f α₁ β₁ α₂ β₂ γ₁ γ₂ (e i) = 0 := fun i =>
    hz _ (Finset.orderEmbOfFin_mem t ht i)
  have key : ∀ i : Fin n, ∃ y, e i.castSucc < y ∧ y < e i.succ ∧
      crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0 := fun i =>
    exists_crit (hze i.castSucc).1 (he Fin.castSucc_lt_succ) (hze i.succ).2.1
      (hze i.castSucc).2.2 (hze i.succ).2.2
  choose y hy1 hy2 hy3 using key
  have hmono : StrictMono y := by
    intro i j hij
    have : e i.succ ≤ e j.castSucc := he.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    exact (hy2 i).trans_le (this.trans (hy1 j).le)
  exact ⟨y, hmono, fun i => ⟨(hze i.castSucc).1.trans (hy1 i), (hy2 i).trans (hze i.succ).2.1,
    hy3 i⟩⟩

theorem isOpen_mixed (α₁ β₁ α₂ β₂ : ℝ) : IsOpen (mixed α₁ β₁ α₂ β₂) := by
  have hc : Continuous fun t : ℝ => ℓ α₁ β₁ t * ℓ α₂ β₂ t := by simp only [ℓ]; fun_prop
  exact (isOpen_lt continuous_const continuous_id).inter
    ((isOpen_lt continuous_id continuous_const).inter (isOpen_lt hc continuous_const))

/-- Left of a point `x` of the mixed set, close to `x`, there is a point `y` with `N y ≠ 0` and
`[y, x] ⊆ M`. -/
theorem exists_left_point (hNz : ∃ x, N α₁ β₁ α₂ β₂ x ≠ 0) {a x : ℝ}
    (hx : x ∈ mixed α₁ β₁ α₂ β₂) (hax : a < x) :
    ∃ y, a < y ∧ y ≤ x ∧ Icc y x ⊆ mixed α₁ β₁ α₂ β₂ ∧ N α₁ β₁ α₂ β₂ y ≠ 0 := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((isOpen_mixed α₁ β₁ α₂ β₂).mem_nhds hx)
  have hlt : max a l < x := max_lt hax hl
  by_contra hc
  push Not at hc
  obtain ⟨z, hz⟩ := hNz
  refine hz (N_eq_zero_of_Ioo hlt (fun y hy => ?_) z)
  refine hc y (lt_of_le_of_lt (le_max_left _ _) hy.1) hy.2.le (fun w hw => hsub ⟨?_, ?_⟩)
  · exact lt_of_le_of_lt (le_max_right _ _) (hy.1.trans_le hw.1)
  · exact hw.2.trans_lt hu

/-- Between two critical points `u < v` with `[u,v] ⊆ M`, `N` takes both signs. -/
theorem N_both_signs (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hNz : ∃ x, N α₁ β₁ α₂ β₂ x ≠ 0)
    {u v : ℝ} (huv : u < v) (hI : Icc u v ⊆ mixed α₁ β₁ α₂ β₂)
    (cu : crit α₁ β₁ α₂ β₂ γ₁ γ₂ u = 0) (cv : crit α₁ β₁ α₂ β₂ γ₁ γ₂ v = 0) :
    (∃ z ∈ Ioo u v, 0 < N α₁ β₁ α₂ β₂ z) ∧ (∃ z ∈ Ioo u v, N α₁ β₁ α₂ β₂ z < 0) := by
  obtain ⟨z₀, hz₀⟩ := hNz
  have hu := hI ⟨le_rfl, huv.le⟩
  have hv := hI ⟨huv.le, le_rfl⟩
  have hmix : ∀ x ∈ Icc u v, ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0 := fun x hx => (hI hx).2.2
  constructor
  · by_contra hc
    push Not at hc
    exact hz₀ (N_eq_zero_of_crit_of_no_sign_change hγ₁ hγ₂ hu.1 huv hv.2.1 hmix
      (Or.inr hc) cu cv z₀)
  · by_contra hc
    push Not at hc
    exact hz₀ (N_eq_zero_of_crit_of_no_sign_change hγ₁ hγ₂ hu.1 huv hv.2.1 hmix
      (Or.inl hc) cu cv z₀)

/-- **From critical points to a chain.** Critical points `c 0 < ⋯ < c (n-1)` give a chain `y` of
length `n` with `y i ≤ c i` and `[y i, c i] ⊆ M`. -/
theorem chain_of_crit (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0)) :
    ∀ (n : ℕ) (c : Fin n → ℝ), StrictMono c →
      (∀ i, 0 < c i ∧ c i < 1 ∧ crit α₁ β₁ α₂ β₂ γ₁ γ₂ (c i) = 0) →
      ∃ y : Fin n → ℝ, IsChain α₁ β₁ α₂ β₂ y ∧
        ∀ i, y i ≤ c i ∧ Icc (y i) (c i) ⊆ mixed α₁ β₁ α₂ β₂ := by
  intro n
  induction n with
  | zero =>
    intro c _ _
    exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0⟩
  | succ n ih =>
    intro c hc hcrit
    have hcM : ∀ i, c i ∈ mixed α₁ β₁ α₂ β₂ := fun i =>
      ⟨(hcrit i).1, (hcrit i).2.1, mixed_of_crit hγ₁ hγ₂ (hcrit i).1 (hcrit i).2.1 (hcrit i).2.2
        (hcom _ (hcrit i).1 (hcrit i).2.1)⟩
    obtain ⟨y', ⟨hy'm, hy'M, hy'c⟩, hy'le⟩ := ih (fun i => c i.castSucc)
      (fun i j hij => hc (Fin.castSucc_lt_castSucc_iff.mpr hij)) (fun i => hcrit _)
    have hNz := exists_N_ne_zero hα₁ hβ₁ hα₂ hβ₂ (hcM (Fin.last n)).2.2
    set cl := c (Fin.last n)
    -- the new point
    obtain ⟨z, hzc, hzI, hzN, hprev, hsign⟩ : ∃ z, z ≤ cl ∧ Icc z cl ⊆ mixed α₁ β₁ α₂ β₂ ∧
        N α₁ β₁ α₂ β₂ z ≠ 0 ∧ (∀ h : 0 < n, c ⟨n - 1, by omega⟩ < z) ∧
        (∀ h : 0 < n, Icc (y' ⟨n - 1, by omega⟩) z ⊆ mixed α₁ β₁ α₂ β₂ →
          N α₁ β₁ α₂ β₂ (y' ⟨n - 1, by omega⟩) * N α₁ β₁ α₂ β₂ z < 0) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · obtain ⟨z, -, h2, h3, h4⟩ := exists_left_point hNz (hcM (Fin.last n))
          (show cl - 1 < cl by linarith)
        exact ⟨z, h2, h3, h4, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · set p := c ⟨n - 1, by omega⟩
        have hpc : p < cl := hc (show (⟨n - 1, by omega⟩ : Fin (n + 1)) < Fin.last n by
          simp only [Fin.lt_def, Fin.val_last]; omega)
        have hyp : y' ⟨n - 1, by omega⟩ ≤ p := (hy'le ⟨n - 1, by omega⟩).1
        have hypI : Icc (y' ⟨n - 1, by omega⟩) p ⊆ mixed α₁ β₁ α₂ β₂ := (hy'le ⟨n - 1, by omega⟩).2
        by_cases hI : Icc p cl ⊆ mixed α₁ β₁ α₂ β₂
        · obtain ⟨⟨zp, hzp, hNp⟩, ⟨zn, hzn, hNn⟩⟩ := N_both_signs hγ₁ hγ₂ hNz hpc hI
            (hcrit _).2.2 (hcrit _).2.2
          have hyN := (hy'M ⟨n - 1, by omega⟩).2
          rcases lt_or_gt_of_ne hyN with hneg | hpos
          · refine ⟨zp, hzp.2.le, fun w hw => hI ⟨hzp.1.le.trans hw.1, hw.2⟩, hNp.ne',
              fun _ => hzp.1, fun _ _ => mul_neg_of_neg_of_pos hneg hNp⟩
          · refine ⟨zn, hzn.2.le, fun w hw => hI ⟨hzn.1.le.trans hw.1, hw.2⟩, hNn.ne,
              fun _ => hzn.1, fun _ _ => mul_neg_of_pos_of_neg hpos hNn⟩
        · obtain ⟨g, hg, hgM⟩ := not_subset.mp hI
          obtain ⟨z, h1, h2, h3, h4⟩ := exists_left_point hNz (hcM (Fin.last n)) hpc
          refine ⟨z, h2, h3, h4, fun _ => h1, fun _ hI' => absurd ?_ hgM⟩
          rcases lt_or_ge g z with hgz | hgz
          · exact hI' ⟨hyp.trans hg.1, hgz.le⟩
          · exact h3 ⟨hgz, hg.2⟩
    -- the chain
    refine ⟨fun i => if h : (i : ℕ) < n then y' ⟨i, h⟩ else z, ⟨?_, fun i => ?_, ?_⟩, fun i => ?_⟩
    · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      have hi : ((Fin.castSucc i : Fin (n + 1)) : ℕ) < n := by simp
      simp only [Fin.val_castSucc, Fin.val_succ, i.isLt, ↓reduceDIte]
      by_cases h : (i : ℕ) + 1 < n
      · simp only [h, ↓reduceDIte]; exact hy'm (show (⟨i, i.isLt⟩ : Fin n) < ⟨i + 1, h⟩ by
          simp [Fin.lt_def])
      · simp only [h, ↓reduceDIte]
        have hin : (i : ℕ) = n - 1 := by omega
        have e : (⟨i, i.isLt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hin
        rw [e]
        exact (hy'le _).1.trans_lt (hprev (by omega))
    · by_cases h : (i : ℕ) < n
      · simp only [h, ↓reduceDIte]; exact hy'M _
      · simp only [h, ↓reduceDIte]; exact ⟨hzI ⟨le_rfl, hzc⟩, hzN⟩
    · intro i j hij hI
      have hi : (i : ℕ) < n := by omega
      simp only [hi, ↓reduceDIte] at hI ⊢
      by_cases hj : (j : ℕ) < n
      · simp only [hj, ↓reduceDIte] at hI ⊢
        exact hy'c ⟨i, hi⟩ ⟨j, hj⟩ hij hI
      · simp only [hj, ↓reduceDIte] at hI ⊢
        have e : (⟨i, hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [e] at hI ⊢
        exact hsign (by omega) hI
    · by_cases h : (i : ℕ) < n
      · simp only [h, ↓reduceDIte]
        have e : c i = c (Fin.castSucc ⟨i, h⟩) := rfl
        rw [e]; exact hy'le _
      · simp only [h, ↓reduceDIte]
        have e : i = Fin.last n := Fin.ext (by simp; omega)
        rw [e]; exact ⟨hzc, hzI⟩

/-- **Theorem A, upper bound**: `n + 1` zeros of `f` give a chain of length `n`. -/
theorem chain_of_zerosGE (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0)) {n : ℕ}
    (h : ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (n + 1)) : ∃ y : Fin n → ℝ, IsChain α₁ β₁ α₂ β₂ y := by
  obtain ⟨c, hc, hcrit⟩ := crit_of_zerosGE h
  obtain ⟨y, hy, -⟩ := chain_of_crit hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ hcom n c hc hcrit
  exact ⟨y, hy⟩

/-! ## Attainment: tools -/

/-- The attainment half of Theorem A for given exponents: a chain of length `n` gives
coefficients with `n + 1` zeros. -/
def Attains (α₁ β₁ α₂ β₂ : ℝ) : Prop :=
  ∀ (n : ℕ) (y : Fin n → ℝ), IsChain α₁ β₁ α₂ β₂ y →
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (n + 1)

theorem Attains.swap (h : Attains α₂ β₂ α₁ β₁) : Attains α₁ β₁ α₂ β₂ := fun n y hy => by
  obtain ⟨γ₂, γ₁, h2, h1, hz⟩ := h n y hy.swap
  exact ⟨γ₁, γ₂, h1, h2, by rw [f_swap]; exact hz⟩

theorem Attains.reflect (h : Attains β₁ α₁ β₂ α₂) : Attains α₁ β₁ α₂ β₂ := fun n y hy => by
  obtain ⟨γ₁, γ₂, h1, h2, hz⟩ := h n _ hy.reflect
  exact ⟨γ₁, γ₂, h1, h2, hz.reflect⟩

theorem IsChain.lt' {n : ℕ} {y : Fin n → ℝ} (hy : IsChain α₁ β₁ α₂ β₂ y) {i j : ℕ}
    (hi : i < n) (hj : j < n) (hij : i < j) : y ⟨i, hi⟩ < y ⟨j, hj⟩ :=
  hy.1 (Fin.mk_lt_mk.mpr hij)

theorem IsChain.mem {n : ℕ} {y : Fin n → ℝ} (hy : IsChain α₁ β₁ α₂ β₂ y) {i : ℕ} (hi : i < n) :
    y ⟨i, hi⟩ ∈ mixed α₁ β₁ α₂ β₂ := (hy.2.1 _).1

theorem IsChain.ne {n : ℕ} {y : Fin n → ℝ} (hy : IsChain α₁ β₁ α₂ β₂ y) {i : ℕ} (hi : i < n) :
    N α₁ β₁ α₂ β₂ (y ⟨i, hi⟩) ≠ 0 := (hy.2.1 _).2

/-- If the mixed set is an interval, `N` alternates along a chain. -/
theorem IsChain.alt {n : ℕ} {y : Fin n → ℝ} (hy : IsChain α₁ β₁ α₂ β₂ y)
    (hM : (mixed α₁ β₁ α₂ β₂).OrdConnected) {i : ℕ} (hi : i + 1 < n) :
    N α₁ β₁ α₂ β₂ (y ⟨i, by omega⟩) * N α₁ β₁ α₂ β₂ (y ⟨i + 1, hi⟩) < 0 :=
  hy.2.2 _ _ rfl (hM.out (hy.mem _) (hy.mem _))

theorem neg_of_mul_neg_of_pos {u v : ℝ} (h : u * v < 0) (hu : 0 < u) : v < 0 := by
  by_contra hc; have := mul_nonneg hu.le (not_lt.mp hc); linarith

theorem pos_of_mul_neg_of_neg {u v : ℝ} (h : u * v < 0) (hu : u < 0) : 0 < v := by
  by_contra hc; have := mul_nonneg_of_nonpos_of_nonpos hu.le (not_lt.mp hc); linarith

/-- An affine function at `w ∈ [x,z]` lies between its values at `x` and `z`. -/
theorem ℓ_between (α β : ℝ) {x w z : ℝ} (hxw : x ≤ w) (hwz : w ≤ z) :
    min (ℓ α β x) (ℓ α β z) ≤ ℓ α β w ∧ ℓ α β w ≤ max (ℓ α β x) (ℓ α β z) := by
  have e1 := ℓ_sub α β x w
  have e2 := ℓ_sub α β w z
  rcases le_total 0 (α + β) with h | h
  · have a1 : 0 ≤ (α + β) * (w - x) := mul_nonneg h (by linarith)
    have a2 : 0 ≤ (α + β) * (z - w) := mul_nonneg h (by linarith)
    exact ⟨(min_le_right _ _).trans (by linarith), (show ℓ α β w ≤ ℓ α β x by linarith).trans
      (le_max_left _ _)⟩
  · have a1 : (α + β) * (w - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    have a2 : (α + β) * (z - w) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    exact ⟨(min_le_left _ _).trans (by linarith), (show ℓ α β w ≤ ℓ α β z by linarith).trans
      (le_max_right _ _)⟩

/-- The mixed set is an interval if the two linear functions are monotone in the same
direction (`σ₁ σ₂ ≥ 0`), e.g. for two humps or two valleys. -/
theorem mixed_ordConnected_of_sigma (hσ : 0 ≤ (α₁ + β₁) * (α₂ + β₂)) :
    (mixed α₁ β₁ α₂ β₂).OrdConnected := by
  refine ⟨fun x hx z hz w hw => ⟨hx.1.trans_le hw.1, hw.2.trans_lt hz.2.1, ?_⟩⟩
  obtain ⟨-, -, hxM⟩ := hx
  obtain ⟨-, -, hzM⟩ := hz
  obtain ⟨a1, b1⟩ := ℓ_between α₁ β₁ hw.1 hw.2
  obtain ⟨a2, b2⟩ := ℓ_between α₂ β₂ hw.1 hw.2
  have e1 := ℓ_sub α₁ β₁ x z
  have e2 := ℓ_sub α₂ β₂ x z
  rcases lt_trichotomy (ℓ α₁ β₁ x) 0 with p | p | p <;>
  rcases lt_trichotomy (ℓ α₁ β₁ z) 0 with q | q | q
  · have hp := pos_of_mul_neg_of_neg hxM p
    have hq := pos_of_mul_neg_of_neg hzM q
    exact mul_neg_of_neg_of_pos (b1.trans_lt (max_lt p q)) ((lt_min hp hq).trans_le a2)
  · rw [q, zero_mul] at hzM; exact absurd hzM (lt_irrefl 0)
  · have hp := pos_of_mul_neg_of_neg hxM p
    have hq := neg_of_mul_neg_of_pos hzM q
    have k : (ℓ α₁ β₁ x - ℓ α₁ β₁ z) * (ℓ α₂ β₂ x - ℓ α₂ β₂ z)
        = (α₁ + β₁) * (α₂ + β₂) * (z - x) ^ 2 := by rw [e1, e2]; ring
    have k1 : 0 ≤ (α₁ + β₁) * (α₂ + β₂) * (z - x) ^ 2 := mul_nonneg hσ (sq_nonneg _)
    have k2 : (ℓ α₁ β₁ x - ℓ α₁ β₁ z) * (ℓ α₂ β₂ x - ℓ α₂ β₂ z) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  · rw [p, zero_mul] at hxM; exact absurd hxM (lt_irrefl 0)
  · rw [p, zero_mul] at hxM; exact absurd hxM (lt_irrefl 0)
  · rw [p, zero_mul] at hxM; exact absurd hxM (lt_irrefl 0)
  · have hp := neg_of_mul_neg_of_pos hxM p
    have hq := pos_of_mul_neg_of_neg hzM q
    have k : (ℓ α₁ β₁ x - ℓ α₁ β₁ z) * (ℓ α₂ β₂ x - ℓ α₂ β₂ z)
        = (α₁ + β₁) * (α₂ + β₂) * (z - x) ^ 2 := by rw [e1, e2]; ring
    have k1 : 0 ≤ (α₁ + β₁) * (α₂ + β₂) * (z - x) ^ 2 := mul_nonneg hσ (sq_nonneg _)
    have k2 : (ℓ α₁ β₁ x - ℓ α₁ β₁ z) * (ℓ α₂ β₂ x - ℓ α₂ β₂ z) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  · rw [q, zero_mul] at hzM; exact absurd hzM (lt_irrefl 0)
  · have hp := neg_of_mul_neg_of_pos hxM p
    have hq := neg_of_mul_neg_of_pos hzM q
    exact mul_neg_of_pos_of_neg ((lt_min p q).trans_le a1) (b2.trans_lt (max_lt hp hq))

/-- The mixed set is an interval if term 2 is increasing (`ℓ₂ > 0` on `(0,1)`). -/
theorem mixed_ordConnected_of_pos (h₂ : ∀ x, 0 < x → x < 1 → 0 < ℓ α₂ β₂ x) :
    (mixed α₁ β₁ α₂ β₂).OrdConnected := by
  refine ⟨fun x hx z hz w hw => ?_⟩
  have w0 : 0 < w := hx.1.trans_le hw.1
  have w1 : w < 1 := hw.2.trans_lt hz.2.1
  have p := neg_of_mul_neg_of_pos (by rw [mul_comm]; exact hx.2.2) (h₂ x hx.1 hx.2.1)
  have q := neg_of_mul_neg_of_pos (by rw [mul_comm]; exact hz.2.2) (h₂ z hz.1 hz.2.1)
  exact ⟨w0, w1, mul_neg_of_neg_of_pos ((ℓ_between α₁ β₁ hw.1 hw.2).2.trans_lt (max_lt p q))
    (h₂ w w0 w1)⟩

/-- Sign rule for `N`: if `ℓ₁ < 0 < ℓ₂` and `δ ≥ 0`, then `N > 0`. -/
theorem N_pos_of_sign {x : ℝ} (hδ : 0 ≤ α₁ * β₂ - α₂ * β₁) (h0 : 0 < x) (h1 : x < 1)
    (hl₁ : ℓ α₁ β₁ x < 0) (hl₂ : 0 < ℓ α₂ β₂ x) : 0 < N α₁ β₁ α₂ β₂ x := by
  have a := mul_pos_of_neg_of_neg (show ℓ α₁ β₁ x - ℓ α₂ β₂ x < 0 by linarith)
    (mul_neg_of_neg_of_pos hl₁ hl₂)
  have b := mul_nonneg hδ (mul_pos h0 (sub_pos.mpr h1)).le
  simp only [N]; linarith

/-- Sign rule for `N`: if `ℓ₁ > 0 > ℓ₂` and `δ ≤ 0`, then `N < 0`. -/
theorem N_neg_of_sign {x : ℝ} (hδ : α₁ * β₂ - α₂ * β₁ ≤ 0) (h0 : 0 < x) (h1 : x < 1)
    (hl₁ : 0 < ℓ α₁ β₁ x) (hl₂ : ℓ α₂ β₂ x < 0) : N α₁ β₁ α₂ β₂ x < 0 := by
  have a := mul_neg_of_pos_of_neg (show 0 < ℓ α₁ β₁ x - ℓ α₂ β₂ x by linarith)
    (mul_neg_of_pos_of_neg hl₁ hl₂)
  have b := mul_nonpos_of_nonpos_of_nonneg hδ (mul_pos h0 (sub_pos.mpr h1)).le
  simp only [N]; linarith

/-- **`r = 0`.** If the mixed set is an interval and `N` has one sign on it, chains have length
at most one, and two zeros suffice. -/
theorem attains_of_one_sign (hM : (mixed α₁ β₁ α₂ β₂).OrdConnected)
    (hs : ∀ x ∈ mixed α₁ β₁ α₂ β₂, ∀ z ∈ mixed α₁ β₁ α₂ β₂,
      0 < N α₁ β₁ α₂ β₂ x * N α₁ β₁ α₂ β₂ z)
    (h2 : ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) :
    Attains α₁ β₁ α₂ β₂ := by
  intro n y hy
  have hn : n ≤ 1 := by
    by_contra hc
    have := hy.alt hM (i := 0) (by omega)
    have := hs _ (hy.mem (i := 0) (by omega)) _ (hy.mem (i := 1) (by omega))
    linarith
  obtain ⟨γ₁, γ₂, g1, g2, h⟩ := h2
  exact ⟨γ₁, γ₂, g1, g2, h.mono (by omega)⟩

/-- **No four sign changes.** In an interval of the mixed set, a chain has at most four points;
if `N` has the same sign at two points `a < b` enclosing the chain, at most three. -/
theorem IsChain.le_four {n : ℕ} {y : Fin n → ℝ} (hy : IsChain α₁ β₁ α₂ β₂ y)
    (hM : (mixed α₁ β₁ α₂ β₂).OrdConnected) : n ≤ 4 := by
  by_contra hc
  have := N_eq_zero_of_four_sign_changes (hy.lt' (i := 0) (j := 1) (by omega) (by omega) one_pos)
    (hy.lt' (i := 1) (j := 2) (by omega) (by omega) (by norm_num))
    (hy.lt' (i := 2) (j := 3) (by omega) (by omega) (by norm_num))
    (hy.lt' (i := 3) (j := 4) (by omega) (by omega) (by norm_num))
    (hy.alt hM (i := 0) (by omega)) (hy.alt hM (i := 1) (by omega))
    (hy.alt hM (i := 2) (by omega)) (hy.alt hM (i := 3) (by omega)) (y ⟨0, by omega⟩)
  exact hy.ne (i := 0) (by omega) this

theorem IsChain.le_three {n : ℕ} {y : Fin n → ℝ} (hy : IsChain α₁ β₁ α₂ β₂ y)
    (hM : (mixed α₁ β₁ α₂ β₂).OrdConnected) {a b : ℝ} (ha : ∀ i, a < y i) (hb : ∀ i, y i < b)
    (hab : 0 < N α₁ β₁ α₂ β₂ a * N α₁ β₁ α₂ β₂ b) : n ≤ 3 := by
  by_contra hc
  have l01 := hy.lt' (i := 0) (j := 1) (by omega) (by omega) one_pos
  have l12 := hy.lt' (i := 1) (j := 2) (by omega) (by omega) (by norm_num)
  have l23 := hy.lt' (i := 2) (j := 3) (by omega) (by omega) (by norm_num)
  have s01 := hy.alt hM (i := 0) (by omega)
  have s12 := hy.alt hM (i := 1) (by omega)
  have s23 := hy.alt hM (i := 2) (by omega)
  have hNa : N α₁ β₁ α₂ β₂ a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact lt_irrefl 0 hab
  have hN0 := hy.ne (i := 0) (by omega)
  -- the sign of `N` at `a` relative to the first point
  rcases lt_or_gt_of_ne (show N α₁ β₁ α₂ β₂ a * N α₁ β₁ α₂ β₂ (y ⟨0, by omega⟩) ≠ 0 from
    mul_ne_zero hNa hN0) with h | h
  · exact hNa (N_eq_zero_of_four_sign_changes (ha _) l01 l12 l23 h s01 s12 s23 a)
  · have s3b : N α₁ β₁ α₂ β₂ (y ⟨3, by omega⟩) * N α₁ β₁ α₂ β₂ b < 0 := by
      rcases lt_or_gt_of_ne hNa with p | p
      · have q0 : N α₁ β₁ α₂ β₂ (y ⟨0, by omega⟩) < 0 := by nlinarith
        have q1 := pos_of_mul_neg_of_neg s01 q0
        have q2 := neg_of_mul_neg_of_pos s12 q1
        have q3 := pos_of_mul_neg_of_neg s23 q2
        have qb : N α₁ β₁ α₂ β₂ b < 0 := by nlinarith
        exact mul_neg_of_pos_of_neg q3 qb
      · have q0 : 0 < N α₁ β₁ α₂ β₂ (y ⟨0, by omega⟩) := by nlinarith
        have q1 := neg_of_mul_neg_of_pos s01 q0
        have q2 := pos_of_mul_neg_of_neg s12 q1
        have q3 := neg_of_mul_neg_of_pos s23 q2
        have qb : 0 < N α₁ β₁ α₂ β₂ b := by nlinarith
        exact mul_neg_of_neg_of_pos q3 qb
    exact hNa (N_eq_zero_of_four_sign_changes l01 l12 l23 (hb _) s01 s12 s23 s3b a)

theorem attains_of_empty (h : ∀ x, x ∉ mixed α₁ β₁ α₂ β₂) : Attains α₁ β₁ α₂ β₂ := by
  intro n y hy
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact attain_one_any α₁ β₁ α₂ β₂
  · exact absurd (hy.mem (i := 0) hn) (h _)

theorem two_of_unbounded (h0 : α₁ < 0 ∨ α₂ < 0) (h1 : β₁ < 0 ∨ β₂ < 0) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  obtain ⟨γ₁, γ₂, g1, g2, -, h⟩ := attain_two_of_unbounded h0 h1 0
  exact ⟨γ₁, γ₂, g1, g2, h⟩

/-- For a hump, a point where `ℓ > 0` lies before the turning point. -/
theorem lt_of_ℓ_pos {α β y : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : 0 < ℓ α β y) :
    y < α / (α + β) := by
  obtain ⟨-, -, hl⟩ := turning_point hα hβ
  by_contra hc
  rcases (not_lt.mp hc).eq_or_lt with h' | h'
  · rw [← h'] at h; linarith
  · have := ℓ_lt_of_sum_pos (add_pos hα hβ) h'; linarith

/-! ## Attainment, row by row -/

/-- Rows (a): two increasing or two decreasing terms, the mixed set is empty. -/
theorem attains_same_monotone (h : ∀ x, 0 < x → x < 1 → 0 < ℓ α₁ β₁ x * ℓ α₂ β₂ x) :
    Attains α₁ β₁ α₂ β₂ :=
  attains_of_empty fun x hx => by linarith [h x hx.1 hx.2.1, hx.2.2]

/-- **Row (d)**: a decreasing plus an increasing term. -/
theorem attains_DI (hα₁ : α₁ < 0) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) :
    Attains α₁ β₁ α₂ β₂ := by
  have hl₁ : ∀ x, 0 < x → x < 1 → ℓ α₁ β₁ x < 0 := fun x a b => ℓ_neg_of_decreasing hα₁ hβ₁ a b
  have hl₂ : ∀ x, 0 < x → x < 1 → 0 < ℓ α₂ β₂ x := fun x a b => ℓ_pos_of_increasing hα₂ hβ₂ a b
  have hM := mixed_ordConnected_of_pos (α₁ := α₁) (β₁ := β₁) hl₂
  have two := two_of_unbounded (α₂ := α₂) (β₁ := β₁) (Or.inl hα₁) (Or.inr hβ₂)
  by_cases hδ : 0 ≤ α₁ * β₂ - α₂ * β₁
  · refine attains_of_one_sign hM (fun x hx z hz => mul_pos ?_ ?_) two
    · exact N_pos_of_sign hδ hx.1 hx.2.1 (hl₁ x hx.1 hx.2.1) (hl₂ x hx.1 hx.2.1)
    · exact N_pos_of_sign hδ hz.1 hz.2.1 (hl₁ z hz.1 hz.2.1) (hl₂ z hz.1 hz.2.1)
  intro n y hy
  have hN0 : 0 < N α₁ β₁ α₂ β₂ 0 := by
    rw [N_zero]; exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hα₁ hα₂) (by linarith)
  have hN1 : 0 < N α₁ β₁ α₂ β₂ 1 := by
    rw [N_one]; nlinarith [mul_neg_of_pos_of_neg hβ₁ hβ₂]
  have h3 := hy.le_three hM (a := 0) (b := 1) (fun i => (hy.2.1 i).1.1)
    (fun i => (hy.2.1 i).1.2.1) (mul_pos hN0 hN1)
  rcases le_or_gt n 1 with hn | hn
  · obtain ⟨γ₁, γ₂, g1, g2, h⟩ := two
    exact ⟨γ₁, γ₂, g1, g2, h.mono (by omega)⟩
  -- two points of opposite signs: `N < 0` somewhere
  have s01 := hy.alt hM (i := 0) (by omega)
  obtain ⟨x, hx, hNx⟩ : ∃ x ∈ mixed α₁ β₁ α₂ β₂, N α₁ β₁ α₂ β₂ x < 0 := by
    rcases lt_or_gt_of_ne (hy.ne (i := 0) (by omega)) with h | h
    · exact ⟨_, hy.mem _, h⟩
    · exact ⟨_, hy.mem _, neg_of_mul_neg_of_pos s01 h⟩
  obtain ⟨γ₁, γ₂, g1, g2, h⟩ := attain_decreasing_increasing_four hα₁ hβ₁ hα₂ hβ₂ hx.1 hx.2.1 hNx
  exact ⟨γ₁, γ₂, g1, g2, h.mono (by omega)⟩

/-- **Row (b)**: two valleys.  On the mixed set `N` has the sign of `δ`. -/
theorem attains_VV (hα₁ : α₁ < 0) (hβ₁ : β₁ < 0) (hα₂ : α₂ < 0) (hβ₂ : β₂ < 0) :
    Attains α₁ β₁ α₂ β₂ := by
  have hσ₁ : α₁ + β₁ < 0 := by linarith
  have hσ₂ : α₂ + β₂ < 0 := by linarith
  have key : ∀ x ∈ mixed α₁ β₁ α₂ β₂, 0 < N α₁ β₁ α₂ β₂ x * (α₁ * β₂ - α₂ * β₁) := by
    intro x hx
    obtain ⟨h0, h1, hm⟩ := hx
    have hw := ℓ_wronskian α₁ β₁ α₂ β₂ x
    rcases lt_trichotomy (ℓ α₁ β₁ x) 0 with p | p | p
    · have q := pos_of_mul_neg_of_neg hm p
      have hδ : 0 < α₁ * β₂ - α₂ * β₁ := by nlinarith
      exact mul_pos (N_pos_of_sign hδ.le h0 h1 p q) hδ
    · rw [p, zero_mul] at hm; exact absurd hm (lt_irrefl 0)
    · have q := neg_of_mul_neg_of_pos hm p
      have hδ : α₁ * β₂ - α₂ * β₁ < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg (N_neg_of_sign hδ.le h0 h1 p q) hδ
  refine attains_of_one_sign (mixed_ordConnected_of_sigma (by nlinarith)) (fun x hx z hz => ?_)
    (two_of_unbounded (Or.inl hα₁) (Or.inl hβ₁))
  have := mul_pos (key x hx) (key z hz)
  have e : N α₁ β₁ α₂ β₂ x * (α₁ * β₂ - α₂ * β₁) * (N α₁ β₁ α₂ β₂ z * (α₁ * β₂ - α₂ * β₁))
      = N α₁ β₁ α₂ β₂ x * N α₁ β₁ α₂ β₂ z * (α₁ * β₂ - α₂ * β₁) ^ 2 := by ring
  rw [e] at this
  exact pos_of_mul_pos_left this (sq_nonneg _)

/-- **Row (c)**: a valley plus an increasing term; `N > 0` on the mixed set. -/
theorem attains_VI (hα₁ : α₁ < 0) (hβ₁ : β₁ < 0) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) :
    Attains α₁ β₁ α₂ β₂ := by
  have hl₂ : ∀ x, 0 < x → x < 1 → 0 < ℓ α₂ β₂ x := fun x a b => ℓ_pos_of_increasing hα₂ hβ₂ a b
  have hδ : 0 ≤ α₁ * β₂ - α₂ * β₁ := by nlinarith [mul_pos_of_neg_of_neg hα₁ hβ₂]
  have pos : ∀ x ∈ mixed α₁ β₁ α₂ β₂, 0 < N α₁ β₁ α₂ β₂ x := fun x hx =>
    N_pos_of_sign hδ hx.1 hx.2.1
      (neg_of_mul_neg_of_pos (by rw [mul_comm]; exact hx.2.2) (hl₂ x hx.1 hx.2.1))
      (hl₂ x hx.1 hx.2.1)
  exact attains_of_one_sign (mixed_ordConnected_of_pos hl₂)
    (fun x hx z hz => mul_pos (pos x hx) (pos z hz)) (two_of_unbounded (Or.inl hα₁) (Or.inl hβ₁))

/-- **Row (e)**: two humps with `λ₁* < λ₂*`. -/
theorem attains_HH_lt (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hlt : α₁ / (α₁ + β₁) < α₂ / (α₂ + β₂)) : Attains α₁ β₁ α₂ β₂ := by
  obtain ⟨t1a, t1b, t1⟩ := turning_point hα₁ hβ₁
  obtain ⟨t2a, t2b, t2⟩ := turning_point hα₂ hβ₂
  have hσ₁ : 0 < α₁ + β₁ := add_pos hα₁ hβ₁
  have hσ₂ : 0 < α₂ + β₂ := add_pos hα₂ hβ₂
  have hM := mixed_ordConnected_of_sigma (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂)
    (mul_pos hσ₁ hσ₂).le
  -- on the mixed set, `ℓ₁ < 0 < ℓ₂`, between the two peaks
  have sgn : ∀ x ∈ mixed α₁ β₁ α₂ β₂, ℓ α₁ β₁ x < 0 ∧ 0 < ℓ α₂ β₂ x := by
    intro x hx
    rcases lt_trichotomy (ℓ α₁ β₁ x) 0 with p | p | p
    · exact ⟨p, pos_of_mul_neg_of_neg hx.2.2 p⟩
    · have := hx.2.2; rw [p, zero_mul] at this; exact absurd this (lt_irrefl 0)
    · have q := neg_of_mul_neg_of_pos hx.2.2 p
      have := lt_of_ℓ_pos hα₁ hβ₁ p
      have := lt_of_ℓ_neg hα₂ hβ₂ q
      linarith
  have hl₂τ : 0 < ℓ α₂ β₂ (α₁ / (α₁ + β₁)) := by
    have := ℓ_lt_of_sum_pos hσ₂ hlt (α := α₂); rwa [t2] at this
  have hδ : α₁ * β₂ - α₂ * β₁ < 0 := by
    have hw := ℓ_wronskian α₁ β₁ α₂ β₂ (α₁ / (α₁ + β₁))
    rw [t1, mul_zero, add_zero] at hw
    nlinarith
  have hNa : N α₁ β₁ α₂ β₂ (α₁ / (α₁ + β₁)) < 0 := by
    rw [N_of_ℓ₁_eq_zero t1]; exact mul_neg_of_neg_of_pos hδ (mul_pos t1a (by linarith))
  have hNb : N α₁ β₁ α₂ β₂ (α₂ / (α₂ + β₂)) < 0 := by
    rw [N_of_ℓ₂_eq_zero t2]; exact mul_neg_of_neg_of_pos hδ (mul_pos t2a (by linarith))
  intro n y hy
  have h3 := hy.le_three hM (fun i => lt_of_ℓ_neg hα₁ hβ₁ (sgn _ (hy.2.1 i).1).1)
    (fun i => lt_of_ℓ_pos hα₂ hβ₂ (sgn _ (hy.2.1 i).1).2) (mul_pos_of_neg_of_neg hNa hNb)
  rcases le_or_gt n 1 with hn | hn
  · obtain ⟨γ₁, γ₂, g1, g2, -, h⟩ := attain_two_humps_two hα₁ hβ₁ hα₂ hβ₂ 0
    exact ⟨γ₁, γ₂, g1, g2, h.mono (by omega)⟩
  have s01 := hy.alt hM (i := 0) (by omega)
  obtain ⟨x, hx, hNx⟩ : ∃ x ∈ mixed α₁ β₁ α₂ β₂, 0 < N α₁ β₁ α₂ β₂ x := by
    rcases lt_or_gt_of_ne (hy.ne (i := 0) (by omega)) with h | h
    · exact ⟨_, hy.mem _, pos_of_mul_neg_of_neg s01 h⟩
    · exact ⟨_, hy.mem _, h⟩
  obtain ⟨γ₁, γ₂, g1, g2, h⟩ := attain_two_humps_four hα₁ hβ₁ hα₂ hβ₂ hx.1 hx.2.1
    (sgn x hx).1 (sgn x hx).2 hNx
  exact ⟨γ₁, γ₂, g1, g2, h.mono (by omega)⟩

/-- **Row (f)**: a hump plus a valley with the peak before the bottom.  The chain has at most
one point after the bottom (sign rule) and at most two before the peak (concave rule). -/
theorem attains_HV_lt (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0) (hβ₂ : β₂ < 0)
    (hlt : α₁ / (α₁ + β₁) < α₂ / (α₂ + β₂)) : Attains α₁ β₁ α₂ β₂ := by
  obtain ⟨t1a, t1b, t1⟩ := turning_point hα₁ hβ₁
  obtain ⟨t2a, t2b, t2⟩ := turning_point_valley hα₂ hβ₂
  have hσ₁ : 0 < α₁ + β₁ := add_pos hα₁ hβ₁
  have hσ₂ : α₂ + β₂ < 0 := add_neg hα₂ hβ₂
  have hl₂τ : ℓ α₂ β₂ (α₁ / (α₁ + β₁)) < 0 := by
    have := ℓ_lt_of_sum_neg hσ₂ hlt (α := α₂); rwa [t2] at this
  have hδ : 0 < α₁ * β₂ - α₂ * β₁ := by
    have hw := ℓ_wronskian α₁ β₁ α₂ β₂ (α₁ / (α₁ + β₁))
    rw [t1, mul_zero, add_zero] at hw
    nlinarith
  intro n y hy
  suffices hn : n ≤ 3 by
    obtain ⟨γ₁, γ₂, g1, g2, h⟩ := attain_hump_valley hα₁ hβ₁ hα₂ hβ₂
    exact ⟨γ₁, γ₂, g1, g2, h.mono (by omega)⟩
  by_contra hc
  have l01 := hy.lt' (i := 0) (j := 1) (by omega) (by omega) one_pos
  have l12 := hy.lt' (i := 1) (j := 2) (by omega) (by omega) (by norm_num)
  have l23 := hy.lt' (i := 2) (j := 3) (by omega) (by omega) (by norm_num)
  obtain ⟨p0, -, -⟩ := hy.mem (i := 0) (by omega)
  obtain ⟨-, q3, -⟩ := hy.mem (i := 3) (by omega)
  obtain ⟨-, -, m2⟩ := hy.mem (i := 2) (by omega)
  set u := y ⟨0, by omega⟩
  set v := y ⟨1, by omega⟩
  set w := y ⟨2, by omega⟩
  set z := y ⟨3, by omega⟩
  rcases lt_trichotomy (ℓ α₁ β₁ w) 0 with p | p | p
  · -- after the bottom: `N > 0` at `w` and `z`, but the chain changes sign
    have q := pos_of_mul_neg_of_neg m2 p
    have hI : Icc w z ⊆ mixed α₁ β₁ α₂ β₂ := fun x hx => by
      have x0 : 0 < x := p0.trans (l01.trans (l12.trans_le hx.1))
      have x1 : x < 1 := hx.2.trans_lt q3
      have a : ℓ α₁ β₁ x < 0 := by
        rcases hx.1.eq_or_lt with h | h
        · rw [← h]; exact p
        · exact (ℓ_lt_of_sum_pos hσ₁ h).trans p
      have b : 0 < ℓ α₂ β₂ x := by
        rcases hx.1.eq_or_lt with h | h
        · rw [← h]; exact q
        · exact q.trans (ℓ_lt_of_sum_neg hσ₂ h)
      exact ⟨x0, x1, mul_neg_of_neg_of_pos a b⟩
    have hs := hy.2.2 ⟨2, by omega⟩ ⟨3, by omega⟩ rfl hI
    obtain ⟨-, -, mz⟩ := hI ⟨l23.le, le_rfl⟩
    have az : ℓ α₁ β₁ z < 0 := (ℓ_lt_of_sum_pos hσ₁ l23).trans p
    have bz : 0 < ℓ α₂ β₂ z := pos_of_mul_neg_of_neg mz az
    have := mul_pos (N_pos_of_sign hδ.le (p0.trans (l01.trans l12)) (l23.trans q3) p q)
      (N_pos_of_sign hδ.le (p0.trans (l01.trans (l12.trans l23))) q3 az bz)
    linarith
  · rw [p, zero_mul] at m2; exact absurd m2 (lt_irrefl 0)
  · -- before the peak: `φ'` is strictly decreasing, so `N` cannot change sign twice
    have q := neg_of_mul_neg_of_pos m2 p
    have pre : ∀ x, 0 < x → x ≤ w → 0 < ℓ α₁ β₁ x ∧ ℓ α₂ β₂ x < 0 := fun x hx hxw => by
      rcases hxw.eq_or_lt with h | h
      · rw [h]; exact ⟨p, q⟩
      · exact ⟨p.trans (ℓ_lt_of_sum_pos hσ₁ h), (ℓ_lt_of_sum_neg hσ₂ h).trans q⟩
    have w1 : w < 1 := l23.trans q3
    have hI : ∀ a b, 0 < a → b ≤ w → Icc a b ⊆ mixed α₁ β₁ α₂ β₂ := fun a b ha hb x hx =>
      ⟨ha.trans_le hx.1, (hx.2.trans hb).trans_lt w1,
        mul_neg_of_pos_of_neg (pre x (ha.trans_le hx.1) (hx.2.trans hb)).1
          (pre x (ha.trans_le hx.1) (hx.2.trans hb)).2⟩
    have s01 := hy.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl (hI u v p0 (l12.le))
    have s12 := hy.2.2 ⟨1, by omega⟩ ⟨2, by omega⟩ rfl (hI v w (p0.trans l01) le_rfl)
    -- `φ' N < 0` at each point
    have sg : ∀ x, 0 < x → x ≤ w → φ' α₁ β₁ α₂ β₂ x * N α₁ β₁ α₂ β₂ x ≤ 0 := fun x hx hxw => by
      have x1 : x < 1 := hxw.trans_lt w1
      obtain ⟨a, b⟩ := pre x hx hxw
      rw [φ'_eq_N hx x1 a.ne' b.ne]
      have hD : x * (1 - x) * (ℓ α₁ β₁ x * ℓ α₂ β₂ x) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hx (sub_pos.mpr x1)) (mul_neg_of_pos_of_neg a b)
      rw [div_mul_eq_mul_div]
      exact div_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hD.le
    have sgs : ∀ x, 0 < x → x ≤ w → N α₁ β₁ α₂ β₂ x ≠ 0 →
        φ' α₁ β₁ α₂ β₂ x * N α₁ β₁ α₂ β₂ x < 0 := fun x hx hxw hN => by
      have x1 : x < 1 := hxw.trans_lt w1
      obtain ⟨a, b⟩ := pre x hx hxw
      rw [φ'_eq_N hx x1 a.ne' b.ne]
      have hD : x * (1 - x) * (ℓ α₁ β₁ x * ℓ α₂ β₂ x) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hx (sub_pos.mpr x1)) (mul_neg_of_pos_of_neg a b)
      rw [div_mul_eq_mul_div]
      exact div_neg_of_pos_of_neg (mul_self_pos.mpr hN) hD
    have su := sgs u p0 (l01.trans l12).le (hy.ne (i := 0) (by omega))
    have sv := sgs v (p0.trans l01) l12.le (hy.ne (i := 1) (by omega))
    have sw := sgs w (p0.trans (l01.trans l12)) le_rfl (hy.ne (i := 2) (by omega))
    have hα : α₂ < α₁ := by linarith
    have hβ : β₂ < β₁ := by linarith
    have d1 := φ'_anti hα hβ hσ₁ hσ₂ hδ.le p0 l01 (l12.trans w1) (pre v (p0.trans l01) l12.le).1
      (pre v (p0.trans l01) l12.le).2
    have d2 := φ'_anti hα hβ hσ₁ hσ₂ hδ.le (p0.trans l01) l12 w1 p q
    clear sg
    rcases lt_or_gt_of_ne (hy.ne (i := 1) (by omega)) with h | h
    · have hu := pos_of_mul_neg_of_neg (by rw [mul_comm]; exact s01) h
      have a1 := pos_of_mul_neg_of_neg (by rw [mul_comm]; exact sv) h
      have a0 := neg_of_mul_neg_of_pos (by rw [mul_comm]; exact su) hu
      linarith
    · have hw := neg_of_mul_neg_of_pos s12 h
      have a1 := neg_of_mul_neg_of_pos (by rw [mul_comm]; exact sv) h
      have a2 := pos_of_mul_neg_of_neg (by rw [mul_comm]; exact sw) hw
      linarith

/-- **Row (g)**: a hump plus an increasing term.  `N(λ₁*) < 0 < N(1)`; a chain of length `3` or
`4` gives three zeros of `N` in `(λ₁*, 1)`, hence five zeros of `f`. -/
theorem attains_HI (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) :
    Attains α₁ β₁ α₂ β₂ := by
  have hl₂ : ∀ x, 0 < x → x < 1 → 0 < ℓ α₂ β₂ x := fun x a b => ℓ_pos_of_increasing hα₂ hβ₂ a b
  have hM := mixed_ordConnected_of_pos (α₁ := α₁) (β₁ := β₁) hl₂
  have hNτ := (N_signs_hump_increasingW hα₁ hβ₁ (IncreasingW.of_strict ⟨hα₂, hβ₂⟩)).1
  have hN1 : 0 < N α₁ β₁ α₂ β₂ 1 := by
    rw [N_one]; nlinarith [mul_neg_of_pos_of_neg hβ₁ hβ₂]
  intro n y hy
  have h4 := hy.le_four hM
  have after : ∀ i, α₁ / (α₁ + β₁) < y i := fun i => lt_of_ℓ_neg hα₁ hβ₁
    (neg_of_mul_neg_of_pos (by rw [mul_comm]; exact (hy.2.1 i).1.2.2)
      (hl₂ _ (hy.2.1 i).1.1 (hy.2.1 i).1.2.1))
  rcases le_or_gt n 2 with hn | hn
  · obtain ⟨γ₁, γ₂, g1, g2, h⟩ := attain_hump_increasing hα₁ hβ₁ hα₂ hβ₂
    exact ⟨γ₁, γ₂, g1, g2, h.mono (by omega)⟩
  have l01 := hy.lt' (i := 0) (j := 1) (by omega) (by omega) one_pos
  have l12 := hy.lt' (i := 1) (j := 2) (by omega) (by omega) (by norm_num)
  have s01 := hy.alt hM (i := 0) (by omega)
  have s12 := hy.alt hM (i := 1) (by omega)
  have q2 := (hy.mem (i := 2) (by omega)).2.1
  obtain ⟨w₁, w₂, w₃, h0, h12, h23, h3, z1, z2, z3⟩ : ∃ w₁ w₂ w₃, α₁ / (α₁ + β₁) < w₁ ∧
      w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧ N α₁ β₁ α₂ β₂ w₁ = 0 ∧ N α₁ β₁ α₂ β₂ w₂ = 0 ∧
      N α₁ β₁ α₂ β₂ w₃ = 0 := by
    rcases lt_or_gt_of_ne (hy.ne (i := 0) (by omega)) with h | h
    · have a1 := pos_of_mul_neg_of_neg s01 h
      have a2 := neg_of_mul_neg_of_pos s12 a1
      obtain ⟨w₁, b1, c1, d1⟩ := exists_N_zero_of_mul_neg l01 s01
      obtain ⟨w₂, b2, c2, d2⟩ := exists_N_zero_of_mul_neg l12 s12
      obtain ⟨w₃, b3, c3, d3⟩ := exists_N_zero_of_mul_neg q2 (mul_neg_of_neg_of_pos a2 hN1)
      exact ⟨w₁, w₂, w₃, (after _).trans b1, c1.trans b2, c2.trans b3, c3, d1, d2, d3⟩
    · obtain ⟨w₁, b1, c1, d1⟩ := exists_N_zero_of_mul_neg (after ⟨0, by omega⟩)
        (mul_neg_of_neg_of_pos hNτ h)
      obtain ⟨w₂, b2, c2, d2⟩ := exists_N_zero_of_mul_neg l01 s01
      obtain ⟨w₃, b3, c3, d3⟩ := exists_N_zero_of_mul_neg l12 s12
      exact ⟨w₁, w₂, w₃, b1, c1.trans b2, c2.trans b3, c3.trans q2, d1, d2, d3⟩
  obtain ⟨γ₁, γ₂, g1, g2, h⟩ := five_of_three_zeros hα₁ hβ₁ hα₂ hβ₂ h0 h12 h23 h3 z1 z2 z3
  exact ⟨γ₁, γ₂, g1, g2, h.mono (by omega)⟩

/-! ## Attainment for all sign patterns -/

theorem attains_HD (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0) (hβ₂ : 0 < β₂) :
    Attains α₁ β₁ α₂ β₂ :=
  (attains_HI hβ₁ hα₁ hβ₂ hα₂).reflect

theorem attains_VD (hα₁ : α₁ < 0) (hβ₁ : β₁ < 0) (hα₂ : α₂ < 0) (hβ₂ : 0 < β₂) :
    Attains α₁ β₁ α₂ β₂ :=
  (attains_VI hβ₁ hα₁ hβ₂ hα₂).reflect

theorem attains_HH (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0)) :
    Attains α₁ β₁ α₂ β₂ := by
  obtain ⟨t1a, t1b, t1⟩ := turning_point hα₁ hβ₁
  obtain ⟨-, -, t2⟩ := turning_point hα₂ hβ₂
  rcases lt_trichotomy (α₁ / (α₁ + β₁)) (α₂ / (α₂ + β₂)) with h | h | h
  · exact attains_HH_lt hα₁ hβ₁ hα₂ hβ₂ h
  · exact absurd ⟨t1, h ▸ t2⟩ (hcom _ t1a t1b)
  · exact (attains_HH_lt hα₂ hβ₂ hα₁ hβ₁ h).swap

theorem attains_HV (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0) (hβ₂ : β₂ < 0)
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0)) :
    Attains α₁ β₁ α₂ β₂ := by
  obtain ⟨t1a, t1b, t1⟩ := turning_point hα₁ hβ₁
  obtain ⟨-, -, t2⟩ := turning_point_valley hα₂ hβ₂
  rcases lt_trichotomy (α₁ / (α₁ + β₁)) (α₂ / (α₂ + β₂)) with h | h | h
  · exact attains_HV_lt hα₁ hβ₁ hα₂ hβ₂ h
  · exact absurd ⟨t1, h ▸ t2⟩ (hcom _ t1a t1b)
  · refine (attains_HV_lt hβ₁ hα₁ hβ₂ hα₂ ?_).reflect
    have e1 : β₁ / (β₁ + α₁) = 1 - α₁ / (α₁ + β₁) := by
      rw [add_comm β₁ α₁, eq_sub_iff_add_eq, ← add_div, add_comm β₁ α₁,
        div_self (add_pos hα₁ hβ₁).ne']
    have e2 : β₂ / (β₂ + α₂) = 1 - α₂ / (α₂ + β₂) := by
      rw [add_comm β₂ α₂, eq_sub_iff_add_eq, ← add_div, add_comm β₂ α₂,
        div_self (add_neg hα₂ hβ₂).ne]
    rw [e1, e2]; linarith

/-- **Theorem A, attainment**: for nonzero exponents without a common turning point, a chain
of length `n` gives coefficients with `n + 1` zeros. -/
theorem attains (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0)) :
    Attains α₁ β₁ α₂ β₂ := by
  have hcom' : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₂ β₂ x = 0 ∧ ℓ α₁ β₁ x = 0) :=
    fun x h0 h1 h => hcom x h0 h1 ⟨h.2, h.1⟩
  have inc : ∀ {α β x : ℝ}, 0 < α → β < 0 → 0 < x → x < 1 → 0 < ℓ α β x :=
    fun a b c d => ℓ_pos_of_increasing a b c d
  have dec : ∀ {α β x : ℝ}, α < 0 → 0 < β → 0 < x → x < 1 → ℓ α β x < 0 :=
    fun a b c d => ℓ_neg_of_decreasing a b c d
  rcases lt_or_gt_of_ne hα₁ with a1 | a1 <;> rcases lt_or_gt_of_ne hβ₁ with b1 | b1 <;>
    rcases lt_or_gt_of_ne hα₂ with a2 | a2 <;> rcases lt_or_gt_of_ne hβ₂ with b2 | b2
  -- term 1 a valley
  · exact attains_VV a1 b1 a2 b2
  · exact attains_VD a1 b1 a2 b2
  · exact attains_VI a1 b1 a2 b2
  · exact (attains_HV a2 b2 a1 b1 hcom').swap
  -- term 1 decreasing
  · exact (attains_VD a2 b2 a1 b1).swap
  · exact attains_same_monotone fun x h0 h1 => mul_pos_of_neg_of_neg (dec a1 b1 h0 h1)
      (dec a2 b2 h0 h1)
  · exact attains_DI a1 b1 a2 b2
  · exact (attains_HD a2 b2 a1 b1).swap
  -- term 1 increasing
  · exact (attains_VI a2 b2 a1 b1).swap
  · exact (attains_DI a2 b2 a1 b1).swap
  · exact attains_same_monotone fun x h0 h1 => mul_pos (inc a1 b1 h0 h1) (inc a2 b2 h0 h1)
  · exact (attains_HI a2 b2 a1 b1).swap
  -- term 1 a hump
  · exact attains_HV a1 b1 a2 b2 hcom
  · exact attains_HD a1 b1 a2 b2
  · exact attains_HI a1 b1 a2 b2
  · exact attains_HH a1 b1 a2 b2 hcom

/-- **Theorem A** (the exact maximum, with sign chains).  For nonzero exponents without a common
turning point, there are coefficients with at least `n + 1` zeros if and only if there is a
sign chain of length `n`.  So `max Z(f) = 1 + (the length of a longest chain) = 1 + k + r`. -/
theorem theorem_A (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0)) (n : ℕ) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (n + 1)) ↔
      ∃ y : Fin n → ℝ, IsChain α₁ β₁ α₂ β₂ y :=
  ⟨fun ⟨_, _, h1, h2, h⟩ => chain_of_zerosGE hα₁ hβ₁ hα₂ hβ₂ h1 h2 hcom h,
   fun ⟨y, hy⟩ => attains hα₁ hβ₁ hα₂ hβ₂ hcom n y hy⟩

end SignChar
