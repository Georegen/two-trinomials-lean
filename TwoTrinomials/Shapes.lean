module

public import TwoTrinomials.Attainment

@[expose] public section

/-!
# Theorem A and Proposition 5(b): attainment from the shape of `F_c`

With `c = log(γ₂/γ₁)` and `F_c = s₁ + e^c s₂`, `f = γ₁ F_c - 1`.  This file proves the
attainment of `1 + k + r` in all rows of the table, and the sufficiency in Proposition 5(b).

**Idea.** `F_c > 0` tends to `0` or `∞` at each end, according to the signs of the exponents
(`tendsto_F_zero_nhds`, `tendsto_F_zero_atTop`, `tendsto_F_one_nhds`, `tendsto_F_one_atTop`).
So for a lower bound on `Z(f)` it suffices to find a few points where `F_c` alternately lies above
and below a level `L` (`attain_of_levels`), and such points come from points where `F_c'` has a
given sign (`exists_F_gt`, `exists_F_lt`).  On the mixed set the sign of `F_c'` is that of
`±(c - φ)` (`crit_pos_iff`, `crit_neg_of_lt`, `crit_pos_of_lt'`), so it suffices to choose `c`
between two values of `φ`.  No solutions of `φ = c` are needed, and for `r ≤ 2` no comparison
of critical values:

* `F_c` from `0` to `∞`: one zero; falling somewhere: three (`attain_one`, `attain_three`).
* `F_c → ∞` at both ends: two zeros; rising at `y` and falling at a later `z`: four
  (`attain_two_top`, `attain_four_top`).  `F_c → 0` at both ends: two, resp. four zeros
  (`attain_two_zero`, `attain_four_zero`).
* Rows: (a) `attain_both_increasing`, `attain_both_decreasing`; (b)–(d) `attain_two_of_unbounded`;
  (d) with `N < 0` somewhere (`r = 2`): `attain_decreasing_increasing_four`; (e)
  `attain_two_humps_two`, and with `N > 0` somewhere in the mixed set (`r = 2`):
  `attain_two_humps_four`; (f) `attain_hump_valley`; (g) `attain_hump_increasing`,
  `attain_hump_decreasing`.
* **Five zeros** (`attain_five_of_local_min`): if `φ` has a strict local minimum `w` in the mixed
  set of a hump plus an increasing term, take `c` slightly above `c₀ = φ(w)`.  Points `p < w < q`
  with `F_{c₀}(p) > F_{c₀}(w) > F_{c₀}(q)` keep these inequalities for `c` near `c₀`, because
  `F_c(x) = F_{c₀}(x) + (e^c - e^{c₀}) s₂(x)`, and `F_c` rises at `w`.  This replaces the
  continuity argument for the critical points `ν₁ → m₁`, `ν₄ → m₄` in the paper.
* **Proposition 5(b), sufficiency** (`prop_five_b_sufficiency`, `five_of_three_zeros`): three
  zeros of `N` in `(λ₁*, 1)` give a strict local minimum of `φ` at the middle zero.  The
  assumption `σ₂ > σ₁` is not needed: `N(λ₁*) < 0` and the three zeros force a positive leading
  coefficient.

Theorem A as a single statement, with sign chains, is in `TwoTrinomials/TheoremA.lean`.
-/

open Real Set Filter Topology

namespace SignChar

variable {α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ}

/-- `F_c = s₁ + e^c s₂`, so that `f = γ₁ F_c - 1` for `γ₂ = γ₁ e^c`. -/
noncomputable def F (α₁ β₁ α₂ β₂ c x : ℝ) : ℝ := s α₁ β₁ x + exp c * s α₂ β₂ x

theorem F_pos (c : ℝ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < F α₁ β₁ α₂ β₂ c x :=
  add_pos (s_pos α₁ β₁ h0 h1) (mul_pos (exp_pos c) (s_pos α₂ β₂ h0 h1))

theorem f_one_exp (c x : ℝ) : f α₁ β₁ α₂ β₂ 1 (exp c) x = F α₁ β₁ α₂ β₂ c x - 1 := by
  simp only [f, F]; ring

/-! ## Limits of `s` and `F_c` at `0` and `1` -/

theorem tendsto_s_zero_nhds {α : ℝ} (β : ℝ) (hα : 0 < α) : Tendsto (s α β) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ α) (𝓝[>] 0) (𝓝 0) := by
    have := (continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto
    rw [zero_rpow hα.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => (1 - x) ^ β) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun x : ℝ => (1 - x) ^ β) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (show (1 : ℝ) - 0 ≠ 0 by norm_num))
    have := this.tendsto
    simp only [sub_zero, one_rpow] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := h1.mul h2
  rw [zero_mul] at this
  exact this

theorem tendsto_s_zero_atTop {α : ℝ} (β : ℝ) (hα : α < 0) : Tendsto (s α β) (𝓝[>] 0) atTop := by
  have h2 : Tendsto (fun x : ℝ => (1 - x) ^ β) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun x : ℝ => (1 - x) ^ β) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (show (1 : ℝ) - 0 ≠ 0 by norm_num))
    have := this.tendsto
    simp only [sub_zero, one_rpow] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact (tendsto_rpow_neg_nhdsGT_zero hα).atTop_mul_pos one_pos h2

theorem s_eq_reflect (α β x : ℝ) : s α β x = s β α (1 - x) := (s_reflect β α x).symm

theorem tendsto_s_one_nhds (α : ℝ) {β : ℝ} (hβ : 0 < β) : Tendsto (s α β) (𝓝[<] 1) (𝓝 0) := by
  have := (tendsto_s_zero_nhds α hβ).comp tendsto_one_sub_nhdsLT_one
  exact this.congr fun x => (s_eq_reflect α β x).symm

theorem tendsto_s_one_atTop (α : ℝ) {β : ℝ} (hβ : β < 0) : Tendsto (s α β) (𝓝[<] 1) atTop := by
  have := (tendsto_s_zero_atTop α hβ).comp tendsto_one_sub_nhdsLT_one
  exact this.congr fun x => (s_eq_reflect α β x).symm

/-- **`F_c → 0` at `0`** if both terms vanish there, `α₁, α₂ > 0`. -/
theorem tendsto_F_zero_nhds (c : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) (𝓝 0) := by
  have := (tendsto_s_zero_nhds β₁ hα₁).add ((tendsto_s_zero_nhds β₂ hα₂).const_mul (exp c))
  rw [mul_zero, add_zero] at this
  exact this

theorem tendsto_F_one_nhds (c : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) (𝓝 0) := by
  have := (tendsto_s_one_nhds α₁ hβ₁).add ((tendsto_s_one_nhds α₂ hβ₂).const_mul (exp c))
  rw [mul_zero, add_zero] at this
  exact this

/-- `F_c ≥ s₁` and `F_c ≥ e^c s₂` on `(0,1)`. -/
theorem F_ge (c : ℝ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    s α₁ β₁ x ≤ F α₁ β₁ α₂ β₂ c x ∧ exp c * s α₂ β₂ x ≤ F α₁ β₁ α₂ β₂ c x := by
  have := s_pos α₁ β₁ h0 h1
  have := mul_pos (exp_pos c) (s_pos α₂ β₂ h0 h1)
  simp only [F]; constructor <;> linarith

/-- **`F_c → ∞` at `0`** if one of the terms is unbounded there, `α₁ < 0` or `α₂ < 0`. -/
theorem tendsto_F_zero_atTop (c : ℝ) (h : α₁ < 0 ∨ α₂ < 0) :
    Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) atTop := by
  have ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with x h1 h2
    exact ⟨h1, h2⟩
  rcases h with h | h
  · exact tendsto_atTop_mono' _ (ev.mono fun x hx => (F_ge c hx.1 hx.2).1)
      (tendsto_s_zero_atTop β₁ h)
  · exact tendsto_atTop_mono' _ (ev.mono fun x hx => (F_ge c hx.1 hx.2).2)
      ((tendsto_s_zero_atTop β₂ h).const_mul_atTop (exp_pos c))

theorem tendsto_F_one_atTop (c : ℝ) (h : β₁ < 0 ∨ β₂ < 0) :
    Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) atTop := by
  have ev : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x ∧ x < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds one_pos), self_mem_nhdsWithin] with x h1 h2
    exact ⟨h1, h2⟩
  rcases h with h | h
  · exact tendsto_atTop_mono' _ (ev.mono fun x hx => (F_ge c hx.1 hx.2).1)
      (tendsto_s_one_atTop α₁ h)
  · exact tendsto_atTop_mono' _ (ev.mono fun x hx => (F_ge c hx.1 hx.2).2)
      ((tendsto_s_one_atTop α₂ h).const_mul_atTop (exp_pos c))


/-! ## From the shape of `F_c` to zeros of `f` -/

/-- `f` with `γ₁ = 1/L`, `γ₂ = e^c/L` is `(F_c - L)/L`. -/
theorem f_div_eq_F {L c x : ℝ} (hL : L ≠ 0) :
    f α₁ β₁ α₂ β₂ (1 / L) (exp c / L) x = (F α₁ β₁ α₂ β₂ c x - L) / L := by
  rw [f_div_eq hL, f_one_exp]; ring

/-- **Level crossings for `F_c`.** If `F_c - L` has alternating signs at `ν 0 < ⋯ < ν (m-1)`
and the opposite signs near `0` and `1`, then `γ₁ = 1/L`, `γ₂ = e^c/L` give `m + 1` zeros. -/
theorem attain_of_levels {c L : ℝ} (hL : 0 < L) {m : ℕ} (ν : ℕ → ℝ)
    (hν : ∀ i < m, 0 < ν i ∧ ν i < 1) (hmono : ∀ i, i + 1 < m → ν i < ν (i + 1)) {e : ℝ}
    (hs : ∀ i < m, 0 < (-1) ^ i * e * (F α₁ β₁ α₂ β₂ c (ν i) - L))
    (h0 : ∀ᶠ x in 𝓝[>] 0, 0 < -e * (F α₁ β₁ α₂ β₂ c x - L))
    (h1 : ∀ᶠ x in 𝓝[<] 1, 0 < (-1) ^ m * e * (F α₁ β₁ α₂ β₂ c x - L)) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (m + 1) := by
  refine ⟨1 / L, exp c / L, by positivity, by positivity, by ring,
    zerosGE_of_alternating (continuousOn_f _ _ _ _ _ _) ν hν hmono (e := e) ?_ ?_ ?_⟩
  · intro i hi
    rw [f_div_eq_F hL.ne', ← mul_div_assoc]; exact div_pos (hs i hi) hL
  · filter_upwards [h0] with x hx
    rw [f_div_eq_F hL.ne', ← mul_div_assoc]; exact div_pos hx hL
  · filter_upwards [h1] with x hx
    rw [f_div_eq_F hL.ne', ← mul_div_assoc]; exact div_pos hx hL

/-! ## Monotonicity at a point -/

/-- A positive derivative at `x` gives a larger value just to the right of `x`. -/
theorem exists_right_gt_of_hasDerivAt {g : ℝ → ℝ} {d x v : ℝ} (h : HasDerivAt g d x)
    (hd : 0 < d) (hxv : x < v) : ∃ z ∈ Ioo x v, g x < g z := by
  have h2 : ∀ᶠ z in 𝓝[>] x, 0 < slope g x z :=
    ((hasDerivAt_iff_tendsto_slope.mp h).mono_left
      (nhdsWithin_mono x (show Ioi x ⊆ {x}ᶜ from fun z hz => ne_of_gt hz))).eventually (lt_mem_nhds hd)
  obtain ⟨z, hz, hzx, hzv⟩ : ∃ z, 0 < slope g x z ∧ x < z ∧ z < v := by
    have : ∀ᶠ z in 𝓝[>] x, 0 < slope g x z ∧ x < z ∧ z < v := by
      filter_upwards [h2, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxv)] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact this.exists
  refine ⟨z, ⟨hzx, hzv⟩, ?_⟩
  rw [slope_def_field] at hz
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hzx)).mp hz)

/-- A negative derivative at `x` gives a smaller value just to the right of `x`. -/
theorem exists_right_lt_of_hasDerivAt {g : ℝ → ℝ} {d x v : ℝ} (h : HasDerivAt g d x)
    (hd : d < 0) (hxv : x < v) : ∃ z ∈ Ioo x v, g z < g x := by
  obtain ⟨z, hz, hgz⟩ := exists_right_gt_of_hasDerivAt h.neg (neg_pos.mpr hd) hxv
  exact ⟨z, hz, neg_lt_neg_iff.mp hgz⟩

/-- Where `F_c` rises (`crit > 0`), it is larger just to the right. -/
theorem exists_F_gt {c y v : ℝ} (h0 : 0 < y) (h1 : y < 1) (hyv : y < v)
    (h : 0 < crit α₁ β₁ α₂ β₂ 1 (exp c) y) :
    ∃ z ∈ Ioo y v, F α₁ β₁ α₂ β₂ c y < F α₁ β₁ α₂ β₂ c z := by
  obtain ⟨z, hz, hfz⟩ := exists_right_gt_of_hasDerivAt (hasDerivAt_f h0 h1)
    (div_pos h (mul_pos h0 (sub_pos.mpr h1))) hyv
  rw [f_one_exp, f_one_exp] at hfz
  exact ⟨z, hz, by linarith⟩

/-- Where `F_c` falls (`crit < 0`), it is smaller just to the right. -/
theorem exists_F_lt {c y v : ℝ} (h0 : 0 < y) (h1 : y < 1) (hyv : y < v)
    (h : crit α₁ β₁ α₂ β₂ 1 (exp c) y < 0) :
    ∃ z ∈ Ioo y v, F α₁ β₁ α₂ β₂ c z < F α₁ β₁ α₂ β₂ c y := by
  obtain ⟨z, hz, hfz⟩ := exists_right_lt_of_hasDerivAt (hasDerivAt_f h0 h1)
    (div_neg_of_neg_of_pos h (mul_pos h0 (sub_pos.mpr h1))) hyv
  rw [f_one_exp, f_one_exp] at hfz
  exact ⟨z, hz, by linarith⟩

/-- Where `N > 0` and `ℓ₁ < 0 < ℓ₂`, `φ` falls: it is smaller just to the right. -/
theorem exists_φ_lt_of_N_pos {x v : ℝ} (h0 : 0 < x) (h1 : x < 1) (hxv : x < v)
    (hl₁ : ℓ α₁ β₁ x < 0) (hl₂ : 0 < ℓ α₂ β₂ x) (hN : 0 < N α₁ β₁ α₂ β₂ x) :
    ∃ z ∈ Ioo x v, φ α₁ β₁ α₂ β₂ z < φ α₁ β₁ α₂ β₂ x := by
  refine exists_right_lt_of_hasDerivAt (hasDerivAt_φ h0 h1 hl₁.ne hl₂.ne') ?_ hxv
  rw [φ'_eq_N h0 h1 hl₁.ne hl₂.ne']
  exact div_neg_of_pos_of_neg hN (mul_neg_of_pos_of_neg (mul_pos h0 (sub_pos.mpr h1))
    (mul_neg_of_neg_of_pos hl₁ hl₂))

/-- Where `N < 0` and `ℓ₁ < 0 < ℓ₂`, `φ` rises: it is larger just to the right. -/
theorem exists_φ_gt_of_N_neg {x v : ℝ} (h0 : 0 < x) (h1 : x < 1) (hxv : x < v)
    (hl₁ : ℓ α₁ β₁ x < 0) (hl₂ : 0 < ℓ α₂ β₂ x) (hN : N α₁ β₁ α₂ β₂ x < 0) :
    ∃ z ∈ Ioo x v, φ α₁ β₁ α₂ β₂ x < φ α₁ β₁ α₂ β₂ z := by
  refine exists_right_gt_of_hasDerivAt (hasDerivAt_φ h0 h1 hl₁.ne hl₂.ne') ?_ hxv
  rw [φ'_eq_N h0 h1 hl₁.ne hl₂.ne']
  exact div_pos_of_neg_of_neg hN (mul_neg_of_pos_of_neg (mul_pos h0 (sub_pos.mpr h1))
    (mul_neg_of_neg_of_pos hl₁ hl₂))

/-! ## Shapes of `F_c` and the number of zeros -/

/-- The points `x₀, x₁, x₂, x₃` as a sequence. -/
def pts (x₀ x₁ x₂ x₃ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then x₀ else if i = 1 then x₁ else if i = 2 then x₂ else x₃

/-- **One zero**: `F_c` from `0` to `∞` (e.g. two increasing terms). -/
theorem attain_one {c : ℝ} (h0 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) atTop) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1 := by
  refine attain_of_levels one_pos (m := 0) (fun _ => 1 / 2) (by simp) (by simp) (e := 1)
    (by simp) ?_ ?_
  · filter_upwards [(tendsto_order.1 h0).2 1 one_pos] with x hx; linarith
  · filter_upwards [h1.eventually_gt_atTop 1] with x hx; norm_num; linarith

/-- **One zero**: `F_c` from `∞` to `0` (e.g. two decreasing terms). -/
theorem attain_one' {c : ℝ} (h0 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) atTop)
    (h1 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) (𝓝 0)) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1 := by
  refine attain_of_levels one_pos (m := 0) (fun _ => 1 / 2) (by simp) (by simp) (e := -1)
    (by simp) ?_ ?_
  · filter_upwards [h0.eventually_gt_atTop 1] with x hx; linarith
  · filter_upwards [(tendsto_order.1 h1).2 1 one_pos] with x hx; norm_num; linarith

/-- **Two zeros**: `F_c → ∞` at both ends (e.g. if one term is a valley). -/
theorem attain_two_top {c : ℝ} (h0 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) atTop)
    (h1 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) atTop) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  have hp := F_pos (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) c
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = F α₁ β₁ α₂ β₂ c (1 / 2) + 1 := ⟨_, rfl⟩
  refine attain_of_levels (L := L) (by rw [hLd]; linarith) (m := 1) (fun _ => 1 / 2)
    (fun _ _ => ⟨by norm_num, by norm_num⟩) (by intro i hi; omega) (e := -1)
    (fun i hi => by interval_cases i; norm_num; linarith) ?_ ?_
  · filter_upwards [h0.eventually_gt_atTop L] with x hx; linarith
  · filter_upwards [h1.eventually_gt_atTop L] with x hx; norm_num; linarith

/-- **Two zeros**: `F_c → 0` at both ends (two humps). -/
theorem attain_two_zero {c : ℝ} (h0 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) (𝓝 0)) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  have hp := F_pos (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) c
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = F α₁ β₁ α₂ β₂ c (1 / 2) / 2 := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLd]; linarith
  refine attain_of_levels hL (m := 1) (fun _ => 1 / 2)
    (fun _ _ => ⟨by norm_num, by norm_num⟩) (by intro i hi; omega) (e := 1)
    (fun i hi => by interval_cases i; norm_num; linarith) ?_ ?_
  · filter_upwards [(tendsto_order.1 h0).2 L hL] with x hx; linarith
  · filter_upwards [(tendsto_order.1 h1).2 L hL] with x hx; norm_num; linarith

/-- **Three zeros**: `F_c` from `0` to `∞`, falling somewhere (a hump plus an increasing
term). -/
theorem attain_three {c y : ℝ} (h0 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) atTop) (hy0 : 0 < y) (hy1 : y < 1)
    (hy : crit α₁ β₁ α₂ β₂ 1 (exp c) y < 0) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 := by
  obtain ⟨z, hz, hFz⟩ := exists_F_lt hy0 hy1 hy1 hy
  have hp := F_pos (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) c (hy0.trans hz.1) hz.2
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (F α₁ β₁ α₂ β₂ c y + F α₁ β₁ α₂ β₂ c z) / 2 := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLd]; linarith
  refine attain_of_levels hL (m := 2) (pts y z z z) ?_ ?_ (e := 1) ?_ ?_ ?_
  · intro i hi; interval_cases i <;> norm_num [pts] <;> exact ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩
  · intro i hi; have hi' : i < 1 := by omega
    interval_cases i; norm_num [pts]; linarith [hz.1]
  · intro i hi; interval_cases i <;> norm_num [pts] <;> linarith
  · filter_upwards [(tendsto_order.1 h0).2 L hL] with x hx; linarith
  · filter_upwards [h1.eventually_gt_atTop L] with x hx; norm_num; linarith

/-- **Three zeros**: `F_c` from `∞` to `0`, rising somewhere (a hump plus a decreasing term). -/
theorem attain_three' {c y : ℝ} (h0 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) atTop)
    (h1 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) (𝓝 0)) (hy0 : 0 < y) (hy1 : y < 1)
    (hy : 0 < crit α₁ β₁ α₂ β₂ 1 (exp c) y) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 := by
  obtain ⟨z, hz, hFz⟩ := exists_F_gt hy0 hy1 hy1 hy
  have hp := F_pos (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) c hy0 hy1
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (F α₁ β₁ α₂ β₂ c y + F α₁ β₁ α₂ β₂ c z) / 2 := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLd]; linarith
  refine attain_of_levels hL (m := 2) (pts y z z z) ?_ ?_ (e := -1) ?_ ?_ ?_
  · intro i hi; interval_cases i <;> norm_num [pts] <;> exact ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩
  · intro i hi; have hi' : i < 1 := by omega
    interval_cases i; norm_num [pts]; linarith [hz.1]
  · intro i hi; interval_cases i <;> norm_num [pts] <;> linarith
  · filter_upwards [h0.eventually_gt_atTop L] with x hx; linarith
  · filter_upwards [(tendsto_order.1 h1).2 L hL] with x hx; norm_num; linarith

/-- Four zeros from three points: `F_c → ∞` at both ends and `F(x₀) < F(x₁) > F(x₂)`. -/
theorem attain_four_top_of_pts {c x₀ x₁ x₂ : ℝ} (h0 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) atTop)
    (h1 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) atTop) (hx₀ : 0 < x₀) (h01 : x₀ < x₁)
    (h12 : x₁ < x₂) (hx₂ : x₂ < 1) (hF01 : F α₁ β₁ α₂ β₂ c x₀ < F α₁ β₁ α₂ β₂ c x₁)
    (hF21 : F α₁ β₁ α₂ β₂ c x₂ < F α₁ β₁ α₂ β₂ c x₁) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  have hp := F_pos (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) c hx₀ (h01.trans (h12.trans hx₂))
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (max (F α₁ β₁ α₂ β₂ c x₀) (F α₁ β₁ α₂ β₂ c x₂) + F α₁ β₁ α₂ β₂ c x₁) / 2 := ⟨_, rfl⟩
  have m1 := le_max_left (F α₁ β₁ α₂ β₂ c x₀) (F α₁ β₁ α₂ β₂ c x₂)
  have m2 := le_max_right (F α₁ β₁ α₂ β₂ c x₀) (F α₁ β₁ α₂ β₂ c x₂)
  have m3 := max_lt hF01 hF21
  have hL : 0 < L := by rw [hLd]; linarith
  refine attain_of_levels hL (m := 3) (pts x₀ x₁ x₂ x₂) ?_ ?_ (e := -1) ?_ ?_ ?_
  · intro i hi; interval_cases i <;> norm_num [pts] <;> exact ⟨by linarith, by linarith⟩
  · intro i hi; have hi' : i < 2 := by omega
    interval_cases i <;> norm_num [pts] <;> linarith
  · intro i hi; interval_cases i <;> norm_num [pts] <;> linarith
  · filter_upwards [h0.eventually_gt_atTop L] with x hx; linarith
  · filter_upwards [h1.eventually_gt_atTop L] with x hx; norm_num; linarith

/-- Four zeros from three points: `F_c → 0` at both ends and `F(x₀) > F(x₁) < F(x₂)`. -/
theorem attain_four_zero_of_pts {c x₀ x₁ x₂ : ℝ} (h0 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) (𝓝 0)) (hx₀ : 0 < x₀) (h01 : x₀ < x₁)
    (h12 : x₁ < x₂) (hx₂ : x₂ < 1) (hF01 : F α₁ β₁ α₂ β₂ c x₁ < F α₁ β₁ α₂ β₂ c x₀)
    (hF21 : F α₁ β₁ α₂ β₂ c x₁ < F α₁ β₁ α₂ β₂ c x₂) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  have hp := F_pos (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) c (hx₀.trans h01) (h12.trans hx₂)
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (min (F α₁ β₁ α₂ β₂ c x₀) (F α₁ β₁ α₂ β₂ c x₂) + F α₁ β₁ α₂ β₂ c x₁) / 2 := ⟨_, rfl⟩
  have m1 := min_le_left (F α₁ β₁ α₂ β₂ c x₀) (F α₁ β₁ α₂ β₂ c x₂)
  have m2 := min_le_right (F α₁ β₁ α₂ β₂ c x₀) (F α₁ β₁ α₂ β₂ c x₂)
  have m3 := lt_min hF01 hF21
  have hL : 0 < L := by rw [hLd]; linarith
  refine attain_of_levels hL (m := 3) (pts x₀ x₁ x₂ x₂) ?_ ?_ (e := 1) ?_ ?_ ?_
  · intro i hi; interval_cases i <;> norm_num [pts] <;> exact ⟨by linarith, by linarith⟩
  · intro i hi; have hi' : i < 2 := by omega
    interval_cases i <;> norm_num [pts] <;> linarith
  · intro i hi; interval_cases i <;> norm_num [pts] <;> linarith
  · filter_upwards [(tendsto_order.1 h0).2 L hL] with x hx; linarith
  · filter_upwards [(tendsto_order.1 h1).2 L hL] with x hx; norm_num; linarith

/-- **Four zeros**: `F_c → ∞` at both ends, rising at `y` and falling at a later `z`. -/
theorem attain_four_top {c y z : ℝ} (h0 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) atTop)
    (h1 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) atTop) (hy0 : 0 < y) (hyz : y < z) (hz1 : z < 1)
    (hy : 0 < crit α₁ β₁ α₂ β₂ 1 (exp c) y) (hz : crit α₁ β₁ α₂ β₂ 1 (exp c) z < 0) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  obtain ⟨b, hb, hFb⟩ := exists_F_gt hy0 (hyz.trans hz1) hyz hy
  obtain ⟨d, hd, hFd⟩ := exists_F_lt (hy0.trans hyz) hz1 hz1 hz
  rcases le_or_gt (F α₁ β₁ α₂ β₂ c z) (F α₁ β₁ α₂ β₂ c b) with h | h
  · exact attain_four_top_of_pts h0 h1 hy0 hb.1 (hb.2.trans hd.1) hd.2 hFb (by linarith)
  · exact attain_four_top_of_pts h0 h1 hy0 hyz hd.1 hd.2 (by linarith) hFd

/-- **Four zeros**: `F_c → 0` at both ends, falling at `y` and rising at a later `z`. -/
theorem attain_four_zero {c y z : ℝ} (h0 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (F α₁ β₁ α₂ β₂ c) (𝓝[<] 1) (𝓝 0)) (hy0 : 0 < y) (hyz : y < z) (hz1 : z < 1)
    (hy : crit α₁ β₁ α₂ β₂ 1 (exp c) y < 0) (hz : 0 < crit α₁ β₁ α₂ β₂ 1 (exp c) z) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  obtain ⟨b, hb, hFb⟩ := exists_F_lt hy0 (hyz.trans hz1) hyz hy
  obtain ⟨d, hd, hFd⟩ := exists_F_gt (hy0.trans hyz) hz1 hz1 hz
  rcases le_or_gt (F α₁ β₁ α₂ β₂ c b) (F α₁ β₁ α₂ β₂ c z) with h | h
  · exact attain_four_zero_of_pts h0 h1 hy0 hb.1 (hb.2.trans hd.1) hd.2 hFb (by linarith)
  · exact attain_four_zero_of_pts h0 h1 hy0 hyz hd.1 hd.2 (by linarith) hFd

/-! ## Signs of `ℓ` near the ends -/

theorem eventually_ℓ_zero_pos {α β : ℝ} (h : 0 < α) : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < ℓ α β x := by
  have hc : Continuous (ℓ α β) := by unfold ℓ; fun_prop
  exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually (lt_mem_nhds (by simpa [ℓ] using h)))

theorem eventually_ℓ_zero_neg {α β : ℝ} (h : α < 0) : ∀ᶠ x in 𝓝[>] (0 : ℝ), ℓ α β x < 0 := by
  have hc : Continuous (ℓ α β) := by unfold ℓ; fun_prop
  exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually (gt_mem_nhds (by simpa [ℓ] using h)))

theorem eventually_ℓ_one_pos {α β : ℝ} (h : β < 0) : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < ℓ α β x := by
  have hc : Continuous (ℓ α β) := by unfold ℓ; fun_prop
  exact nhdsWithin_le_nhds ((hc.tendsto 1).eventually (lt_mem_nhds (by simp [ℓ]; linarith)))

theorem eventually_ℓ_one_neg {α β : ℝ} (h : 0 < β) : ∀ᶠ x in 𝓝[<] (1 : ℝ), ℓ α β x < 0 := by
  have hc : Continuous (ℓ α β) := by unfold ℓ; fun_prop
  exact nhdsWithin_le_nhds ((hc.tendsto 1).eventually (gt_mem_nhds (by simp [ℓ]; linarith)))

/-- Where `ℓ₁ > 0 > ℓ₂`, `F_c` rises where `φ > c`. -/
theorem crit_pos_of_lt' (c : ℝ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hl₁ : 0 < ℓ α₁ β₁ x)
    (hl₂ : ℓ α₂ β₂ x < 0) (h : c < φ α₁ β₁ α₂ β₂ x) : 0 < crit α₁ β₁ α₂ β₂ 1 (exp c) x := by
  rw [crit_eq_exp_sub c h0 h1 (mul_neg_of_pos_of_neg hl₁ hl₂)]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (s_pos α₂ β₂ h0 h1) hl₂)
    (sub_neg.mpr (exp_lt_exp.mpr h))

/-- A point of the part `ℓ₁ < 0 < ℓ₂` of the mixed set has a right neighbourhood in it. -/
theorem exists_mixed_right {x : ℝ} (h1 : x < 1) (hl₁ : ℓ α₁ β₁ x < 0) (hl₂ : 0 < ℓ α₂ β₂ x) :
    ∃ v, x < v ∧ v ≤ 1 ∧ ∀ z ∈ Ioo x v, ℓ α₁ β₁ z < 0 ∧ 0 < ℓ α₂ β₂ z := by
  have c1 : Continuous (ℓ α₁ β₁) := by unfold ℓ; fun_prop
  have c2 : Continuous (ℓ α₂ β₂) := by unfold ℓ; fun_prop
  have hev : {z | ℓ α₁ β₁ z < 0 ∧ 0 < ℓ α₂ β₂ z} ∈ 𝓝[>] x :=
    nhdsWithin_le_nhds (((c1.tendsto x).eventually (gt_mem_nhds hl₁)).and
      ((c2.tendsto x).eventually (lt_mem_nhds hl₂)))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨min u 1, lt_min hu h1, min_le_right _ _, fun z hz => hsub ⟨hz.1, hz.2.trans_le
    (min_le_left _ _)⟩⟩

/-! ## Theorem A, attainment, row by row -/

/-- **Row (a)**: two increasing terms, one zero. -/
theorem attain_both_increasing (hα₁ : 0 < α₁) (hβ₁ : β₁ < 0) (hα₂ : 0 < α₂) (_hβ₂ : β₂ < 0) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1 := by
  obtain ⟨γ₁, γ₂, h1, h2, -, h⟩ :=
    attain_one (tendsto_F_zero_nhds 0 hα₁ hα₂) (tendsto_F_one_atTop 0 (Or.inl hβ₁))
  exact ⟨γ₁, γ₂, h1, h2, h⟩

/-- **Row (a)**: two decreasing terms, one zero. -/
theorem attain_both_decreasing (hα₁ : α₁ < 0) (hβ₁ : 0 < β₁) (_hα₂ : α₂ < 0) (hβ₂ : 0 < β₂) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1 := by
  obtain ⟨γ₁, γ₂, h1, h2, -, h⟩ :=
    attain_one' (tendsto_F_zero_atTop 0 (Or.inl hα₁)) (tendsto_F_one_nhds 0 hβ₁ hβ₂)
  exact ⟨γ₁, γ₂, h1, h2, h⟩

/-- **Rows (b), (c), (d)**: if `F_c → ∞` at both ends, e.g. if term 1 is a valley, or a
decreasing plus an increasing term, then two zeros, for every ratio `γ₂/γ₁`. -/
theorem attain_two_of_unbounded (h0 : α₁ < 0 ∨ α₂ < 0) (h1 : β₁ < 0 ∨ β₂ < 0) (c : ℝ) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 :=
  attain_two_top (tendsto_F_zero_atTop c h0) (tendsto_F_one_atTop c h1)

/-- **Row (e)**: two humps, two zeros for every ratio `γ₂/γ₁`. -/
theorem attain_two_humps_two (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (c : ℝ) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 :=
  attain_two_zero (tendsto_F_zero_nhds c hα₁ hα₂) (tendsto_F_one_nhds c hβ₁ hβ₂)

/-- **Row (g)**: a hump plus an increasing term, three zeros. -/
theorem attain_hump_increasing (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 := by
  obtain ⟨y, hy0, hy1, hl₁, hl₂⟩ : ∃ y, 0 < y ∧ y < 1 ∧ ℓ α₁ β₁ y < 0 ∧ 0 < ℓ α₂ β₂ y := by
    have : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x ∧ x < 1 ∧ ℓ α₁ β₁ x < 0 ∧ 0 < ℓ α₂ β₂ x := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds one_pos), self_mem_nhdsWithin,
        eventually_ℓ_one_neg (α := α₁) hβ₁, eventually_ℓ_one_pos (α := α₂) hβ₂]
        with x h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    exact this.exists
  obtain ⟨γ₁, γ₂, h1, h2, -, h⟩ := attain_three (c := φ α₁ β₁ α₂ β₂ y - 1)
    (tendsto_F_zero_nhds _ hα₁ hα₂) (tendsto_F_one_atTop _ (Or.inr hβ₂)) hy0 hy1
    (crit_neg_of_lt _ hy0 hy1 hl₁ hl₂ (by linarith))
  exact ⟨γ₁, γ₂, h1, h2, h⟩

/-- **Row (g)**: a hump plus a decreasing term, three zeros. -/
theorem attain_hump_decreasing (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0) (hβ₂ : 0 < β₂) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 := by
  obtain ⟨y, hy0, hy1, hl₁, hl₂⟩ : ∃ y, 0 < y ∧ y < 1 ∧ 0 < ℓ α₁ β₁ y ∧ ℓ α₂ β₂ y < 0 := by
    have : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < 1 ∧ 0 < ℓ α₁ β₁ x ∧ ℓ α₂ β₂ x < 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos),
        eventually_ℓ_zero_pos (β := β₁) hα₁, eventually_ℓ_zero_neg (β := β₂) hα₂]
        with x h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    exact this.exists
  obtain ⟨γ₁, γ₂, h1, h2, -, h⟩ := attain_three' (c := φ α₁ β₁ α₂ β₂ y - 1)
    (tendsto_F_zero_atTop _ (Or.inr hα₂)) (tendsto_F_one_nhds _ hβ₁ hβ₂) hy0 hy1
    (crit_pos_of_lt' _ hy0 hy1 hl₁ hl₂ (by linarith))
  exact ⟨γ₁, γ₂, h1, h2, h⟩

/-- **Row (f)**: a hump plus a valley, four zeros. -/
theorem attain_hump_valley (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0) (hβ₂ : β₂ < 0) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  obtain ⟨y, hy0, hy1, hl₁, hl₂⟩ : ∃ y, 0 < y ∧ y < 1 / 2 ∧ 0 < ℓ α₁ β₁ y ∧ ℓ α₂ β₂ y < 0 := by
    have : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < 1 / 2 ∧ 0 < ℓ α₁ β₁ x ∧ ℓ α₂ β₂ x < 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_half_pos),
        eventually_ℓ_zero_pos (β := β₁) hα₁, eventually_ℓ_zero_neg (β := β₂) hα₂]
        with x h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    exact this.exists
  obtain ⟨z, hz0, hz1, hm₁, hm₂⟩ : ∃ z, 1 / 2 < z ∧ z < 1 ∧ ℓ α₁ β₁ z < 0 ∧ 0 < ℓ α₂ β₂ z := by
    have : ∀ᶠ x in 𝓝[<] (1 : ℝ), 1 / 2 < x ∧ x < 1 ∧ ℓ α₁ β₁ x < 0 ∧ 0 < ℓ α₂ β₂ x := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        self_mem_nhdsWithin, eventually_ℓ_one_neg (α := α₁) hβ₁,
        eventually_ℓ_one_pos (α := α₂) hβ₂] with x h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    exact this.exists
  set c := min (φ α₁ β₁ α₂ β₂ y) (φ α₁ β₁ α₂ β₂ z) - 1
  have e1 := min_le_left (φ α₁ β₁ α₂ β₂ y) (φ α₁ β₁ α₂ β₂ z)
  have e2 := min_le_right (φ α₁ β₁ α₂ β₂ y) (φ α₁ β₁ α₂ β₂ z)
  have hy1' : y < 1 := by linarith
  obtain ⟨γ₁, γ₂, h1, h2, -, h⟩ := attain_four_top (c := c)
    (tendsto_F_zero_atTop _ (Or.inr hα₂)) (tendsto_F_one_atTop _ (Or.inr hβ₂)) hy0
    (by linarith) hz1 (crit_pos_of_lt' _ hy0 hy1' hl₁ hl₂ (by linarith))
    (crit_neg_of_lt _ (by linarith) hz1 hm₁ hm₂ (by linarith))
  exact ⟨γ₁, γ₂, h1, h2, h⟩

/-- **Row (d) with `δ < 0`**: a decreasing plus an increasing term, four zeros if `N < 0`
somewhere in `(0,1)` (that is, if `N` has two sign changes there). -/
theorem attain_decreasing_increasing_four (hα₁ : α₁ < 0) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂)
    (hβ₂ : β₂ < 0) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hN : N α₁ β₁ α₂ β₂ x < 0) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  have hl₁ : ∀ y, 0 < y → y < 1 → ℓ α₁ β₁ y < 0 := fun y a b => ℓ_neg_of_decreasing hα₁ hβ₁ a b
  have hl₂ : ∀ y, 0 < y → y < 1 → 0 < ℓ α₂ β₂ y := fun y a b => ℓ_pos_of_increasing hα₂ hβ₂ a b
  obtain ⟨z, hz, hφz⟩ := exists_φ_gt_of_N_neg h0 h1 h1 (hl₁ x h0 h1) (hl₂ x h0 h1) hN
  have hz0 : 0 < z := h0.trans hz.1
  obtain ⟨γ₁, γ₂, g1, g2, -, h⟩ := attain_four_top
    (c := (φ α₁ β₁ α₂ β₂ x + φ α₁ β₁ α₂ β₂ z) / 2)
    (tendsto_F_zero_atTop _ (Or.inl hα₁)) (tendsto_F_one_atTop _ (Or.inr hβ₂)) h0 hz.1 hz.2
    ((crit_pos_iff _ h0 h1 (hl₁ x h0 h1) (hl₂ x h0 h1)).mpr (by linarith))
    (crit_neg_of_lt _ hz0 hz.2 (hl₁ z hz0 hz.2) (hl₂ z hz0 hz.2) (by linarith))
  exact ⟨γ₁, γ₂, g1, g2, h⟩

/-- **Row (e)**: two humps, four zeros if `N > 0` at a point of the mixed set where
`ℓ₁ < 0 < ℓ₂` (that is, if `N` has two sign changes there). -/
theorem attain_two_humps_four (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hl₁ : ℓ α₁ β₁ x < 0) (hl₂ : 0 < ℓ α₂ β₂ x)
    (hN : 0 < N α₁ β₁ α₂ β₂ x) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  obtain ⟨v, hxv, hv1, hv⟩ := exists_mixed_right h1 hl₁ hl₂
  obtain ⟨z, hz, hφz⟩ := exists_φ_lt_of_N_pos h0 h1 hxv hl₁ hl₂ hN
  have hz0 : 0 < z := h0.trans hz.1
  have hz1 : z < 1 := hz.2.trans_le hv1
  obtain ⟨γ₁, γ₂, g1, g2, -, h⟩ := attain_four_zero
    (c := (φ α₁ β₁ α₂ β₂ x + φ α₁ β₁ α₂ β₂ z) / 2)
    (tendsto_F_zero_nhds _ hα₁ hα₂) (tendsto_F_one_nhds _ hβ₁ hβ₂) h0 hz.1 hz1
    (crit_neg_of_lt _ h0 h1 hl₁ hl₂ (by linarith))
    ((crit_pos_iff _ hz0 hz1 (hv z hz).1 (hv z hz).2).mpr (by linarith))
  exact ⟨γ₁, γ₂, g1, g2, h⟩


/-! ## Five zeros: Proposition 5(b), sufficiency -/

/-- **Five zeros from a strict local minimum of `φ`.** Let `F_c → 0` at `0` and `F_c → ∞` at
`1` (a hump plus an increasing term), and let `p < w < q` lie where `ℓ₁ < 0 < ℓ₂`, with
`φ > φ(w)` on `(p,q)` except at `w`.  Then `F_{c₀}`, `c₀ = φ(w)`, falls strictly on `[p,q]`; for
`c` slightly above `c₀`, `F_c(p) > F_c(w) > F_c(q)` still holds, and `F_c` rises at `w`, so
`F_c(p), F_c(z) > F_c(w) > F_c(q)` for some `z ∈ (w,q)`, which gives five zeros. -/
theorem attain_five_of_local_min (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : β₁ < 0 ∨ β₂ < 0)
    {p w q : ℝ} (hp : 0 < p) (hpw : p < w) (hwq : w < q) (hq : q < 1)
    (hmix : ∀ x, p ≤ x → x ≤ q → ℓ α₁ β₁ x < 0 ∧ 0 < ℓ α₂ β₂ x)
    (hmin : ∀ x, p < x → x < q → x ≠ w → φ α₁ β₁ α₂ β₂ w < φ α₁ β₁ α₂ β₂ x) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5 := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = φ α₁ β₁ α₂ β₂ w := ⟨_, rfl⟩
  have hw0 : 0 < w := hp.trans hpw
  have hw1 : w < 1 := hwq.trans hq
  have A : f α₁ β₁ α₂ β₂ 1 (exp c₀) w < f α₁ β₁ α₂ β₂ 1 (exp c₀) p :=
    f_lt_of_crit_neg hp hpw hw1 fun x hx => crit_neg_of_lt c₀ (hp.trans hx.1) (hx.2.trans hw1)
      (hmix x hx.1.le (hx.2.trans hwq).le).1 (hmix x hx.1.le (hx.2.trans hwq).le).2
      (hc₀ ▸ hmin x hx.1 (hx.2.trans hwq) hx.2.ne)
  have B : f α₁ β₁ α₂ β₂ 1 (exp c₀) q < f α₁ β₁ α₂ β₂ 1 (exp c₀) w :=
    f_lt_of_crit_neg hw0 hwq hq fun x hx => crit_neg_of_lt c₀ (hw0.trans hx.1) (hx.2.trans hq)
      (hmix x (hpw.trans hx.1).le hx.2.le).1 (hmix x (hpw.trans hx.1).le hx.2.le).2
      (hc₀ ▸ hmin x (hpw.trans hx.1) hx.2 hx.1.ne')
  rw [f_one_exp, f_one_exp] at A B
  obtain ⟨D, hDd⟩ : ∃ D, D = min (F α₁ β₁ α₂ β₂ c₀ p - F α₁ β₁ α₂ β₂ c₀ w)
      (F α₁ β₁ α₂ β₂ c₀ w - F α₁ β₁ α₂ β₂ c₀ q) := ⟨_, rfl⟩
  have D1 : D ≤ F α₁ β₁ α₂ β₂ c₀ p - F α₁ β₁ α₂ β₂ c₀ w := hDd ▸ min_le_left _ _
  have D2 : D ≤ F α₁ β₁ α₂ β₂ c₀ w - F α₁ β₁ α₂ β₂ c₀ q := hDd ▸ min_le_right _ _
  have hD : 0 < D := hDd ▸ lt_min (by linarith) (by linarith)
  have hsw := s_pos α₂ β₂ hw0 hw1
  have hsq := s_pos α₂ β₂ (hw0.trans hwq) hq
  have hsp := s_pos α₂ β₂ hp (hpw.trans hw1)
  have hab : 0 < s α₂ β₂ w + s α₂ β₂ q := by linarith
  obtain ⟨t, htd⟩ : ∃ t, t = D / (2 * (s α₂ β₂ w + s α₂ β₂ q)) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htd]; positivity
  have htD : t * s α₂ β₂ w + t * s α₂ β₂ q = D / 2 := by
    rw [← mul_add, htd]; field_simp
  have ptp := mul_pos ht hsp
  have ptw := mul_pos ht hsw
  have ptq := mul_pos ht hsq
  have hc : exp (log (exp c₀ + t)) = exp c₀ + t := exp_log (by positivity)
  obtain ⟨c, hcd⟩ : ∃ c, c = log (exp c₀ + t) := ⟨_, rfl⟩
  rw [← hcd] at hc
  have hFc : ∀ x, F α₁ β₁ α₂ β₂ c x = F α₁ β₁ α₂ β₂ c₀ x + t * s α₂ β₂ x := fun x => by
    simp only [F, hc]; ring
  have P : F α₁ β₁ α₂ β₂ c w < F α₁ β₁ α₂ β₂ c p := by rw [hFc, hFc]; linarith
  have Q : F α₁ β₁ α₂ β₂ c q < F α₁ β₁ α₂ β₂ c w := by rw [hFc, hFc]; linarith
  have hcw : 0 < crit α₁ β₁ α₂ β₂ 1 (exp c) w :=
    (crit_pos_iff c hw0 hw1 (hmix w hpw.le hwq.le).1 (hmix w hpw.le hwq.le).2).mpr
      (hc₀ ▸ exp_lt_exp.mp (by rw [hc]; linarith))
  obtain ⟨z, hz, hFz⟩ := exists_F_gt hw0 hw1 hwq hcw
  have hpos := F_pos (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) c hw0 hw1
  obtain ⟨L, hLd⟩ : ∃ L, L = (F α₁ β₁ α₂ β₂ c w
      + min (F α₁ β₁ α₂ β₂ c p) (F α₁ β₁ α₂ β₂ c z)) / 2 := ⟨_, rfl⟩
  have m1 := min_le_left (F α₁ β₁ α₂ β₂ c p) (F α₁ β₁ α₂ β₂ c z)
  have m2 := min_le_right (F α₁ β₁ α₂ β₂ c p) (F α₁ β₁ α₂ β₂ c z)
  have m3 := lt_min P hFz
  have hL : 0 < L := by rw [hLd]; linarith
  obtain ⟨γ₁, γ₂, g1, g2, -, h⟩ := attain_of_levels (c := c) hL (m := 4) (pts p w z q)
    (by intro i hi; interval_cases i <;> norm_num [pts] <;>
          exact ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩)
    (by intro i hi; have hi' : i < 3 := by omega
        interval_cases i <;> norm_num [pts] <;> linarith [hz.1, hz.2]) (e := 1)
    (by intro i hi; interval_cases i <;> norm_num [pts] <;> linarith)
    (by filter_upwards [(tendsto_order.1 (tendsto_F_zero_nhds c hα₁ hα₂)).2 L hL] with x hx
        linarith)
    (by filter_upwards [(tendsto_F_one_atTop c hβ).eventually_gt_atTop L] with x hx
        norm_num; linarith)
  exact ⟨γ₁, γ₂, g1, g2, h⟩

/-- **Five zeros from three zeros of `N`** (Proposition 5(b), sufficiency, without assuming
`σ₂ > σ₁`). For a hump plus an increasing term, if `N` has three distinct zeros
`w₁ < w₂ < w₃` in `(λ₁*, 1)`, there are coefficients with five zeros.  Since
`N = N₃ (λ-w₁)(λ-w₂)(λ-w₃)` and `N(λ₁*) < 0`, the leading coefficient `N₃` is positive, so `φ`
falls on `[w₁,w₂]` and rises on `[w₂,w₃]`, and `w₂` is a strict local minimum of `φ`. -/
theorem five_of_three_zeros (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0)
    {w₁ w₂ w₃ : ℝ} (h0 : α₁ / (α₁ + β₁) < w₁) (h12 : w₁ < w₂)
    (h23 : w₂ < w₃) (h3 : w₃ < 1) (z₁ : N α₁ β₁ α₂ β₂ w₁ = 0) (z₂ : N α₁ β₁ α₂ β₂ w₂ = 0)
    (z₃ : N α₁ β₁ α₂ β₂ w₃ = 0) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5 := by
  obtain ⟨t0, t1, tl⟩ := turning_point hα₁ hβ₁
  have hσ₁ : 0 < α₁ + β₁ := add_pos hα₁ hβ₁
  have hw0 : 0 < w₁ := t0.trans h0
  have hl₁ : ∀ x, w₁ ≤ x → ℓ α₁ β₁ x < 0 := fun x hx => by
    have := ℓ_lt_of_sum_pos hσ₁ (h0.trans_le hx) (α := α₁); rwa [tl] at this
  have hl₂ : ∀ x, 0 < x → x < 1 → 0 < ℓ α₂ β₂ x := fun x a b => ℓ_pos_of_increasing hα₂ hβ₂ a b
  rw [N_cubic] at z₁ z₂ z₃
  have hfac : ∀ x, N α₁ β₁ α₂ β₂ x
      = N₃ α₁ β₁ α₂ β₂ * (x - w₁) * (x - w₂) * (x - w₃) := fun x => by
    rw [N_cubic]; exact cubic_eq_of_three_zeros h12 h23 z₁ z₂ z₃ x
  have hN₃ : 0 < N₃ α₁ β₁ α₂ β₂ := by
    have hτ := (N_signs_hump_increasingW hα₁ hβ₁ (IncreasingW.of_strict ⟨hα₂, hβ₂⟩)).1
    rw [hfac] at hτ
    have hP : (α₁ / (α₁ + β₁) - w₁) * (α₁ / (α₁ + β₁) - w₂) * (α₁ / (α₁ + β₁) - w₃) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    by_contra hc
    have := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hc) hP.le
    rw [← mul_assoc, ← mul_assoc] at this
    linarith
  have hcont : ∀ a b, w₁ ≤ a → b ≤ w₃ → ContinuousOn (φ α₁ β₁ α₂ β₂) (Icc a b) := fun a b ha hb =>
    continuousOn_φ (fun x hx => ⟨hw0.trans_le (ha.trans hx.1), hx.2.trans_lt (hb.trans_lt h3)⟩)
      fun x hx => ⟨(hl₁ x (ha.trans hx.1)).ne,
        (hl₂ x (hw0.trans_le (ha.trans hx.1)) (hx.2.trans_lt (hb.trans_lt h3))).ne'⟩
  have den : ∀ x, w₁ ≤ x → x < 1 → x * (1 - x) * (ℓ α₁ β₁ x * ℓ α₂ β₂ x) < 0 := fun x hx hx1 =>
    mul_neg_of_pos_of_neg (mul_pos (hw0.trans_le hx) (sub_pos.mpr hx1))
      (mul_neg_of_neg_of_pos (hl₁ x hx) (hl₂ x (hw0.trans_le hx) hx1))
  have anti : StrictAntiOn (φ α₁ β₁ α₂ β₂) (Icc w₁ w₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont _ _ le_rfl h23.le) fun x hx => ?_
    rw [interior_Icc] at hx
    have x0 : 0 < x := hw0.trans hx.1
    have x1 : x < 1 := hx.2.trans (h23.trans h3)
    rw [(hasDerivAt_φ x0 x1 (hl₁ x hx.1.le).ne (hl₂ x x0 x1).ne').deriv, φ'_eq_N x0 x1
      (hl₁ x hx.1.le).ne (hl₂ x x0 x1).ne']
    refine div_neg_of_pos_of_neg ?_ (den x hx.1.le x1)
    rw [hfac]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hN₃ (sub_pos.mpr hx.1))
      (sub_neg.mpr hx.2)) (sub_neg.mpr (hx.2.trans h23))
  have mono : StrictMonoOn (φ α₁ β₁ α₂ β₂) (Icc w₂ w₃) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont _ _ h12.le le_rfl) fun x hx => ?_
    rw [interior_Icc] at hx
    have x0 : 0 < x := hw0.trans (h12.trans hx.1)
    have x1 : x < 1 := hx.2.trans h3
    rw [(hasDerivAt_φ x0 x1 (hl₁ x (h12.trans hx.1).le).ne (hl₂ x x0 x1).ne').deriv, φ'_eq_N x0 x1
      (hl₁ x (h12.trans hx.1).le).ne (hl₂ x x0 x1).ne']
    refine div_pos_of_neg_of_neg ?_ (den x (h12.trans hx.1).le x1)
    rw [hfac]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hN₃ (sub_pos.mpr (h12.trans hx.1)))
      (sub_pos.mpr hx.1)) (sub_neg.mpr hx.2)
  refine attain_five_of_local_min hα₁ hα₂ (Or.inr hβ₂) hw0 h12 h23 h3
    (fun x hx1 hx3 => ⟨hl₁ x hx1, hl₂ x (hw0.trans_le hx1) (hx3.trans_lt h3)⟩)
    fun x hx1 hx3 hxw => ?_
  rcases lt_or_gt_of_ne hxw with h | h
  · exact anti ⟨hx1.le, h.le⟩ ⟨h12.le, le_rfl⟩ h
  · exact mono ⟨le_rfl, h23.le⟩ ⟨h.le, hx3.le⟩ h

/-- **Proposition 5(b), sufficiency.** For a hump plus an increasing term with `σ₂ > σ₁`, if `N`
has three distinct zeros `w₁ < w₂ < w₃` in `(λ₁*, 1)`, there are coefficients with five zeros.
The assumption `σ₂ > σ₁` is not needed (`five_of_three_zeros`): three such zeros force it. -/
theorem prop_five_b_sufficiency (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0)
    (_hσ : α₁ + β₁ < α₂ + β₂) {w₁ w₂ w₃ : ℝ} (h0 : α₁ / (α₁ + β₁) < w₁) (h12 : w₁ < w₂)
    (h23 : w₂ < w₃) (h3 : w₃ < 1) (z₁ : N α₁ β₁ α₂ β₂ w₁ = 0) (z₂ : N α₁ β₁ α₂ β₂ w₂ = 0)
    (z₃ : N α₁ β₁ α₂ β₂ w₃ = 0) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5 :=
  five_of_three_zeros hα₁ hβ₁ hα₂ hβ₂ h0 h12 h23 h3 z₁ z₂ z₃

/-! ## Theorem A in the rows with `1 + k + r` fixed by the signs -/

/-- `Z(f) ≥ n` as a statement about the zero set. -/
theorem ZerosGE.le_encard {g : ℝ → ℝ} {n : ℕ} (h : ZerosGE g n) :
    (n : ℕ∞) ≤ {x : ℝ | 0 < x ∧ x < 1 ∧ g x = 0}.encard := by
  obtain ⟨t, ht, hz⟩ := h
  calc (n : ℕ∞) = (t : Set ℝ).encard := by rw [Set.encard_coe_eq_coe_finsetCard, ht]
    _ ≤ _ := Set.encard_le_encard fun x hx => hz x hx

/-- **Theorem A, row (a)**: two increasing terms, `max Z(f) = 1`. -/
theorem max_both_increasing (hα₁ : 0 < α₁) (hβ₁ : β₁ < 0) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1) ∧
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1 :=
  ⟨attain_both_increasing hα₁ hβ₁ hα₂ hβ₂, fun _ _ h1 h2 =>
    zerosLE_both_increasing hα₁ hβ₁ hα₂ hβ₂ h1 h2⟩

/-- **Theorem A, row (b)**: two valleys, `max Z(f) = 2`. -/
theorem max_two_valleys (hα₁ : α₁ < 0) (hβ₁ : β₁ < 0) (hα₂ : α₂ < 0) (hβ₂ : β₂ < 0) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  obtain ⟨γ₁, γ₂, h1, h2, -, h⟩ := attain_two_of_unbounded (α₂ := α₂) (β₂ := β₂)
    (Or.inl hα₁) (Or.inl hβ₁) 0
  exact ⟨⟨γ₁, γ₂, h1, h2, h⟩, fun _ _ h1 h2 => zerosLE_two_valleys hα₁ hβ₁ hα₂ hβ₂ h1 h2⟩

/-- **Theorem A, row (c)** with a decreasing term: `max Z(f) = 2`. -/
theorem max_valley_decreasing (hα₁ : α₁ < 0) (hβ₁ : β₁ < 0) (hα₂ : α₂ < 0) (hβ₂ : 0 < β₂) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  obtain ⟨γ₁, γ₂, h1, h2, -, h⟩ := attain_two_of_unbounded (α₂ := α₂) (β₂ := β₂)
    (Or.inl hα₁) (Or.inl hβ₁) 0
  exact ⟨⟨γ₁, γ₂, h1, h2, h⟩, fun _ _ h1 h2 => zerosLE_valley_decreasing hα₁ hβ₁ hα₂ hβ₂ h1 h2⟩

/-- **Theorem A, row (f)**: a hump plus a valley, `max Z(f) = 4`. -/
theorem max_hump_valley (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0) (hβ₂ : β₂ < 0) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4) ∧
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 :=
  ⟨attain_hump_valley hα₁ hβ₁ hα₂ hβ₂, fun _ _ h1 h2 => zerosLE_hump_valley hα₁ hβ₁ hα₂ hβ₂ h1 h2⟩

/-- **Theorem A, row (g) with `σ₂ ≤ σ₁`**: a hump plus an increasing term, `max Z(f) = 3`. -/
theorem max_hump_increasing_three (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0)
    (hσ : α₂ + β₂ ≤ α₁ + β₁) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3) ∧
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 :=
  ⟨attain_hump_increasing hα₁ hβ₁ hα₂ hβ₂, fun _ _ h1 h2 =>
    zerosLE_hump_increasing_three hα₁ hβ₁ hα₂ hβ₂ h1 h2 hσ⟩

/-- **Theorem A, row (g) with `σ₂ ≤ σ₁`**: a hump plus a decreasing term, `max Z(f) = 3`. -/
theorem max_hump_decreasing_three (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0) (hβ₂ : 0 < β₂)
    (hσ : α₂ + β₂ ≤ α₁ + β₁) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3) ∧
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 :=
  ⟨attain_hump_decreasing hα₁ hβ₁ hα₂ hβ₂, fun _ _ h1 h2 =>
    zerosLE_hump_decreasing_three hα₁ hβ₁ hα₂ hβ₂ h1 h2 hσ⟩

/-- **Proposition 5(b)**: for a hump plus an increasing term, there are coefficients with
exactly five zeros if and only if `N` has three distinct zeros in `(λ₁*, 1)`. (The paper's
former hypothesis `σ₂ > σ₁` is not needed: both sides imply it.) -/
theorem prop_five_b (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧
      {x : ℝ | 0 < x ∧ x < 1 ∧ f α₁ β₁ α₂ β₂ γ₁ γ₂ x = 0}.encard = 5) ↔
    ∃ w₁ w₂ w₃, α₁ / (α₁ + β₁) < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧
      N α₁ β₁ α₂ β₂ w₁ = 0 ∧ N α₁ β₁ α₂ β₂ w₂ = 0 ∧ N α₁ β₁ α₂ β₂ w₃ = 0 := by
  constructor
  · rintro ⟨γ₁, γ₂, h1, h2, h⟩
    refine (prop_five_b_necessity hα₁ hβ₁ hα₂ hβ₂ h1 h2 ?_).2
    obtain ⟨T, hT, hTc⟩ := Set.exists_subset_encard_eq h.ge
    have hfin : T.Finite := Set.finite_of_encard_eq_coe hTc
    refine ⟨hfin.toFinset, ?_, fun x hx => hT (hfin.mem_toFinset.mp hx)⟩
    have : (hfin.toFinset.card : ℕ∞) = ((5 : ℕ) : ℕ∞) := by
      rw [← hfin.encard_eq_coe_toFinset_card, hTc]; rfl
    exact_mod_cast this
  · rintro ⟨w₁, w₂, w₃, h0, h12, h23, h3, z₁, z₂, z₃⟩
    obtain ⟨γ₁, γ₂, g1, g2, h⟩ :=
      five_of_three_zeros hα₁ hβ₁ hα₂ hβ₂ h0 h12 h23 h3 z₁ z₂ z₃
    exact ⟨γ₁, γ₂, g1, g2, le_antisymm (zerosLE_hump_increasing hα₁ hβ₁ hα₂ hβ₂ g1 g2).encard_le
      h.le_encard⟩

end SignChar
