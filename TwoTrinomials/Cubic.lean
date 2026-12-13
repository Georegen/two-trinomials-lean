module

public import TwoTrinomials.Method

@[expose] public section

/-!
# Two sign-characteristic functions: the rows that need the cubic `N`

This file completes the formalization of the table for `f = γ₁ s₁ + γ₂ s₂ - 1` by the rows whose
proof uses the **cubic rule**: the number of critical points of `f` on an interval where
`ℓ₁ ℓ₂ ≠ 0` is at most one more than the number of zeros of the cubic `N` there.

* `cubic_eq_of_three_zeros`, `quad_eq_of_two_zeros`: a cubic (quadratic) with three (two)
  distinct zeros is the product of the linear factors; signs at two points then decide.
* `exists_N_zero`: one step of the cubic rule (Rolle's theorem for `φ`).
* Row (d), any `δ`: `zerosLE_decreasing_increasing_four`.
* Row (e): `zerosLE_two_humps`.
* Row (g): `zerosLE_hump_increasingW` (five zeros) and `zerosLE_hump_increasing_threeW`
  (three zeros if `σ₂ ≤ σ₁`, i.e. `α₂ + β₂ ≤ α₁ + β₁`), and the mirror statements
  for a decreasing term.  They are proved for monotone terms with possibly one zero exponent
  (`IncreasingW`, `DecreasingW`); the statements for nonzero exponents follow in one line.
  The second condition for the bound three, `β₁ ≥ 1` (Proposition 5(a) of the paper), is in
  `FiniteSlope.lean`.
* `zerosLE_of_mixed_empty`, `_one`, `_two`: Proposition "a computable bound" of the paper.
* `table`: Theorem 1 of the paper, one implication per row.
-/

open Real Set

namespace SignChar

/-! ## Cubics and quadratics with many zeros -/

/-- A cubic with three zeros `w₁ < w₂ < w₃` is `A₃ (x - w₁) (x - w₂) (x - w₃)`. -/
theorem cubic_eq_of_three_zeros {A₃ A₂ A₁ A₀ w₁ w₂ w₃ : ℝ} (h12 : w₁ < w₂) (h23 : w₂ < w₃)
    (z₁ : A₃ * w₁ ^ 3 + A₂ * w₁ ^ 2 + A₁ * w₁ + A₀ = 0)
    (z₂ : A₃ * w₂ ^ 3 + A₂ * w₂ ^ 2 + A₁ * w₂ + A₀ = 0)
    (z₃ : A₃ * w₃ ^ 3 + A₂ * w₃ ^ 2 + A₁ * w₃ + A₀ = 0) (x : ℝ) :
    A₃ * x ^ 3 + A₂ * x ^ 2 + A₁ * x + A₀ = A₃ * (x - w₁) * (x - w₂) * (x - w₃) := by
  have d12 : A₃ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) + A₂ * (w₁ + w₂) + A₁ = 0 := by
    have h : (w₁ - w₂) * (A₃ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) + A₂ * (w₁ + w₂) + A₁) = 0 := by
      linear_combination z₁ - z₂
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h12.ne)
  have d13 : A₃ * (w₁ ^ 2 + w₁ * w₃ + w₃ ^ 2) + A₂ * (w₁ + w₃) + A₁ = 0 := by
    have h : (w₁ - w₃) * (A₃ * (w₁ ^ 2 + w₁ * w₃ + w₃ ^ 2) + A₂ * (w₁ + w₃) + A₁) = 0 := by
      linear_combination z₁ - z₃
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (h12.trans h23).ne)
  have e2 : A₃ * (w₁ + w₂ + w₃) + A₂ = 0 := by
    have h : (w₂ - w₃) * (A₃ * (w₁ + w₂ + w₃) + A₂) = 0 := by linear_combination d12 - d13
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h23.ne)
  linear_combination (x ^ 2 - (x - w₁) * (w₁ + w₂) - w₁ ^ 2) * e2 + (x - w₁) * d12 + z₁

/-- A quadratic with two zeros `w₁ < w₂` is `A₂ (x - w₁) (x - w₂)`. -/
theorem quad_eq_of_two_zeros {A₂ A₁ A₀ w₁ w₂ : ℝ} (h12 : w₁ < w₂)
    (z₁ : A₂ * w₁ ^ 2 + A₁ * w₁ + A₀ = 0) (z₂ : A₂ * w₂ ^ 2 + A₁ * w₂ + A₀ = 0) (x : ℝ) :
    A₂ * x ^ 2 + A₁ * x + A₀ = A₂ * (x - w₁) * (x - w₂) := by
  have d : A₂ * (w₁ + w₂) + A₁ = 0 := by
    have h : (w₁ - w₂) * (A₂ * (w₁ + w₂) + A₁) = 0 := by linear_combination z₁ - z₂
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h12.ne)
  linear_combination (x - w₁) * d + z₁

/-! ## The cubic `N` as a polynomial -/

/-- The coefficients of `N = N₃ x³ + N₂ x² + N₁ x + N₀`; here `σᵢ = αᵢ + βᵢ`. -/
def N₃ (α₁ β₁ α₂ β₂ : ℝ) : ℝ := -(((α₁ + β₁) - (α₂ + β₂)) * ((α₁ + β₁) * (α₂ + β₂)))
def N₂ (α₁ β₁ α₂ β₂ : ℝ) : ℝ := (α₁ - α₂) * ((α₁ + β₁) * (α₂ + β₂))
  + ((α₁ + β₁) - (α₂ + β₂)) * (α₁ * (α₂ + β₂) + α₂ * (α₁ + β₁)) - (α₁ * β₂ - α₂ * β₁)
def N₁ (α₁ β₁ α₂ β₂ : ℝ) : ℝ := -((α₁ - α₂) * (α₁ * (α₂ + β₂) + α₂ * (α₁ + β₁)))
  - ((α₁ + β₁) - (α₂ + β₂)) * (α₁ * α₂) + (α₁ * β₂ - α₂ * β₁)
set_option linter.unusedVariables false in
def N₀ (α₁ β₁ α₂ β₂ : ℝ) : ℝ := (α₁ - α₂) * (α₁ * α₂)

theorem N_cubic (α₁ β₁ α₂ β₂ x : ℝ) :
    N α₁ β₁ α₂ β₂ x = N₃ α₁ β₁ α₂ β₂ * x ^ 3 + N₂ α₁ β₁ α₂ β₂ * x ^ 2
      + N₁ α₁ β₁ α₂ β₂ * x + N₀ α₁ β₁ α₂ β₂ := by
  simp only [N, ℓ, N₃, N₂, N₁, N₀]; ring

/-- The cubic coefficient vanishes if `σ₂ = 0` or `σ₁ = σ₂`. -/
theorem N₃_eq_zero {α₁ β₁ α₂ β₂ : ℝ} (h : α₂ + β₂ = 0 ∨ α₁ + β₁ = α₂ + β₂) :
    N₃ α₁ β₁ α₂ β₂ = 0 := by
  rcases h with h | h <;> simp only [N₃, h] <;> ring

theorem continuous_N (α₁ β₁ α₂ β₂ : ℝ) : Continuous (N α₁ β₁ α₂ β₂) := by
  have : N α₁ β₁ α₂ β₂ = fun x => N₃ α₁ β₁ α₂ β₂ * x ^ 3 + N₂ α₁ β₁ α₂ β₂ * x ^ 2
      + N₁ α₁ β₁ α₂ β₂ * x + N₀ α₁ β₁ α₂ β₂ := funext (N_cubic α₁ β₁ α₂ β₂)
  rw [this]; fun_prop

variable {α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ}

/-! ## One step of the cubic rule -/

/-- **Cubic rule, one step**: between two critical points of `f`, in a region where `ℓ₁ ℓ₂ ≠ 0`,
the cubic `N` has a zero. -/
theorem exists_N_zero (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {u v : ℝ} (h0 : 0 < u) (huv : u < v)
    (h1 : v < 1) (hl₁ : ∀ x ∈ Icc u v, ℓ α₁ β₁ x ≠ 0) (hl₂ : ∀ x ∈ Icc u v, ℓ α₂ β₂ x ≠ 0)
    (cu : crit α₁ β₁ α₂ β₂ γ₁ γ₂ u = 0) (cv : crit α₁ β₁ α₂ β₂ γ₁ γ₂ v = 0) :
    ∃ w, u < w ∧ w < v ∧ N α₁ β₁ α₂ β₂ w = 0 := by
  have hu : u ∈ Icc u v := left_mem_Icc.mpr huv.le
  have hv : v ∈ Icc u v := right_mem_Icc.mpr huv.le
  have eu := φ_eq_of_crit hγ₁ hγ₂ h0 (huv.trans h1) cu (hl₁ u hu) (hl₂ u hu)
  have ev := φ_eq_of_crit hγ₁ hγ₂ (h0.trans huv) h1 cv (hl₁ v hv) (hl₂ v hv)
  obtain ⟨z, hz1, hz2, hz0⟩ := exists_φ'_eq_zero h0 huv h1 hl₁ hl₂ (eu.trans ev.symm)
  have hzI : z ∈ Icc u v := ⟨hz1.le, hz2.le⟩
  have z0 : 0 < z := h0.trans hz1
  have z1 : z < 1 := hz2.trans h1
  rw [φ'_eq_N z0 z1 (hl₁ z hzI) (hl₂ z hzI)] at hz0
  have hden : z * (1 - z) * (ℓ α₁ β₁ z * ℓ α₂ β₂ z) ≠ 0 :=
    mul_ne_zero (mul_pos z0 (sub_pos.mpr z1)).ne' (mul_ne_zero (hl₁ z hzI) (hl₂ z hzI))
  exact ⟨z, hz1, hz2, (div_eq_zero_iff.mp hz0).resolve_right hden⟩

/-! ## Small tools -/

theorem ZerosLE.mono {g : ℝ → ℝ} {n m : ℕ} (h : ZerosLE g n) (hnm : n ≤ m) : ZerosLE g m :=
  fun t ht => (h t ht).trans hnm

theorem f_swap (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) :
    f α₁ β₁ α₂ β₂ γ₁ γ₂ = f α₂ β₂ α₁ β₁ γ₂ γ₁ := by
  funext x; simp only [f]; ring

/-- Exchanging the two terms does not change `f`. -/
theorem ZerosLE.swap {n : ℕ} (h : ZerosLE (f α₂ β₂ α₁ β₁ γ₂ γ₁) n) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) n := by
  rw [f_swap]; exact h

/-- The turning point `τ = α/(α+β)` of a hump (the paper writes `λ*`; `λ` is reserved in Lean):
`0 < τ < 1` and `ℓ(τ) = 0`. -/
theorem turning_point {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < α / (α + β) ∧ α / (α + β) < 1 ∧ ℓ α β (α / (α + β)) = 0 := by
  have hσ : 0 < α + β := add_pos hα hβ
  refine ⟨div_pos hα hσ, (div_lt_one hσ).mpr (by linarith), ?_⟩
  simp only [ℓ]; field_simp; ring

/-- For a hump, a point where `ℓ < 0` lies after the turning point. -/
theorem lt_of_ℓ_neg {α β y : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : ℓ α β y < 0) :
    α / (α + β) < y := by
  obtain ⟨-, -, hl⟩ := turning_point hα hβ
  by_contra hc
  rcases (not_lt.mp hc).eq_or_lt with h' | h'
  · rw [h'] at h; linarith
  · have := ℓ_lt_of_sum_pos (add_pos hα hβ) h'; linarith

/-- A cubic that is negative (or positive) at two points has no three zeros in between. -/
theorem cubic_three_zeros_contra {A₃ A₂ A₁ A₀ a b w₁ w₂ w₃ : ℝ} (ha : a < w₁) (h12 : w₁ < w₂)
    (h23 : w₂ < w₃) (hb : w₃ < b)
    (z₁ : A₃ * w₁ ^ 3 + A₂ * w₁ ^ 2 + A₁ * w₁ + A₀ = 0)
    (z₂ : A₃ * w₂ ^ 3 + A₂ * w₂ ^ 2 + A₁ * w₂ + A₀ = 0)
    (z₃ : A₃ * w₃ ^ 3 + A₂ * w₃ ^ 2 + A₁ * w₃ + A₀ = 0)
    (hab : 0 < (A₃ * a ^ 3 + A₂ * a ^ 2 + A₁ * a + A₀) * (A₃ * b ^ 3 + A₂ * b ^ 2 + A₁ * b + A₀)) :
    False := by
  rw [cubic_eq_of_three_zeros h12 h23 z₁ z₂ z₃ a, cubic_eq_of_three_zeros h12 h23 z₁ z₂ z₃ b] at hab
  have p : 0 < (w₁ - a) * (w₂ - a) * (w₃ - a) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have q : 0 < (b - w₁) * (b - w₂) * (b - w₃) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have : (A₃ * (a - w₁) * (a - w₂) * (a - w₃)) * (A₃ * (b - w₁) * (b - w₂) * (b - w₃))
      = -(A₃ ^ 2 * (((w₁ - a) * (w₂ - a) * (w₃ - a)) * ((b - w₁) * (b - w₂) * (b - w₃)))) := by
    ring
  rw [this] at hab
  nlinarith [mul_nonneg (sq_nonneg A₃) (mul_pos p q).le]

/-! ## Row (d): decreasing and increasing, any `δ` -/

/-- **Row (d)**: a decreasing term and an increasing term give at most three critical points, for
every sign of `δ`. (`N(0) > 0` and `N(1) > 0`, so `N` has no three zeros in `(0,1)`.) -/
theorem zerosLE_crit_decreasing_increasing (hα₁ : α₁ < 0) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂)
    (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) 3 := by
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  have h12 : e 1 < e 2 := he (by decide)
  have h23 : e 2 < e 3 := he (by decide)
  obtain ⟨p0, -, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  obtain ⟨p2, q2, c2⟩ := hz 2
  obtain ⟨-, q3, c3⟩ := hz 3
  have l1 : ∀ x, 0 < x → x < 1 → ℓ α₁ β₁ x ≠ 0 := fun x a b => (ℓ_neg_of_decreasing hα₁ hβ₁ a b).ne
  have l2 : ∀ x, 0 < x → x < 1 → ℓ α₂ β₂ x ≠ 0 := fun x a b => (ℓ_pos_of_increasing hα₂ hβ₂ a b).ne'
  obtain ⟨w₁, a1, b1, z1⟩ := exists_N_zero hγ₁ hγ₂ p0 h01 q1
    (fun x hx => l1 x (p0.trans_le hx.1) (hx.2.trans_lt q1))
    (fun x hx => l2 x (p0.trans_le hx.1) (hx.2.trans_lt q1)) c0 c1
  obtain ⟨w₂, a2, b2, z2⟩ := exists_N_zero hγ₁ hγ₂ p1 h12 q2
    (fun x hx => l1 x (p1.trans_le hx.1) (hx.2.trans_lt q2))
    (fun x hx => l2 x (p1.trans_le hx.1) (hx.2.trans_lt q2)) c1 c2
  obtain ⟨w₃, a3, b3, z3⟩ := exists_N_zero hγ₁ hγ₂ p2 h23 q3
    (fun x hx => l1 x (p2.trans_le hx.1) (hx.2.trans_lt q3))
    (fun x hx => l2 x (p2.trans_le hx.1) (hx.2.trans_lt q3)) c2 c3
  rw [N_cubic] at z1 z2 z3
  have n0 : 0 < N α₁ β₁ α₂ β₂ 0 := by
    rw [N_zero]; exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hα₁ hα₂) (by linarith)
  have n1 : 0 < N α₁ β₁ α₂ β₂ 1 := by
    rw [N_one]
    have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ₁ hβ₂) (show 0 < β₁ - β₂ by linarith)
    linarith
  rw [N_cubic] at n0 n1
  exact cubic_three_zeros_contra (a := 0) (b := 1) (p0.trans a1) (b1.trans a2) (b2.trans a3)
    (b3.trans q3) z1 z2 z3 (mul_pos n0 n1)

/-- **Row (d)**: a decreasing term plus an increasing term give at most four zeros. -/
theorem zerosLE_decreasing_increasing_four (hα₁ : α₁ < 0) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂)
    (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 :=
  (zerosLE_crit_decreasing_increasing hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂).f_of_crit

/-! ## Row (e): two humps -/

/-- Two humps with `δ < 0` (the first peak comes first): at every critical point the first hump
falls and the second rises. -/
theorem crit_signs_two_humps (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hδ : α₁ * β₂ - α₂ * β₁ < 0) {y : ℝ} (h0 : 0 < y) (h1 : y < 1)
    (hc : crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0) : ℓ α₁ β₁ y < 0 ∧ 0 < ℓ α₂ β₂ y := by
  have hw := ℓ_wronskian α₁ β₁ α₂ β₂ y
  rcases lt_trichotomy (ℓ α₁ β₁ y) 0 with h | h | h
  · exact ⟨h, (crit_ℓ₂ hγ₁ hγ₂ h0 h1 hc).2 h⟩
  · have h2 := crit_ℓ₂_eq_zero hγ₁ hγ₂ h0 h1 hc h
    rw [h, h2] at hw; linarith
  · have h2 := (crit_ℓ₂ hγ₁ hγ₂ h0 h1 hc).1 h
    nlinarith [mul_pos (add_pos hα₁ hβ₁) (neg_pos.mpr h2), mul_pos (add_pos hα₂ hβ₂) h]

/-- **Row (e)**, `δ < 0`: two humps have at most three critical points. `N` is negative at both
turning points, so it has no three zeros between them. -/
theorem zerosLE_crit_two_humps_of_neg (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hδ : α₁ * β₂ - α₂ * β₁ < 0) :
    ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) 3 := by
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  have h12 : e 1 < e 2 := he (by decide)
  have h23 : e 2 < e 3 := he (by decide)
  obtain ⟨p0, q0, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  obtain ⟨p2, q2, c2⟩ := hz 2
  obtain ⟨p3, q3, c3⟩ := hz 3
  have s0 := crit_signs_two_humps hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ hδ p0 q0 c0
  have s3 := crit_signs_two_humps hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ hδ p3 q3 c3
  have σ₁ := add_pos hα₁ hβ₁
  have σ₂ := add_pos hα₂ hβ₂
  -- on `[e 0, e 3]` the first hump falls and the second rises
  have l1 : ∀ x ∈ Icc (e 0) (e 3), ℓ α₁ β₁ x ≠ 0 := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h]; exact s0.1.ne
    · exact ((ℓ_lt_of_sum_pos σ₁ h).trans s0.1).ne
  have l2 : ∀ x ∈ Icc (e 0) (e 3), ℓ α₂ β₂ x ≠ 0 := by
    intro x hx
    rcases hx.2.eq_or_lt with h | h
    · rw [h]; exact s3.2.ne'
    · exact (s3.2.trans (ℓ_lt_of_sum_pos σ₂ h)).ne'
  have sub : ∀ {a b : ℝ}, e 0 ≤ a → b ≤ e 3 → Icc a b ⊆ Icc (e 0) (e 3) :=
    fun ha hb x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  obtain ⟨w₁, a1, b1, z1⟩ := exists_N_zero hγ₁ hγ₂ p0 h01 q1
    (fun x hx => l1 x (sub le_rfl (h12.trans h23).le hx))
    (fun x hx => l2 x (sub le_rfl (h12.trans h23).le hx)) c0 c1
  obtain ⟨w₂, a2, b2, z2⟩ := exists_N_zero hγ₁ hγ₂ p1 h12 q2
    (fun x hx => l1 x (sub h01.le h23.le hx)) (fun x hx => l2 x (sub h01.le h23.le hx)) c1 c2
  obtain ⟨w₃, a3, b3, z3⟩ := exists_N_zero hγ₁ hγ₂ p2 h23 q3
    (fun x hx => l1 x (sub (h01.trans h12).le le_rfl hx))
    (fun x hx => l2 x (sub (h01.trans h12).le le_rfl hx)) c2 c3
  -- the turning points lie outside `[e 0, e 3]`, and `N = δ x (1-x) < 0` there
  obtain ⟨t1a, t1b, t1⟩ := turning_point hα₁ hβ₁
  obtain ⟨t2a, t2b, t2⟩ := turning_point hα₂ hβ₂
  have lt1 : α₁ / (α₁ + β₁) < e 0 := lt_of_ℓ_neg hα₁ hβ₁ s0.1
  have lt2 : e 3 < α₂ / (α₂ + β₂) := by
    by_contra hc
    rcases (not_lt.mp hc).eq_or_lt with h | h
    · rw [h] at t2; linarith [s3.2]
    · have := ℓ_lt_of_sum_pos σ₂ h; linarith [s3.2]
  have n1 : N α₁ β₁ α₂ β₂ (α₁ / (α₁ + β₁)) < 0 := by
    rw [N_of_ℓ₁_eq_zero t1]; exact mul_neg_of_neg_of_pos hδ (mul_pos t1a (by linarith))
  have n2 : N α₁ β₁ α₂ β₂ (α₂ / (α₂ + β₂)) < 0 := by
    rw [N_of_ℓ₂_eq_zero t2]; exact mul_neg_of_neg_of_pos hδ (mul_pos t2a (by linarith))
  rw [N_cubic] at z1 z2 z3 n1 n2
  exact cubic_three_zeros_contra (lt1.trans a1) (b1.trans a2) (b2.trans a3) (b3.trans lt2)
    z1 z2 z3 (mul_pos_of_neg_of_neg n1 n2)

/-- **Row (e)**, equal turning points (`δ = 0`): two humps have at most one critical point. -/
theorem zerosLE_crit_two_humps_of_zero (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hδ : α₁ * β₂ - α₂ * β₁ = 0) :
    ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) 1 := by
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  have σ₁ := add_pos hα₁ hβ₁
  -- a critical point is a zero of `ℓ₁`, because `σ₁ ℓ₂ = σ₂ ℓ₁`
  have key : ∀ i, ℓ α₁ β₁ (e i) = 0 := by
    intro i
    obtain ⟨p, q, c⟩ := hz i
    have hw := ℓ_wronskian α₁ β₁ α₂ β₂ (e i)
    simp only [crit] at c
    have hpos : 0 < (α₁ + β₁) * (γ₁ * s α₁ β₁ (e i)) + (α₂ + β₂) * (γ₂ * s α₂ β₂ (e i)) :=
      add_pos (mul_pos σ₁ (mul_pos hγ₁ (s_pos α₁ β₁ p q)))
        (mul_pos (add_pos hα₂ hβ₂) (mul_pos hγ₂ (s_pos α₂ β₂ p q)))
    have hfac : ((α₁ + β₁) * (γ₁ * s α₁ β₁ (e i)) + (α₂ + β₂) * (γ₂ * s α₂ β₂ (e i)))
        * ℓ α₁ β₁ (e i) = 0 := by
      linear_combination (α₁ + β₁) * c + (γ₂ * s α₂ β₂ (e i)) * hw + (γ₂ * s α₂ β₂ (e i)) * hδ
    exact (mul_eq_zero.mp hfac).resolve_left hpos.ne'
  have := ℓ_lt_of_sum_pos σ₁ h01
  rw [key 0, key 1] at this
  exact lt_irrefl _ this

/-- **Row (e): two humps give at most four zeros.** -/
theorem zerosLE_two_humps (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  rcases lt_trichotomy (α₁ * β₂ - α₂ * β₁) 0 with h | h | h
  · exact (zerosLE_crit_two_humps_of_neg hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ h).f_of_crit
  · exact ((zerosLE_crit_two_humps_of_zero hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ h).f_of_crit).mono
      (by norm_num)
  · have h' : α₂ * β₁ - α₁ * β₂ < 0 := by linarith
    exact ((zerosLE_crit_two_humps_of_neg hα₂ hβ₂ hα₁ hβ₁ hγ₂ hγ₁ h').f_of_crit).swap

/-! ## Shapes -/

/-- The four shapes of a sign-characteristic function with nonzero exponents. -/
def Hump (α β : ℝ) : Prop := 0 < α ∧ 0 < β
def Valley (α β : ℝ) : Prop := α < 0 ∧ β < 0
def Increasing (α β : ℝ) : Prop := 0 < α ∧ β < 0
def Decreasing (α β : ℝ) : Prop := α < 0 ∧ 0 < β

/-- Increasing, with possibly one zero exponent: `α ≥ 0 ≥ β`, `(α, β) ≠ (0, 0)`. -/
def IncreasingW (α β : ℝ) : Prop := 0 ≤ α ∧ β ≤ 0 ∧ β < α
/-- Decreasing, with possibly one zero exponent: `α ≤ 0 ≤ β`, `(α, β) ≠ (0, 0)`. -/
def DecreasingW (α β : ℝ) : Prop := α ≤ 0 ∧ 0 ≤ β ∧ α < β

theorem IncreasingW.of_strict {α β : ℝ} (h : Increasing α β) : IncreasingW α β :=
  ⟨h.1.le, h.2.le, by linarith [h.1, h.2]⟩
theorem DecreasingW.of_strict {α β : ℝ} (h : Decreasing α β) : DecreasingW α β :=
  ⟨h.1.le, h.2.le, by linarith [h.1, h.2]⟩
theorem DecreasingW.swap {α β : ℝ} (h : DecreasingW α β) : IncreasingW β α := ⟨h.2.1, h.1, h.2.2⟩

/-- `ℓ = (α - β) x (1-x) + α (1-x)² - β x²`. -/
theorem ℓ_eq_sum (α β x : ℝ) :
    ℓ α β x = (α - β) * (x * (1 - x)) + α * (1 - x) * (1 - x) + (-β) * x * x := by
  simp only [ℓ]; ring

theorem ℓ_pos_of_increasingW {α β x : ℝ} (h : IncreasingW α β) (h0 : 0 < x) (h1 : x < 1) :
    0 < ℓ α β x := by
  obtain ⟨ha, hb, hab⟩ := h
  have h1' : 0 < 1 - x := sub_pos.mpr h1
  have k : 0 < (α - β) * (x * (1 - x)) := mul_pos (by linarith) (mul_pos h0 h1')
  have e1 : 0 ≤ α * (1 - x) * (1 - x) := mul_nonneg (mul_nonneg ha h1'.le) h1'.le
  have e2 : 0 ≤ (-β) * x * x := mul_nonneg (mul_nonneg (by linarith) h0.le) h0.le
  rw [ℓ_eq_sum]; linarith

theorem ℓ_neg_of_decreasingW {α β x : ℝ} (h : DecreasingW α β) (h0 : 0 < x) (h1 : x < 1) :
    ℓ α β x < 0 := by
  obtain ⟨ha, hb, hab⟩ := h
  have h1' : 0 < 1 - x := sub_pos.mpr h1
  have k : (α - β) * (x * (1 - x)) < 0 := mul_neg_of_neg_of_pos (by linarith) (mul_pos h0 h1')
  have e1 : α * (1 - x) * (1 - x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha h1'.le) h1'.le
  have e2 : (-β) * x * x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) h0.le) h0.le
  rw [ℓ_eq_sum]; linarith

/-! ## Row (g): hump and monotone term (one exponent of the monotone term may be zero) -/

/-- For a hump plus an increasing term, every critical point lies after the peak, where the hump
falls. -/
theorem crit_after_peakW (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₂ : IncreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {y : ℝ} (h0 : 0 < y) (h1 : y < 1)
    (hc : crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0) : ℓ α₁ β₁ y < 0 ∧ α₁ / (α₁ + β₁) < y := by
  have h := (crit_ℓ₁ hγ₁ hγ₂ h0 h1 hc).1 (ℓ_pos_of_increasingW h₂ h0 h1)
  exact ⟨h, lt_of_ℓ_neg hα₁ hβ₁ h⟩

/-- On an interval after a point where the hump falls, `ℓ₁ ℓ₂ ≠ 0`. -/
theorem ℓ_ne_afterW (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₂ : IncreasingW α₂ β₂) {u v : ℝ}
    (h0 : 0 < u) (h1 : v < 1) (hu : ℓ α₁ β₁ u < 0) :
    (∀ x ∈ Icc u v, ℓ α₁ β₁ x ≠ 0) ∧ (∀ x ∈ Icc u v, ℓ α₂ β₂ x ≠ 0) := by
  refine ⟨fun x hx => ?_, fun x hx => (ℓ_pos_of_increasingW h₂ (h0.trans_le hx.1)
    (hx.2.trans_lt h1)).ne'⟩
  rcases hx.1.eq_or_lt with h | h
  · rw [← h]; exact hu.ne
  · exact ((ℓ_lt_of_sum_pos (add_pos hα₁ hβ₁) h).trans hu).ne

theorem δ_neg_hump_increasingW (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₂ : IncreasingW α₂ β₂) :
    α₁ * β₂ - α₂ * β₁ < 0 := by
  obtain ⟨hα₂, hβ₂, hab⟩ := h₂
  rcases hβ₂.lt_or_eq with h | h
  · have := mul_neg_of_pos_of_neg hα₁ h
    have := mul_nonneg hα₂ hβ₁.le
    linarith
  · rw [h] at hab ⊢
    have := mul_pos hab hβ₁
    linarith

/-- `N < 0` at the peak `τ₁` and `N ≥ 0` at `1`. -/
theorem N_signs_hump_increasingW (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₂ : IncreasingW α₂ β₂) :
    N α₁ β₁ α₂ β₂ (α₁ / (α₁ + β₁)) < 0 ∧ 0 ≤ N α₁ β₁ α₂ β₂ 1 := by
  obtain ⟨t1a, t1b, t1⟩ := turning_point hα₁ hβ₁
  constructor
  · rw [N_of_ℓ₁_eq_zero t1]
    exact mul_neg_of_neg_of_pos (δ_neg_hump_increasingW hα₁ hβ₁ h₂)
      (mul_pos t1a (by linarith))
  · rw [N_one]
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ₁.le h₂.2.1)
      (show 0 ≤ β₁ - β₂ by linarith [h₂.2.1])
    linarith

/-- **Row (g)**: a hump plus an increasing term have at most four critical points (`N` is a
nonzero cubic, so it has at most three zeros). -/
theorem zerosLE_crit_hump_increasingW (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₂ : IncreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  have h12 : e 1 < e 2 := he (by decide)
  have h23 : e 2 < e 3 := he (by decide)
  have h34 : e 3 < e 4 := he (by decide)
  obtain ⟨p0, q0, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  obtain ⟨p2, q2, c2⟩ := hz 2
  obtain ⟨p3, q3, c3⟩ := hz 3
  obtain ⟨-, q4, c4⟩ := hz 4
  obtain ⟨s0, -⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p0 q0 c0
  obtain ⟨s1, -⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p1 q1 c1
  obtain ⟨s2, -⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p2 q2 c2
  obtain ⟨s3, lt⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p3 q3 c3
  have L0 := ℓ_ne_afterW hα₁ hβ₁ h₂ p0 q1 s0
  have L1 := ℓ_ne_afterW hα₁ hβ₁ h₂ p1 q2 s1
  have L2 := ℓ_ne_afterW hα₁ hβ₁ h₂ p2 q3 s2
  have L3 := ℓ_ne_afterW hα₁ hβ₁ h₂ p3 q4 s3
  obtain ⟨w₁, a1, b1, z1⟩ := exists_N_zero hγ₁ hγ₂ p0 h01 q1 L0.1 L0.2 c0 c1
  obtain ⟨w₂, a2, b2, z2⟩ := exists_N_zero hγ₁ hγ₂ p1 h12 q2 L1.1 L1.2 c1 c2
  obtain ⟨w₃, a3, b3, z3⟩ := exists_N_zero hγ₁ hγ₂ p2 h23 q3 L2.1 L2.2 c2 c3
  obtain ⟨w₄, a4, b4, z4⟩ := exists_N_zero hγ₁ hγ₂ p3 h34 q4 L3.1 L3.2 c3 c4
  obtain ⟨n1, -⟩ := N_signs_hump_increasingW hα₁ hβ₁ h₂
  have lt0 := (crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p0 q0 c0).2
  rw [N_cubic] at z1 z2 z3 z4 n1
  have fac := cubic_eq_of_three_zeros (b1.trans a2) (b2.trans a3) z1 z2 z3
  rw [fac] at z4 n1
  -- the cubic coefficient vanishes, so `N` would vanish everywhere
  have hA : N₃ α₁ β₁ α₂ β₂ = 0 := by
    have hp : 0 < (w₄ - w₁) * (w₄ - w₂) * (w₄ - w₃) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have : N₃ α₁ β₁ α₂ β₂ * ((w₄ - w₁) * (w₄ - w₂) * (w₄ - w₃)) = 0 := by linear_combination z4
    exact (mul_eq_zero.mp this).resolve_right hp.ne'
  rw [hA] at n1
  simp at n1

/-- **Row (g): a hump plus an increasing term give at most five zeros.** -/
theorem zerosLE_hump_increasingW (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₂ : IncreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5 :=
  (zerosLE_crit_hump_increasingW hα₁ hβ₁ h₂ hγ₁ hγ₂).f_of_crit

/-- **Row (g), auxiliary**: if `α₂ ≤ α₁`, or `α₂ + β₂ ≤ 0`, or `α₁ + β₁ = α₂ + β₂`, then a hump
plus an increasing term have at most two critical points. In the first two cases `N` has a zero
before the peak (if `α₂ ≤ α₁`, or if `α₂ + β₂ < 0`); if `α₂ + β₂ = 0` or `α₁ + β₁ = α₂ + β₂`,
then `N` is at most quadratic. -/
theorem zerosLE_crit_hump_increasing_twoW (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₂ : IncreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (h : α₂ ≤ α₁ ∨ α₂ + β₂ ≤ 0 ∨ α₁ + β₁ = α₂ + β₂) :
    ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  have h12 : e 1 < e 2 := he (by decide)
  obtain ⟨p0, q0, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  obtain ⟨-, q2, c2⟩ := hz 2
  obtain ⟨s0, lt0⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p0 q0 c0
  obtain ⟨s1, -⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p1 q1 c1
  have L0 := ℓ_ne_afterW hα₁ hβ₁ h₂ p0 q1 s0
  have L1 := ℓ_ne_afterW hα₁ hβ₁ h₂ p1 q2 s1
  obtain ⟨w₁, a1, b1, z1⟩ := exists_N_zero hγ₁ hγ₂ p0 h01 q1 L0.1 L0.2 c0 c1
  obtain ⟨w₂, a2, b2, z2⟩ := exists_N_zero hγ₁ hγ₂ p1 h12 q2 L1.1 L1.2 c1 c2
  obtain ⟨n1, n2⟩ := N_signs_hump_increasingW hα₁ hβ₁ h₂
  obtain ⟨t1a, t1b, t1⟩ := turning_point hα₁ hβ₁
  set τ₁ := α₁ / (α₁ + β₁) with hτ₁
  have w12 : w₁ < w₂ := b1.trans a2
  have lw : τ₁ < w₁ := lt0.trans a1
  have w2 : w₂ < 1 := b2.trans q2
  by_cases hA : N₃ α₁ β₁ α₂ β₂ = 0
  · -- `N` is at most quadratic: `N(τ₁) < 0 ≤ N(1)` leaves room for one zero only
    have hq : ∀ x, N α₁ β₁ α₂ β₂ x
        = N₂ α₁ β₁ α₂ β₂ * x ^ 2 + N₁ α₁ β₁ α₂ β₂ * x + N₀ α₁ β₁ α₂ β₂ := by
      intro x; rw [N_cubic, hA]; ring
    rw [hq] at z1 z2 n1 n2
    rw [quad_eq_of_two_zeros w12 z1 z2] at n1 n2
    have hp : 0 < (w₁ - τ₁) * (w₂ - τ₁) := mul_pos (by linarith) (by linarith)
    have hq' : 0 < (1 - w₁) * (1 - w₂) := mul_pos (by linarith) (by linarith)
    have e1 : N₂ α₁ β₁ α₂ β₂ * (τ₁ - w₁) * (τ₁ - w₂)
        = N₂ α₁ β₁ α₂ β₂ * ((w₁ - τ₁) * (w₂ - τ₁)) := by ring
    have e2 : N₂ α₁ β₁ α₂ β₂ * (1 - w₁) * (1 - w₂) = N₂ α₁ β₁ α₂ β₂ * ((1 - w₁) * (1 - w₂)) := by
      ring
    rw [e1] at n1; rw [e2] at n2
    have hn : N₂ α₁ β₁ α₂ β₂ < 0 := by
      by_contra hc
      have := mul_nonneg (not_lt.mp hc) hp.le; linarith
    have := mul_neg_of_neg_of_pos hn hq'; linarith
  · -- otherwise `N` has a zero `w₀ < τ₁`, found by the intermediate value theorem
    obtain ⟨w₀, hw₀, z0⟩ : ∃ w₀, w₀ < τ₁ ∧ N α₁ β₁ α₂ β₂ w₀ = 0 := by
      have hc := (continuous_N α₁ β₁ α₂ β₂).continuousOn (s := Icc (0 : ℝ) τ₁)
      rcases h with h | h | h
      · -- `α₂ ≤ α₁`: `N(0) ≥ 0 > N(τ₁)`
        have n0 : 0 ≤ N α₁ β₁ α₂ β₂ 0 := by
          rw [N_zero]; exact mul_nonneg (mul_nonneg hα₁.le h₂.1) (by linarith)
        obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc' t1a.le hc ⟨n1.le, n0⟩
        refine ⟨w, lt_of_le_of_ne hw.2 ?_, hwz⟩
        rintro rfl; linarith
      · -- `α₂ + β₂ ≤ 0`: `σ₂ = 0` makes `N` quadratic; for `σ₂ < 0`, `N(τ₂) > 0` at `τ₂ < 0`
        rcases h.eq_or_lt with h | h
        · exact absurd (N₃_eq_zero (Or.inl h)) hA
        · have hτ₂ : α₂ / (α₂ + β₂) ≤ 0 := div_nonpos_iff.mpr (Or.inl ⟨h₂.1, h.le⟩)
          have t2 : ℓ α₂ β₂ (α₂ / (α₂ + β₂)) = 0 := by
            have hne : α₂ + β₂ ≠ 0 := h.ne
            simp only [ℓ]; field_simp; ring
          have n2' : 0 ≤ N α₁ β₁ α₂ β₂ (α₂ / (α₂ + β₂)) := by
            rw [N_of_ℓ₂_eq_zero t2]
            exact mul_nonneg_of_nonpos_of_nonpos (δ_neg_hump_increasingW hα₁ hβ₁ h₂).le
              (mul_nonpos_of_nonpos_of_nonneg hτ₂ (by linarith))
          have hc' := (continuous_N α₁ β₁ α₂ β₂).continuousOn
            (s := Icc (α₂ / (α₂ + β₂)) τ₁)
          obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc' (hτ₂.trans t1a.le) hc' ⟨n1.le, n2'⟩
          refine ⟨w, lt_of_le_of_ne hw.2 ?_, hwz⟩
          rintro rfl; linarith
      · exact absurd (N₃_eq_zero (Or.inr h)) hA
    -- three zeros `w₀ < τ₁ < w₁ < w₂`: the signs at `τ₁` and `1` contradict each other
    rw [N_cubic] at z0 z1 z2 n1 n2
    have fac := cubic_eq_of_three_zeros (hw₀.trans lw) w12 z0 z1 z2
    rw [fac] at n1 n2
    have hp : 0 < (τ₁ - w₀) * ((w₁ - τ₁) * (w₂ - τ₁)) :=
      mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
    have hq' : 0 < (1 - w₀) * (1 - w₁) * (1 - w₂) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have e1 : N₃ α₁ β₁ α₂ β₂ * (τ₁ - w₀) * (τ₁ - w₁) * (τ₁ - w₂)
        = N₃ α₁ β₁ α₂ β₂ * ((τ₁ - w₀) * ((w₁ - τ₁) * (w₂ - τ₁))) := by ring
    have e2 : N₃ α₁ β₁ α₂ β₂ * (1 - w₀) * (1 - w₁) * (1 - w₂)
        = N₃ α₁ β₁ α₂ β₂ * ((1 - w₀) * (1 - w₁) * (1 - w₂)) := by ring
    rw [e1] at n1; rw [e2] at n2
    have hn : N₃ α₁ β₁ α₂ β₂ < 0 := by
      by_contra hc
      have := mul_nonneg (not_lt.mp hc) hp.le; linarith
    have := mul_neg_of_neg_of_pos hn hq'; linarith

/-- A cubic with negative leading coefficient cannot have two zeros between a point where it
is negative and the point `1` where it is nonnegative. -/
theorem cubic_neg_lead {a3 a2 a1 a0 τ w₁ w₂ : ℝ} (ha : a3 < 0) (hτ : τ < w₁) (h12 : w₁ < w₂)
    (h2 : w₂ < 1) (z1 : a3 * w₁ ^ 3 + a2 * w₁ ^ 2 + a1 * w₁ + a0 = 0)
    (z2 : a3 * w₂ ^ 3 + a2 * w₂ ^ 2 + a1 * w₂ + a0 = 0)
    (nτ : a3 * τ ^ 3 + a2 * τ ^ 2 + a1 * τ + a0 < 0)
    (n1 : 0 ≤ a3 * 1 ^ 3 + a2 * 1 ^ 2 + a1 * 1 + a0) : False := by
  have key : ∀ x, a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0
      = (x - w₁) * (x - w₂) * (a3 * x + (a2 + a3 * (w₁ + w₂))) := by
    intro x
    have hne : w₁ - w₂ ≠ 0 := by linarith
    have h : (w₁ - w₂) * (a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0
        - (x - w₁) * (x - w₂) * (a3 * x + (a2 + a3 * (w₁ + w₂)))) = 0 := by
      linear_combination (x - w₂) * z1 - (x - w₁) * z2
    have := (mul_eq_zero.mp h).resolve_left hne
    linarith
  rw [key] at nτ n1
  have p1 : 0 < (τ - w₁) * (τ - w₂) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have p2 : 0 < (1 - w₁) * (1 - w₂) := mul_pos (by linarith) (by linarith)
  have g1 : a3 * τ + (a2 + a3 * (w₁ + w₂)) < 0 := by
    by_contra h; push Not at h; nlinarith
  have g2 : 0 ≤ a3 * 1 + (a2 + a3 * (w₁ + w₂)) := by
    by_contra h; push Not at h; nlinarith
  nlinarith

/-- **Row (g), new case**: a hump plus an increasing term with `0 < σ₂ < σ₁` have at most two
critical points (the cubic `N` has a negative leading coefficient). -/
theorem zerosLE_crit_hump_increasing_lead (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (h₂ : IncreasingW α₂ β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hσ : 0 < α₂ + β₂) (hσ' : α₂ + β₂ < α₁ + β₁) :
    ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  have h12 : e 1 < e 2 := he (by decide)
  obtain ⟨p0, q0, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  obtain ⟨-, q2, c2⟩ := hz 2
  obtain ⟨s0, lt0⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p0 q0 c0
  obtain ⟨s1, -⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p1 q1 c1
  have L0 := ℓ_ne_afterW hα₁ hβ₁ h₂ p0 q1 s0
  have L1 := ℓ_ne_afterW hα₁ hβ₁ h₂ p1 q2 s1
  obtain ⟨w₁, a1, b1, z1⟩ := exists_N_zero hγ₁ hγ₂ p0 h01 q1 L0.1 L0.2 c0 c1
  obtain ⟨w₂, a2, b2, z2⟩ := exists_N_zero hγ₁ hγ₂ p1 h12 q2 L1.1 L1.2 c1 c2
  obtain ⟨n1, n2⟩ := N_signs_hump_increasingW hα₁ hβ₁ h₂
  have hA : N₃ α₁ β₁ α₂ β₂ < 0 := by
    simp only [N₃]
    have : 0 < ((α₁ + β₁) - (α₂ + β₂)) * ((α₁ + β₁) * (α₂ + β₂)) :=
      mul_pos (by linarith) (mul_pos (by linarith) hσ)
    linarith
  rw [N_cubic] at z1 z2 n1 n2
  exact cubic_neg_lead hA (lt0.trans a1) (b1.trans a2) (b2.trans q2) z1 z2 n1 n2

/-- **Row (g), refined: three zeros** if `σ₂ ≤ σ₁`, i.e. `α₂ + β₂ ≤ α₁ + β₁`. Cases: `σ₂ ≤ 0`
or `σ₂ = σ₁` (the auxiliary lemma above), and `0 < σ₂ < σ₁` (negative leading coefficient
of `N`). -/
theorem zerosLE_hump_increasing_threeW (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₂ : IncreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (h : α₂ + β₂ ≤ α₁ + β₁) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 := by
  rcases h.lt_or_eq with h | h
  · rcases le_or_gt (α₂ + β₂) 0 with h0 | h0
    · exact (zerosLE_crit_hump_increasing_twoW hα₁ hβ₁ h₂ hγ₁ hγ₂ (Or.inr (Or.inl h0))).f_of_crit
    · exact (zerosLE_crit_hump_increasing_lead hα₁ hβ₁ h₂ hγ₁ hγ₂ h0 h).f_of_crit
  · exact (zerosLE_crit_hump_increasing_twoW hα₁ hβ₁ h₂ hγ₁ hγ₂ (Or.inr (Or.inr h.symm))).f_of_crit

/-- **Row (g) for a decreasing term** (exchange `α` and `β`): at most five zeros. -/
theorem zerosLE_hump_decreasingW (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₂ : DecreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5 :=
  (zerosLE_hump_increasingW hβ₁ hα₁ h₂.swap hγ₁ hγ₂).reflect

/-- **Row (g) for a decreasing term, refined**: three zeros if `σ₂ ≤ σ₁`. -/
theorem zerosLE_hump_decreasing_threeW (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₂ : DecreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (h : α₂ + β₂ ≤ α₁ + β₁) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 :=
  (zerosLE_hump_increasing_threeW hβ₁ hα₁ h₂.swap hγ₁ hγ₂ (by linarith)).reflect

/-! ### The strict statements of row (g) -/

/-- **Row (g)**: a hump plus an increasing term give at most five zeros. -/
theorem zerosLE_hump_increasing (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5 :=
  zerosLE_hump_increasingW hα₁ hβ₁ (IncreasingW.of_strict ⟨hα₂, hβ₂⟩) hγ₁ hγ₂

/-- **Row (g), refined**: three zeros if `σ₂ ≤ σ₁`. -/
theorem zerosLE_hump_increasing_three (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂)
    (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (h : α₂ + β₂ ≤ α₁ + β₁) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 :=
  zerosLE_hump_increasing_threeW hα₁ hβ₁ (IncreasingW.of_strict ⟨hα₂, hβ₂⟩) hγ₁ hγ₂ h

/-- **Row (g) for a decreasing term**: at most five zeros. -/
theorem zerosLE_hump_decreasing (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5 :=
  zerosLE_hump_decreasingW hα₁ hβ₁ (DecreasingW.of_strict ⟨hα₂, hβ₂⟩) hγ₁ hγ₂

/-- **Row (g) for a decreasing term, refined**: three zeros if `σ₂ ≤ σ₁`. -/
theorem zerosLE_hump_decreasing_three (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (h : α₂ + β₂ ≤ α₁ + β₁) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 :=
  zerosLE_hump_decreasing_threeW hα₁ hβ₁ (DecreasingW.of_strict ⟨hα₂, hβ₂⟩) hγ₁ hγ₂ h

/-! ## A computable bound (Proposition "a computable bound" of the paper) -/

/-- `ZerosInLE g a b n`: `g` has at most `n` zeros in `(a,b)`. -/
def ZerosInLE (g : ℝ → ℝ) (a b : ℝ) (n : ℕ) : Prop :=
  ∀ t : Finset ℝ, (∀ x ∈ t, a < x ∧ x < b ∧ g x = 0) → t.card ≤ n

theorem zerosInLE_of_no_chain {g : ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (h : ∀ e : Fin (n + 1) → ℝ, StrictMono e → (∀ i, a < e i ∧ e i < b ∧ g (e i) = 0) → False) :
    ZerosInLE g a b n := by
  intro t ht
  by_contra hc
  obtain ⟨u, hut, hu⟩ := Finset.exists_subset_card_eq (show n + 1 ≤ t.card by omega)
  exact h (u.orderEmbOfFin hu) (u.orderEmbOfFin hu).strictMono
    (fun i => ht _ (hut (Finset.orderEmbOfFin_mem u hu i)))

/-- **Cubic rule on an interval of the mixed set**: if `N` has at most `r` zeros there, `f'` has
at most `r + 1`. -/
theorem crit_zerosInLE (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hmix : ∀ x, a < x → x < b → ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0) {r : ℕ}
    (hN : ZerosInLE (N α₁ β₁ α₂ β₂) a b r) : ZerosInLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) a b (r + 1) := by
  apply zerosInLE_of_no_chain
  intro e he hz
  have hne : ∀ x, a < x → x < b → ℓ α₁ β₁ x ≠ 0 ∧ ℓ α₂ β₂ x ≠ 0 := fun x h1 h2 => by
    have := hmix x h1 h2
    exact ⟨fun h => by simp [h] at this, fun h => by simp [h] at this⟩
  have key : ∀ i : Fin (r + 1), ∃ w, e i.castSucc < w ∧ w < e i.succ ∧ N α₁ β₁ α₂ β₂ w = 0 := by
    intro i
    have hlt : e i.castSucc < e i.succ := he Fin.castSucc_lt_succ
    obtain ⟨a0, -, c0⟩ := hz i.castSucc
    obtain ⟨-, b1, c1⟩ := hz i.succ
    exact exists_N_zero hγ₁ hγ₂ (ha.trans_lt a0) hlt (b1.trans_le hb)
      (fun x hx => (hne x (a0.trans_le hx.1) (hx.2.trans_lt b1)).1)
      (fun x hx => (hne x (a0.trans_le hx.1) (hx.2.trans_lt b1)).2) c0 c1
  choose w hw1 hw2 hw3 using key
  have hmono : StrictMono w := by
    intro i j hij
    have : e i.succ ≤ e j.castSucc := he.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    exact (hw2 i).trans_le (this.trans (hw1 j).le)
  have hcard := hN (Finset.univ.image w) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hz i.castSucc).1.trans (hw1 i), (hw2 i).trans (hz i.succ).2.1, hw3 i⟩)
  rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
    at hcard
  omega

/-- At a critical point in `(0,1)` where `ℓ₁, ℓ₂` do not both vanish, `ℓ₁ ℓ₂ < 0`. -/
theorem mixed_of_crit (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hc : crit α₁ β₁ α₂ β₂ γ₁ γ₂ x = 0) (hcom : ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0)) :
    ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0 := by
  obtain ⟨p, n⟩ := crit_ℓ₂ hγ₁ hγ₂ h0 h1 hc
  rcases lt_trichotomy (ℓ α₁ β₁ x) 0 with h | h | h
  · exact mul_neg_of_neg_of_pos h (n h)
  · exact absurd ⟨h, crit_ℓ₂_eq_zero hγ₁ hγ₂ h0 h1 hc h⟩ hcom
  · exact mul_neg_of_pos_of_neg h (p h)

/-- **A computable bound, empty mixed set**: `Z(f) ≤ 1`. -/
theorem zerosLE_of_mixed_empty (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0))
    (hmix : ∀ x, 0 < x → x < 1 → ¬ ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1 := by
  refine ZerosLE.f_of_crit (n := 0) fun t ht => ?_
  have : t = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨h0, h1, hz⟩ := ht x hx
    exact hmix x h0 h1 (mixed_of_crit hγ₁ hγ₂ h0 h1 hz (hcom x h0 h1))
  simp [this]

/-- **A computable bound, mixed set one interval**: `Z(f) ≤ 1 + 1 + r`. -/
theorem zerosLE_of_mixed_one (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0))
    (hmix : ∀ x, 0 < x → x < 1 → (ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0 ↔ a < x ∧ x < b)) {r : ℕ}
    (hN : ZerosInLE (N α₁ β₁ α₂ β₂) a b r) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (1 + 1 + r) := by
  have hc := crit_zerosInLE hγ₁ hγ₂ ha hb (fun x h1 h2 => (hmix x (ha.trans_lt h1)
    (h2.trans_le hb)).mpr ⟨h1, h2⟩) hN
  have : ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) (r + 1) := fun t ht => hc t (fun x hx => by
    obtain ⟨h0, h1, hz⟩ := ht x hx
    exact ⟨((hmix x h0 h1).mp (mixed_of_crit hγ₁ hγ₂ h0 h1 hz (hcom x h0 h1))).1,
      ((hmix x h0 h1).mp (mixed_of_crit hγ₁ hγ₂ h0 h1 hz (hcom x h0 h1))).2, hz⟩)
  have := this.f_of_crit
  rwa [show r + 1 + 1 = 1 + 1 + r by ring] at this

/-- **A computable bound, mixed set two intervals**: `Z(f) ≤ 1 + 2 + (r₁ + r₂)`. -/
theorem zerosLE_of_mixed_two (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁)
    (hb₁ : b₁ ≤ 1) (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ 1)
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0))
    (hmix : ∀ x, 0 < x → x < 1 →
      (ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0 ↔ (a₁ < x ∧ x < b₁) ∨ (a₂ < x ∧ x < b₂))) {r₁ r₂ : ℕ}
    (hN₁ : ZerosInLE (N α₁ β₁ α₂ β₂) a₁ b₁ r₁) (hN₂ : ZerosInLE (N α₁ β₁ α₂ β₂) a₂ b₂ r₂) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (1 + 2 + (r₁ + r₂)) := by
  have c₁ := crit_zerosInLE hγ₁ hγ₂ ha₁ hb₁ (fun x h1 h2 => (hmix x (ha₁.trans_lt h1)
    (h2.trans_le hb₁)).mpr (Or.inl ⟨h1, h2⟩)) hN₁
  have c₂ := crit_zerosInLE hγ₁ hγ₂ ha₂ hb₂ (fun x h1 h2 => (hmix x (ha₂.trans_lt h1)
    (h2.trans_le hb₂)).mpr (Or.inr ⟨h1, h2⟩)) hN₂
  have hcrit : ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) ((r₁ + 1) + (r₂ + 1)) := by
    intro t ht
    have hin : ∀ x ∈ t, (a₁ < x ∧ x < b₁) ∨ (a₂ < x ∧ x < b₂) := fun x hx => by
      obtain ⟨h0, h1, hz⟩ := ht x hx
      exact (hmix x h0 h1).mp (mixed_of_crit hγ₁ hγ₂ h0 h1 hz (hcom x h0 h1))
    let t₁ := t.filter (fun x => a₁ < x ∧ x < b₁)
    let t₂ := t.filter (fun x => a₂ < x ∧ x < b₂)
    have hsub : t ⊆ t₁ ∪ t₂ := fun x hx => by
      rcases hin x hx with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    have e₁ : t₁.card ≤ r₁ + 1 := c₁ t₁ fun x hx => by
      obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
      exact ⟨h.1, h.2, (ht x hx).2.2⟩
    have e₂ : t₂.card ≤ r₂ + 1 := c₂ t₂ fun x hx => by
      obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
      exact ⟨h.1, h.2, (ht x hx).2.2⟩
    calc t.card ≤ (t₁ ∪ t₂).card := Finset.card_le_card hsub
      _ ≤ t₁.card + t₂.card := Finset.card_union_le _ _
      _ ≤ (r₁ + 1) + (r₂ + 1) := add_le_add e₁ e₂
  have := hcrit.f_of_crit
  rwa [show r₁ + 1 + (r₂ + 1) + 1 = 1 + 2 + (r₁ + r₂) by ring] at this

/-! ## The table (Theorem 1 of the paper) -/


/-- **Theorem 1 (the table)**, upper bounds, for `f = γ₁ s_{α₁,β₁} + γ₂ s_{α₂,β₂} - 1` with
`γ₁, γ₂ > 0`. Each row names the shapes of term 1 and term 2; the other order follows from
`ZerosLE.swap`. -/
theorem table (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    -- (a) both increasing, or both decreasing: 1
    (Increasing α₁ β₁ → Increasing α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1) ∧
    (Decreasing α₁ β₁ → Decreasing α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1) ∧
    -- (b) two valleys: 2
    (Valley α₁ β₁ → Valley α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
    -- (c) valley and monotone: 2
    (Valley α₁ β₁ → Increasing α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
    (Valley α₁ β₁ → Decreasing α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
    -- (d) decreasing and increasing: 2 if `δ ≥ 0`, 4 in general
    (Decreasing α₁ β₁ → Increasing α₂ β₂ → 0 ≤ α₁ * β₂ - α₂ * β₁ →
      ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
    (Decreasing α₁ β₁ → Increasing α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4) ∧
    -- (e) two humps: 4
    (Hump α₁ β₁ → Hump α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4) ∧
    -- (f) hump and valley: 4
    (Hump α₁ β₁ → Valley α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4) ∧
    -- (g) hump and increasing: 3 if `σ₂ ≤ σ₁`, 5 in general
    (Hump α₁ β₁ → Increasing α₂ β₂ → α₂ + β₂ ≤ α₁ + β₁ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3) ∧
    (Hump α₁ β₁ → Increasing α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5) ∧
    -- (g) for a decreasing term: the same condition
    (Hump α₁ β₁ → Decreasing α₂ β₂ → α₂ + β₂ ≤ α₁ + β₁ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3) ∧
    (Hump α₁ β₁ → Decreasing α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5) :=
  ⟨fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_both_increasing a b c d hγ₁ hγ₂,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_both_decreasing a b c d hγ₁ hγ₂,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_two_valleys a b c d hγ₁ hγ₂,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_valley_increasing a b c d hγ₁ hγ₂,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_valley_decreasing a b c d hγ₁ hγ₂,
   fun ⟨a, b⟩ ⟨c, d⟩ hδ => zerosLE_decreasing_increasing a b c d hγ₁ hγ₂ hδ,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_decreasing_increasing_four a b c d hγ₁ hγ₂,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_two_humps a b c d hγ₁ hγ₂,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_hump_valley a b c d hγ₁ hγ₂,
   fun ⟨a, b⟩ ⟨c, d⟩ h => zerosLE_hump_increasing_three a b c d hγ₁ hγ₂ h,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_hump_increasing a b c d hγ₁ hγ₂,
   fun ⟨a, b⟩ ⟨c, d⟩ h => zerosLE_hump_decreasing_three a b c d hγ₁ hγ₂ h,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_hump_decreasing a b c d hγ₁ hγ₂⟩

end SignChar

