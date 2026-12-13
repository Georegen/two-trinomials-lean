module

public import TwoTrinomials.TheoremA
public import TwoTrinomials.FiniteSlope

@[expose] public section

/-!
# Proposition 5(c): an infinite slope allows five solutions

For a hump `(α₁, β₁)` with `β₁ < 1` there is an increasing term `(α₂, β₂)`, `α₂ > 0 > β₂`, with
`σ₂ > σ₁` for which `N` has three distinct zeros in `(λ₁*, 1)` (`prop_five_c`); with
Proposition 5(a) and 5(b): a hump plus a suitable increasing term has five solutions for suitable
coefficients if and only if `β₁ < 1` (`exists_five_iff`).

**Idea of the proof** (simpler than the limit argument in the paper).  For `β₂ = 0` the cubic
factors: `ℓ₂ = α₂ (1-λ)`, `δ = -α₂ β₁`, and
`N = α₂ (1-λ) g(λ)`, `g = ℓ₁² - α₂ (1-λ) ℓ₁ - β₁ λ`.
On `(λ₁*, 1)` we have `ℓ₁ < 0`, so the middle term of `g` is positive and large for large `α₂`:
fix `a = (λ₁* + 1)/2` and `α₂` with `g(a) > 0`.  At `λ = 1`, `g(1) = β₁² - β₁ < 0` because
`β₁ < 1`, so `g(b) < 0` for some `b ∈ (a, 1)`.  Now `N` depends continuously on `β₂`, so for
small `β₂ < 0` still `N(a) > 0 > N(b)`; moreover `N(λ₁*) < 0 < N(1)` for every `β₂ < 0`.  The
signs `-, +, -, +` at `λ₁* < a < b < 1` give three zeros.
-/

open Real Set Filter Topology

namespace SignChar

variable {α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ}

/-- **Proposition 5(c).** For a hump with `β₁ < 1` there is an increasing term with `σ₂ > σ₁`
such that `N` has three distinct zeros in `(λ₁*, 1)`. -/
theorem prop_five_c (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hβ₁' : β₁ < 1) :
    ∃ α₂ β₂ : ℝ, 0 < α₂ ∧ β₂ < 0 ∧ α₁ + β₁ < α₂ + β₂ ∧
      ∃ w₁ w₂ w₃, α₁ / (α₁ + β₁) < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧
        N α₁ β₁ α₂ β₂ w₁ = 0 ∧ N α₁ β₁ α₂ β₂ w₂ = 0 ∧ N α₁ β₁ α₂ β₂ w₃ = 0 := by
  obtain ⟨t0, t1, tl⟩ := turning_point hα₁ hβ₁
  set τ := α₁ / (α₁ + β₁)
  have hσ₁ : 0 < α₁ + β₁ := add_pos hα₁ hβ₁
  -- the point `a` and the coefficient `α₂`
  set a := (τ + 1) / 2
  have ha : τ < a := by simp only [a]; linarith
  have ha1 : a < 1 := by simp only [a]; linarith
  have hla : ℓ α₁ β₁ a < 0 := by
    have := ℓ_lt_of_sum_pos hσ₁ ha (α := α₁); rwa [tl] at this
  set K := (1 - a) * -ℓ α₁ β₁ a
  have hK : 0 < K := mul_pos (by linarith) (by linarith)
  set α₂ := max (α₁ + β₁ + 1) (β₁ * a / K + 1)
  have hα₂σ : α₁ + β₁ + 1 ≤ α₂ := le_max_left _ _
  have hα₂ : 0 < α₂ := by linarith
  -- for `β₂ = 0`, `N = α₂ (1-λ) g`
  set g : ℝ → ℝ := fun x => ℓ α₁ β₁ x ^ 2 - α₂ * (1 - x) * ℓ α₁ β₁ x - β₁ * x
  have hNg : ∀ x, N α₁ β₁ α₂ 0 x = α₂ * (1 - x) * g x := fun x => by
    simp only [g, N, ℓ]; ring
  have hga : 0 < g a := by
    have h1 : (β₁ * a / K + 1) * K ≤ α₂ * K := mul_le_mul_of_nonneg_right (le_max_right _ _) hK.le
    have h2 : (β₁ * a / K + 1) * K = β₁ * a + K := by field_simp
    have h3 : g a = ℓ α₁ β₁ a ^ 2 + α₂ * K - β₁ * a := by simp only [g, K]; ring
    nlinarith [sq_nonneg (ℓ α₁ β₁ a)]
  have hg1 : g 1 < 0 := by
    have : g 1 = β₁ * (β₁ - 1) := by simp only [g, ℓ]; ring
    rw [this]; exact mul_neg_of_pos_of_neg hβ₁ (by linarith)
  have hgc : Continuous g := by simp only [g, ℓ]; fun_prop
  obtain ⟨b, ⟨hgb, hab⟩, hb1⟩ : ∃ b, (g b < 0 ∧ a < b) ∧ b < 1 := by
    have e : ∀ᶠ x in 𝓝 (1 : ℝ), g x < 0 ∧ a < x :=
      (hgc.continuousAt.eventually_lt continuousAt_const hg1).and (Ioi_mem_nhds ha1)
    exact ((e.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio 1))).exists
  have hNa0 : 0 < N α₁ β₁ α₂ 0 a := by rw [hNg]; exact mul_pos (mul_pos hα₂ (by linarith)) hga
  have hNb0 : N α₁ β₁ α₂ 0 b < 0 := by
    rw [hNg]; exact mul_neg_of_pos_of_neg (mul_pos hα₂ (by linarith)) hgb
  -- perturb `β₂` from `0` to a small negative value
  have hcβ : ∀ x, Continuous fun β => N α₁ β₁ α₂ β x := fun x => by simp only [N, ℓ]; fun_prop
  obtain ⟨β₂, ⟨⟨hNa, hNb⟩, hσ⟩, hβ₂⟩ : ∃ β₂, ((0 < N α₁ β₁ α₂ β₂ a ∧ N α₁ β₁ α₂ β₂ b < 0) ∧
      α₁ + β₁ - α₂ < β₂) ∧ β₂ < 0 := by
    have e : ∀ᶠ β in 𝓝 (0 : ℝ), (0 < N α₁ β₁ α₂ β a ∧ N α₁ β₁ α₂ β b < 0) ∧
        α₁ + β₁ - α₂ < β :=
      ((continuousAt_const.eventually_lt (hcβ a).continuousAt hNa0).and
        ((hcβ b).continuousAt.eventually_lt continuousAt_const hNb0)).and
        (Ioi_mem_nhds (by linarith))
    exact ((e.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio 0))).exists
  refine ⟨α₂, β₂, hα₂, hβ₂, by linarith, ?_⟩
  have hNτ := (N_signs_hump_increasingW hα₁ hβ₁ (IncreasingW.of_strict ⟨hα₂, hβ₂⟩)).1
  have hN1 : 0 < N α₁ β₁ α₂ β₂ 1 := by
    rw [N_one]; nlinarith [mul_neg_of_pos_of_neg hβ₁ hβ₂]
  obtain ⟨w₁, a1, b1, z1⟩ := exists_N_zero_of_mul_neg ha (mul_neg_of_neg_of_pos hNτ hNa)
  obtain ⟨w₂, a2, b2, z2⟩ := exists_N_zero_of_mul_neg hab (mul_neg_of_pos_of_neg hNa hNb)
  obtain ⟨w₃, a3, b3, z3⟩ := exists_N_zero_of_mul_neg hb1 (mul_neg_of_neg_of_pos hNb hN1)
  exact ⟨w₁, w₂, w₃, a1, b1.trans a2, b2.trans a3, b3, z1, z2, z3⟩

/-- **Proposition 5(a) and 5(c) together**: for a hump `(α₁, β₁)` there are an increasing term
and coefficients with exactly five zeros if and only if `β₁ < 1`. -/
theorem exists_five_iff (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) :
    (∃ α₂ β₂ γ₁ γ₂ : ℝ, 0 < α₂ ∧ β₂ < 0 ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      {x : ℝ | 0 < x ∧ x < 1 ∧ f α₁ β₁ α₂ β₂ γ₁ γ₂ x = 0}.encard = 5) ↔ β₁ < 1 := by
  constructor
  · rintro ⟨α₂, β₂, γ₁, γ₂, hα₂, hβ₂, g1, g2, h⟩
    by_contra hc
    have := (zerosLE_hump_increasing_three_finite_slope hα₁ hβ₁ hα₂ hβ₂ g1 g2
      (not_lt.mp hc)).encard_le
    rw [h] at this
    exact absurd this (by norm_num)
  · intro hβ
    obtain ⟨α₂, β₂, hα₂, hβ₂, hσ, w₁, w₂, w₃, h0, h12, h23, h3, z1, z2, z3⟩ :=
      prop_five_c hα₁ hβ₁ hβ
    obtain ⟨γ₁, γ₂, g1, g2, h⟩ := (prop_five_b hα₁ hβ₁ hα₂ hβ₂).mpr
      ⟨w₁, w₂, w₃, h0, h12, h23, h3, z1, z2, z3⟩
    exact ⟨α₂, β₂, γ₁, γ₂, hα₂, hβ₂, g1, g2, h⟩

end SignChar
