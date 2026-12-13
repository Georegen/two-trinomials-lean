module

public import Mathlib

public section

/-!
# Two trinomials: the statements

This file contains only statements, each followed by `sorry`; the proofs are in `Solution.lean`
and in the directory `TwoTrinomials/`. It uses nothing but Mathlib, so a reader can check here
exactly what is claimed. Notation: `x ^ a` with `x : ℝ` and `a : ℝ` is the real power
`Real.rpow`, defined for `x > 0` by `exp (a * log x)`; `s.encard` is the number of elements of a
set `s` (a natural number or `⊤`); `z.1`, `z.2` are the coordinates of `z : ℝ × ℝ`.
-/

namespace TwoTrinomials

/-- **Two trinomials (Li, Rojas, Wang).** Two trinomial equations
`k₀ x^{a₀} y^{b₀} + k₁ x^{a₁} y^{b₁} + k₂ x^{a₂} y^{b₂} = 0` and
`l₀ x^{p₀} y^{q₀} + l₁ x^{p₁} y^{q₁} + l₂ x^{p₂} y^{q₂} = 0`
with nonzero real coefficients and real exponents have at most five common solutions with
`x > 0` and `y > 0`, if they have only finitely many. -/
theorem two_trinomials (k a b l p q : Fin 3 → ℝ) (hk : ∀ i, k i ≠ 0) (hl : ∀ i, l i ≠ 0)
    (hfin : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ ∑ i, k i * z.1 ^ a i * z.2 ^ b i = 0 ∧
      ∑ i, l i * z.1 ^ p i * z.2 ^ q i = 0}.Finite) :
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ ∑ i, k i * z.1 ^ a i * z.2 ^ b i = 0 ∧
      ∑ i, l i * z.1 ^ p i * z.2 ^ q i = 0}.encard ≤ 5 := by
  sorry

/-- **The bound five is attained, already in degree five:** the polynomial system
`10 x⁵ + 7 y² - 4 y = 0`, `10 y⁵ + 7 x² - 4 x = 0` has exactly five solutions with `x > 0` and
`y > 0`. (Here `x ^ 5` is the ordinary power with a natural-number exponent.) -/
theorem five_solutions :
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ 10 * z.1 ^ 5 + 7 * z.2 ^ 2 - 4 * z.2 = 0 ∧
      10 * z.2 ^ 5 + 7 * z.1 ^ 2 - 4 * z.1 = 0}.encard = 5 := by
  sorry

/-- **When five solutions are impossible (row (g) of the table).** After solving the first
trinomial, the second becomes `γ₁ λ^{α₁} (1-λ)^{β₁} + γ₂ λ^{α₂} (1-λ)^{β₂} = 1` on `(0,1)`.
If the first term has an interior maximum (`α₁, β₁ > 0`), the second is increasing
(`α₂ > 0 > β₂`), and the exponents of the second have the smaller or equal sum
(`α₂ + β₂ ≤ α₁ + β₁`), then there are at most three solutions. -/
theorem hump_increasing_three (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hσ : α₂ + β₂ ≤ α₁ + β₁) :
    {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard ≤ 3 := by
  sorry

/-- **When five solutions are impossible (Proposition 5(a)).** In the setting of
`hump_increasing_three`, if the first term has an interior maximum and vanishes at `λ = 1` at
least linearly (`β₁ ≥ 1`), and the second is increasing (`α₂ > 0 > β₂`), then there are at most
three solutions, whatever the sums of the exponents. -/
theorem hump_increasing_three_of_finite_slope (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) (hα₁ : 0 < α₁)
    (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hβ : 1 ≤ β₁) :
    {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard ≤ 3 := by
  sorry

/-- **At most five solutions for every sign pattern.** For all real exponents and positive
coefficients, the equation `γ₁ λ^{α₁} (1-λ)^{β₁} + γ₂ λ^{α₂} (1-λ)^{β₂} = 1` has at most five
solutions in `(0,1)`, unless it holds for every `λ` in `(0,1)`. -/
theorem at_most_five (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (h : ∃ t, 0 < t ∧ t < 1 ∧ γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ ≠ 1) :
    {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard ≤ 5 := by
  sorry

/-- **Five solutions need three zeros of a cubic (Proposition 5(b), necessity).** In the setting
of `hump_increasing_three`, but without the condition on the sums: if the first term has an
interior maximum (`α₁, β₁ > 0`), the second is increasing (`α₂ > 0 > β₂`), and the equation has at
least five solutions in `(0,1)`, then `α₂ + β₂ > α₁ + β₁`, and the cubic
`N(w) = (ℓ₁(w) - ℓ₂(w)) ℓ₁(w) ℓ₂(w) + (α₁ β₂ - α₂ β₁) w (1 - w)`, where
`ℓᵢ(w) = αᵢ (1 - w) - βᵢ w`, has three distinct zeros between the maximum `α₁/(α₁ + β₁)` of the
first term and `1`. -/
theorem five_solutions_need_three_zeros (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (h5 : 5 ≤ {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard) :
    α₁ + β₁ < α₂ + β₂ ∧ ∃ w₁ w₂ w₃ : ℝ, α₁ / (α₁ + β₁) < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧
      ∀ w ∈ ({w₁, w₂, w₃} : Set ℝ),
        ((α₁ * (1 - w) - β₁ * w) - (α₂ * (1 - w) - β₂ * w))
          * ((α₁ * (1 - w) - β₁ * w) * (α₂ * (1 - w) - β₂ * w))
          + (α₁ * β₂ - α₂ * β₁) * (w * (1 - w)) = 0 := by
  sorry

/-- **Five solutions if and only if three zeros of a cubic (Proposition 5(b)).** If the first
term has an interior maximum (`α₁, β₁ > 0`), the second is increasing (`α₂ > 0 > β₂`), and the
exponents of the second have the larger sum (`α₂ + β₂ > α₁ + β₁`), then there are coefficients
`γ₁, γ₂ > 0` for which the equation `γ₁ λ^{α₁} (1-λ)^{β₁} + γ₂ λ^{α₂} (1-λ)^{β₂} = 1` has exactly
five solutions in `(0,1)` if and only if the cubic
`N(w) = (ℓ₁(w) - ℓ₂(w)) ℓ₁(w) ℓ₂(w) + (α₁ β₂ - α₂ β₁) w (1 - w)`, where
`ℓᵢ(w) = αᵢ (1 - w) - βᵢ w`, has three distinct zeros between the maximum `α₁/(α₁ + β₁)` of the
first term and `1`. -/
theorem five_solutions_iff_three_zeros (α₁ β₁ α₂ β₂ : ℝ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) (hσ : α₁ + β₁ < α₂ + β₂) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard = 5) ↔
    ∃ w₁ w₂ w₃ : ℝ, α₁ / (α₁ + β₁) < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧
      ∀ w ∈ ({w₁, w₂, w₃} : Set ℝ),
        ((α₁ * (1 - w) - β₁ * w) - (α₂ * (1 - w) - β₂ * w))
          * ((α₁ * (1 - w) - β₁ * w) * (α₂ * (1 - w) - β₂ * w))
          + (α₁ * β₂ - α₂ * β₁) * (w * (1 - w)) = 0 := by
  sorry

end TwoTrinomials
