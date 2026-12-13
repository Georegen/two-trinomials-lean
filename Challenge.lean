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
term has an interior maximum (`α₁, β₁ > 0`) and the second is increasing (`α₂ > 0 > β₂`), then
there are coefficients `γ₁, γ₂ > 0` for which the equation `γ₁ λ^{α₁} (1-λ)^{β₁} + γ₂ λ^{α₂} (1-λ)^{β₂} = 1` has exactly
five solutions in `(0,1)` if and only if the cubic
`N(w) = (ℓ₁(w) - ℓ₂(w)) ℓ₁(w) ℓ₂(w) + (α₁ β₂ - α₂ β₁) w (1 - w)`, where
`ℓᵢ(w) = αᵢ (1 - w) - βᵢ w`, has three distinct zeros between the maximum `α₁/(α₁ + β₁)` of the
first term and `1`. -/
theorem five_solutions_iff_three_zeros (α₁ β₁ α₂ β₂ : ℝ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard = 5) ↔
    ∃ w₁ w₂ w₃ : ℝ, α₁ / (α₁ + β₁) < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧
      ∀ w ∈ ({w₁, w₂, w₃} : Set ℝ),
        ((α₁ * (1 - w) - β₁ * w) - (α₂ * (1 - w) - β₂ * w))
          * ((α₁ * (1 - w) - β₁ * w) * (α₂ * (1 - w) - β₂ * w))
          + (α₁ * β₂ - α₂ * β₁) * (w * (1 - w)) = 0 := by
  sorry

/-- **Theorem A (the exact maximum).** Let all four exponents be nonzero. Put
`ℓᵢ(t) = αᵢ (1 - t) - βᵢ t` (the sign of `ℓᵢ` is the sign of the slope of term `i`), let `M` be
the *mixed set* `{t ∈ (0,1) | ℓ₁(t) ℓ₂(t) < 0}`, where one term rises and the other falls, and
let `N(t) = (ℓ₁(t) - ℓ₂(t)) ℓ₁(t) ℓ₂(t) + (α₁ β₂ - α₂ β₁) t (1 - t)` be the cubic of the paper.
Assume that the two terms have no common turning point (`ℓ₁` and `ℓ₂` have no common zero in
`(0,1)`). Then, for every `n`, there are coefficients `γ₁, γ₂ > 0` for which the equation
`γ₁ t^{α₁} (1-t)^{β₁} + γ₂ t^{α₂} (1-t)^{β₂} = 1` has at least `n + 1` solutions in `(0,1)` if and
only if there is a *sign chain* of length `n`: points `y 0 < y 1 < ⋯ < y (n-1)` in `M` with
`N(y i) ≠ 0`, such that `N` has opposite signs at two consecutive points whenever the closed
interval between them lies in `M`.

Why this is the paper's `max_{γ₁,γ₂>0} Z(f) = 1 + k + r` (`k` the number of intervals of `M`,
`r` the number of sign changes of `N` in `M`): two consecutive chain points with the interval
between them in `M` lie in the same interval of `M`, and points in different intervals of `M`
are not related. On an interval of `M` where `N` changes sign `r₀` times, an alternating
sequence has at most `r₀ + 1` points, and `r₀ + 1` points are possible. So the longest chain has
length `k + r`, and the statement for `n = k + r` and `n = k + r + 1` says that `1 + k + r`
solutions are attained and that more are impossible. (Shortening a chain gives a chain, so the
possible `n` form an initial segment.) The functions `ℓ₁`, `ℓ₂`, `N` and the set `M` are given as
arguments together with their defining equations, to keep the statement readable. -/
theorem exact_maximum (α₁ β₁ α₂ β₂ : ℝ) (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hβ₂ : β₂ ≠ 0) (ℓ₁ ℓ₂ N : ℝ → ℝ) (hℓ₁ : ∀ t, ℓ₁ t = α₁ * (1 - t) - β₁ * t)
    (hℓ₂ : ∀ t, ℓ₂ t = α₂ * (1 - t) - β₂ * t)
    (hN : ∀ t, N t = (ℓ₁ t - ℓ₂ t) * (ℓ₁ t * ℓ₂ t) + (α₁ * β₂ - α₂ * β₁) * (t * (1 - t)))
    (M : Set ℝ) (hM : M = {t : ℝ | 0 < t ∧ t < 1 ∧ ℓ₁ t * ℓ₂ t < 0})
    (hturn : ¬ ∃ t, 0 < t ∧ t < 1 ∧ ℓ₁ t = 0 ∧ ℓ₂ t = 0) (n : ℕ) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ (n + 1 : ℕ∞) ≤ {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard) ↔
    ∃ y : Fin n → ℝ, StrictMono y ∧ (∀ i, y i ∈ M ∧ N (y i) ≠ 0) ∧
      ∀ i j : Fin n, (j : ℕ) = i + 1 → Set.Icc (y i) (y j) ⊆ M → N (y i) * N (y j) < 0 := by
  sorry

/-- **An infinite slope allows three zeros of the cubic (Proposition 5(c)).** If the first term
has an interior maximum (`α₁ > 0`, `0 < β₁`) with infinite slope at `t = 1` (`β₁ < 1`), then
there is an increasing second term (`α₂ > 0 > β₂`) whose exponents have the larger sum
(`α₂ + β₂ > α₁ + β₁`) such that the cubic
`N(w) = (ℓ₁(w) - ℓ₂(w)) ℓ₁(w) ℓ₂(w) + (α₁ β₂ - α₂ β₁) w (1 - w)`, where
`ℓᵢ(w) = αᵢ (1 - w) - βᵢ w`, has three distinct zeros between the maximum `α₁/(α₁ + β₁)` of the
first term and `1`. -/
theorem three_zeros_of_infinite_slope (α₁ β₁ : ℝ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hβ₁' : β₁ < 1) :
    ∃ α₂ β₂ : ℝ, 0 < α₂ ∧ β₂ < 0 ∧ α₁ + β₁ < α₂ + β₂ ∧
      ∃ w₁ w₂ w₃ : ℝ, α₁ / (α₁ + β₁) < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧
        ∀ w ∈ ({w₁, w₂, w₃} : Set ℝ),
          ((α₁ * (1 - w) - β₁ * w) - (α₂ * (1 - w) - β₂ * w))
            * ((α₁ * (1 - w) - β₁ * w) * (α₂ * (1 - w) - β₂ * w))
            + (α₁ * β₂ - α₂ * β₁) * (w * (1 - w)) = 0 := by
  sorry

/-- **Five solutions exactly for an infinite slope (Proposition 5(a), (b), (c)).** Let the first
term have an interior maximum (`α₁, β₁ > 0`). Then there are an increasing second term
(`α₂ > 0 > β₂`) and coefficients `γ₁, γ₂ > 0` for which the equation
`γ₁ t^{α₁} (1-t)^{β₁} + γ₂ t^{α₂} (1-t)^{β₂} = 1` has exactly five solutions in `(0,1)` if and
only if `β₁ < 1`, that is, if the first term has infinite slope at `t = 1`, the end where the
second term is unbounded. -/
theorem five_solutions_iff_infinite_slope (α₁ β₁ : ℝ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) :
    (∃ α₂ β₂ γ₁ γ₂ : ℝ, 0 < α₂ ∧ β₂ < 0 ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard = 5) ↔ β₁ < 1 := by
  sorry

/-- **The table (Theorem 1).** `Z α₁ β₁ α₂ β₂ γ₁ γ₂` is the number of solutions of
`γ₁ t^{α₁} (1-t)^{β₁} + γ₂ t^{α₂} (1-t)^{β₂} = 1` in `(0,1)`. For `γ₁, γ₂ > 0`, it is at most the
number in the table of the paper, row by row. The shapes are given by the signs of the exponents:
a term `t^α (1-t)^β` is *increasing* if `α > 0 > β`, *decreasing* if `α < 0 < β`, a *hump* (interior
maximum) if `α, β > 0`, and a *valley* (interior minimum) if `α, β < 0`. The conditions are
`δ = α₁ β₂ - α₂ β₁ ≥ 0` in row (d) and `σ₂ = α₂ + β₂ ≤ σ₁ = α₁ + β₁` in row (g). The other
orders of the two shapes follow by exchanging the terms. -/
theorem table (Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ∞)
    (hZ : ∀ α₁ β₁ α₂ β₂ γ₁ γ₂, Z α₁ β₁ α₂ β₂ γ₁ γ₂ = {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard)
    (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    -- (a) increasing, increasing: 1
    ((0 < α₁ ∧ β₁ < 0) → (0 < α₂ ∧ β₂ < 0) → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 1) ∧
    -- (a) decreasing, decreasing: 1
    ((α₁ < 0 ∧ 0 < β₁) → (α₂ < 0 ∧ 0 < β₂) → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 1) ∧
    -- (b) valley, valley: 2
    ((α₁ < 0 ∧ β₁ < 0) → (α₂ < 0 ∧ β₂ < 0) → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 2) ∧
    -- (c) valley, increasing: 2
    ((α₁ < 0 ∧ β₁ < 0) → (0 < α₂ ∧ β₂ < 0) → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 2) ∧
    -- (c) valley, decreasing: 2
    ((α₁ < 0 ∧ β₁ < 0) → (α₂ < 0 ∧ 0 < β₂) → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 2) ∧
    -- (d) decreasing, increasing, `δ ≥ 0`: 2
    ((α₁ < 0 ∧ 0 < β₁) → (0 < α₂ ∧ β₂ < 0) → 0 ≤ α₁ * β₂ - α₂ * β₁ →
      Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 2) ∧
    -- (d) decreasing, increasing, `δ < 0`: 4
    ((α₁ < 0 ∧ 0 < β₁) → (0 < α₂ ∧ β₂ < 0) → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 4) ∧
    -- (e) hump, hump: 4
    ((0 < α₁ ∧ 0 < β₁) → (0 < α₂ ∧ 0 < β₂) → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 4) ∧
    -- (f) hump, valley: 4
    ((0 < α₁ ∧ 0 < β₁) → (α₂ < 0 ∧ β₂ < 0) → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 4) ∧
    -- (g) hump, increasing, `σ₂ ≤ σ₁`: 3
    ((0 < α₁ ∧ 0 < β₁) → (0 < α₂ ∧ β₂ < 0) → α₂ + β₂ ≤ α₁ + β₁ → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 3) ∧
    -- (g) hump, increasing, otherwise: 5
    ((0 < α₁ ∧ 0 < β₁) → (0 < α₂ ∧ β₂ < 0) → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 5) ∧
    -- (g) hump, decreasing, `σ₂ ≤ σ₁`: 3
    ((0 < α₁ ∧ 0 < β₁) → (α₂ < 0 ∧ 0 < β₂) → α₂ + β₂ ≤ α₁ + β₁ → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 3) ∧
    -- (g) hump, decreasing, otherwise: 5
    ((0 < α₁ ∧ 0 < β₁) → (α₂ < 0 ∧ 0 < β₂) → Z α₁ β₁ α₂ β₂ γ₁ γ₂ ≤ 5) := by
  sorry

/-- **Every bound of the table is attained (Theorem 2).** With `Z` as in `table`: for every line
of the table there are exponents with the shapes and the condition of that line (or its
negation, for the larger bound) and coefficients `γ₁, γ₂ > 0` for which the equation has exactly
as many solutions in `(0,1)` as the bound. In particular, the conditions `δ ≥ 0` and `σ₂ ≤ σ₁`
cannot be dropped. -/
theorem table_attained (Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ∞)
    (hZ : ∀ α₁ β₁ α₂ β₂ γ₁ γ₂, Z α₁ β₁ α₂ β₂ γ₁ γ₂ = {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard) :
    -- (a) increasing, increasing: 1
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (0 < α₁ ∧ β₁ < 0) ∧ (0 < α₂ ∧ β₂ < 0) ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 1) ∧
    -- (a) decreasing, decreasing: 1
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (α₁ < 0 ∧ 0 < β₁) ∧ (α₂ < 0 ∧ 0 < β₂) ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 1) ∧
    -- (b) valley, valley: 2
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (α₁ < 0 ∧ β₁ < 0) ∧ (α₂ < 0 ∧ β₂ < 0) ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 2) ∧
    -- (c) valley, increasing: 2
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (α₁ < 0 ∧ β₁ < 0) ∧ (0 < α₂ ∧ β₂ < 0) ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 2) ∧
    -- (c) valley, decreasing: 2
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (α₁ < 0 ∧ β₁ < 0) ∧ (α₂ < 0 ∧ 0 < β₂) ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 2) ∧
    -- (d) decreasing, increasing, `δ ≥ 0`: 2
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (α₁ < 0 ∧ 0 < β₁) ∧ (0 < α₂ ∧ β₂ < 0) ∧
      0 ≤ α₁ * β₂ - α₂ * β₁ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 2) ∧
    -- (d) decreasing, increasing, `δ < 0`: 4
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (α₁ < 0 ∧ 0 < β₁) ∧ (0 < α₂ ∧ β₂ < 0) ∧
      α₁ * β₂ - α₂ * β₁ < 0 ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 4) ∧
    -- (e) hump, hump: 4
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (0 < α₁ ∧ 0 < β₁) ∧ (0 < α₂ ∧ 0 < β₂) ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 4) ∧
    -- (f) hump, valley: 4
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (0 < α₁ ∧ 0 < β₁) ∧ (α₂ < 0 ∧ β₂ < 0) ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 4) ∧
    -- (g) hump, increasing, `σ₂ ≤ σ₁`: 3
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (0 < α₁ ∧ 0 < β₁) ∧ (0 < α₂ ∧ β₂ < 0) ∧
      α₂ + β₂ ≤ α₁ + β₁ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 3) ∧
    -- (g) hump, increasing, `σ₂ > σ₁`: 5
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (0 < α₁ ∧ 0 < β₁) ∧ (0 < α₂ ∧ β₂ < 0) ∧
      α₁ + β₁ < α₂ + β₂ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 5) ∧
    -- (g) hump, decreasing, `σ₂ ≤ σ₁`: 3
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (0 < α₁ ∧ 0 < β₁) ∧ (α₂ < 0 ∧ 0 < β₂) ∧
      α₂ + β₂ ≤ α₁ + β₁ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 3) ∧
    -- (g) hump, decreasing, `σ₂ > σ₁`: 5
    (∃ α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ, (0 < α₁ ∧ 0 < β₁) ∧ (α₂ < 0 ∧ 0 < β₂) ∧
      α₁ + β₁ < α₂ + β₂ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ Z α₁ β₁ α₂ β₂ γ₁ γ₂ = 5) := by
  sorry

end TwoTrinomials
