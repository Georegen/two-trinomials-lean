module

public import TwoTrinomials

public section

/-!
# Two trinomials: the proofs

The statements are copied from `Challenge.lean`; each proof translates the statement into the
notation of the development in `TwoTrinomials/` and applies the theorem proved there.
-/

open Real SignChar

namespace TwoTrinomials

theorem two_trinomials (k a b l p q : Fin 3 → ℝ) (hk : ∀ i, k i ≠ 0) (hl : ∀ i, l i ≠ 0)
    (hfin : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ ∑ i, k i * z.1 ^ a i * z.2 ^ b i = 0 ∧
      ∑ i, l i * z.1 ^ p i * z.2 ^ q i = 0}.Finite) :
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ ∑ i, k i * z.1 ^ a i * z.2 ^ b i = 0 ∧
      ∑ i, l i * z.1 ^ p i * z.2 ^ q i = 0}.encard ≤ 5 := by
  have hS : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ ∑ i, k i * z.1 ^ a i * z.2 ^ b i = 0 ∧
      ∑ i, l i * z.1 ^ p i * z.2 ^ q i = 0} =
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ (Trinomial.mk k a b).eval z.1 z.2 = 0 ∧
        (Trinomial.mk l p q).eval z.1 z.2 = 0} := by
    ext z; simp only [Set.mem_ofPred_eq, Trinomial.eval, mon, mul_assoc]
  rw [hS] at hfin ⊢
  exact two_trinomials_general (Trinomial.mk k a b) (Trinomial.mk l p q) hk hl hfin

theorem five_solutions :
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧
      z.1 ^ (5 : ℝ) * z.2 ^ (-1 : ℝ) + 174 / 125 * z.2 = 1 ∧
      z.2 ^ (5 : ℝ) * z.1 ^ (-1 : ℝ) + 174 / 125 * z.1 = 1}.encard = 5 := by
  rw [← paper_system_exactly_five]
  congr 1
  ext ⟨x, y⟩
  simp only [Sol, mon, Set.mem_ofPred_eq, rpow_zero, rpow_one, one_mul, mul_one]
  constructor
  · rintro ⟨hx, hy, h1, h2⟩
    exact ⟨hx, hy, by linarith, by linarith [mul_comm (y ^ (5 : ℝ)) (x ^ (-1 : ℝ))]⟩
  · rintro ⟨hx, hy, h1, h2⟩
    exact ⟨hx, hy, by linarith, by linarith [mul_comm (y ^ (5 : ℝ)) (x ^ (-1 : ℝ))]⟩

/-- The zero set of `f` is the solution set of the equation `... = 1`. -/
theorem zeros_eq (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) :
    {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1} =
    {t : ℝ | 0 < t ∧ t < 1 ∧ f α₁ β₁ α₂ β₂ γ₁ γ₂ t = 0} := by
  ext t
  simp only [Set.mem_ofPred_eq, f, s, mul_assoc]
  constructor
  · rintro ⟨h0, h1, h⟩; exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h⟩; exact ⟨h0, h1, by linarith⟩

theorem hump_increasing_three (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hσ : α₂ + β₂ ≤ α₁ + β₁) :
    {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard ≤ 3 := by
  rw [zeros_eq]
  exact (zerosLE_hump_increasing_three hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ hσ).encard_le

theorem hump_increasing_three_of_finite_slope (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) (hα₁ : 0 < α₁)
    (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hβ : 1 ≤ β₁) :
    {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard ≤ 3 := by
  rw [zeros_eq]
  exact (zerosLE_hump_increasing_three_finite_slope hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ hβ).encard_le

theorem at_most_five (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (h : ∃ t, 0 < t ∧ t < 1 ∧ γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ ≠ 1) :
    {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard ≤ 5 := by
  rw [zeros_eq]
  refine (zerosLE_five hγ₁ hγ₂ ?_).encard_le
  obtain ⟨t, h0, h1, ht⟩ := h
  refine ⟨t, h0, h1, fun hf => ht ?_⟩
  simp only [f, s, mul_assoc] at hf ⊢
  linarith

end TwoTrinomials
