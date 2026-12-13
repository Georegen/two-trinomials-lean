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
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ 10 * z.1 ^ 5 + 7 * z.2 ^ 2 - 4 * z.2 = 0 ∧
      10 * z.2 ^ 5 + 7 * z.1 ^ 2 - 4 * z.1 = 0}.encard = 5 := by
  exact polynomial_system_exactly_five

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

theorem five_solutions_need_three_zeros (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (h5 : 5 ≤ {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard) :
    α₁ + β₁ < α₂ + β₂ ∧ ∃ w₁ w₂ w₃ : ℝ, α₁ / (α₁ + β₁) < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧
      ∀ w ∈ ({w₁, w₂, w₃} : Set ℝ),
        ((α₁ * (1 - w) - β₁ * w) - (α₂ * (1 - w) - β₂ * w))
          * ((α₁ * (1 - w) - β₁ * w) * (α₂ * (1 - w) - β₂ * w))
          + (α₁ * β₂ - α₂ * β₁) * (w * (1 - w)) = 0 := by
  rw [zeros_eq] at h5
  obtain ⟨T, hT, hTc⟩ := Set.exists_subset_encard_eq h5
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hTc
  have hcard : hfin.toFinset.card = 5 := by
    have : (hfin.toFinset.card : ℕ∞) = ((5 : ℕ) : ℕ∞) := by
      rw [← hfin.encard_eq_coe_toFinset_card, hTc]; rfl
    exact_mod_cast this
  have hZ : ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5 :=
    ⟨hfin.toFinset, hcard, fun x hx => hT (hfin.mem_toFinset.mp hx)⟩
  obtain ⟨hσ, w₁, w₂, w₃, h1, h2, h3, h4, z1, z2, z3⟩ :=
    prop_five_b_necessity hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ hZ
  refine ⟨hσ, w₁, w₂, w₃, h1, h2, h3, h4, fun w hw => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact z1
  · exact z2
  · exact z3

theorem five_solutions_iff_three_zeros (α₁ β₁ α₂ β₂ : ℝ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) (hσ : α₁ + β₁ < α₂ + β₂) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard = 5) ↔
    ∃ w₁ w₂ w₃ : ℝ, α₁ / (α₁ + β₁) < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧
      ∀ w ∈ ({w₁, w₂, w₃} : Set ℝ),
        ((α₁ * (1 - w) - β₁ * w) - (α₂ * (1 - w) - β₂ * w))
          * ((α₁ * (1 - w) - β₁ * w) * (α₂ * (1 - w) - β₂ * w))
          + (α₁ * β₂ - α₂ * β₁) * (w * (1 - w)) = 0 := by
  simp only [zeros_eq]
  rw [prop_five_b hα₁ hβ₁ hα₂ hβ₂ hσ]
  constructor
  · rintro ⟨w₁, w₂, w₃, h0, h12, h23, h3, z₁, z₂, z₃⟩
    refine ⟨w₁, w₂, w₃, h0, h12, h23, h3, fun w hw => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact z₁
    · exact z₂
    · exact z₃
  · rintro ⟨w₁, w₂, w₃, h0, h12, h23, h3, hw⟩
    exact ⟨w₁, w₂, w₃, h0, h12, h23, h3, hw w₁ (by simp), hw w₂ (by simp), hw w₃ (by simp)⟩

end TwoTrinomials
