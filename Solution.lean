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
    (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard = 5) ↔
    ∃ w₁ w₂ w₃ : ℝ, α₁ / (α₁ + β₁) < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧
      ∀ w ∈ ({w₁, w₂, w₃} : Set ℝ),
        ((α₁ * (1 - w) - β₁ * w) - (α₂ * (1 - w) - β₂ * w))
          * ((α₁ * (1 - w) - β₁ * w) * (α₂ * (1 - w) - β₂ * w))
          + (α₁ * β₂ - α₂ * β₁) * (w * (1 - w)) = 0 := by
  simp only [zeros_eq]
  rw [prop_five_b hα₁ hβ₁ hα₂ hβ₂]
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
  have e₁ : ℓ₁ = ℓ α₁ β₁ := funext fun t => hℓ₁ t
  have e₂ : ℓ₂ = ℓ α₂ β₂ := funext fun t => hℓ₂ t
  subst e₁ e₂
  have e₃ : N = SignChar.N α₁ β₁ α₂ β₂ := funext fun t => hN t
  subst e₃ hM
  have hA := theorem_A hα₁ hβ₁ hα₂ hβ₂ (fun x h0 h1 h => hturn ⟨x, h0, h1, h⟩) n
  constructor
  · rintro ⟨γ₁, γ₂, g1, g2, h⟩
    rw [zeros_eq] at h
    exact hA.mp ⟨γ₁, γ₂, g1, g2, zerosGE_iff_le_encard.mpr (by exact_mod_cast h)⟩
  · rintro ⟨y, hy⟩
    obtain ⟨γ₁, γ₂, g1, g2, h⟩ := hA.mpr ⟨y, hy⟩
    refine ⟨γ₁, γ₂, g1, g2, ?_⟩
    rw [zeros_eq]
    exact_mod_cast zerosGE_iff_le_encard.mp h

theorem three_zeros_of_infinite_slope (α₁ β₁ : ℝ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hβ₁' : β₁ < 1) :
    ∃ α₂ β₂ : ℝ, 0 < α₂ ∧ β₂ < 0 ∧ α₁ + β₁ < α₂ + β₂ ∧
      ∃ w₁ w₂ w₃ : ℝ, α₁ / (α₁ + β₁) < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧
        ∀ w ∈ ({w₁, w₂, w₃} : Set ℝ),
          ((α₁ * (1 - w) - β₁ * w) - (α₂ * (1 - w) - β₂ * w))
            * ((α₁ * (1 - w) - β₁ * w) * (α₂ * (1 - w) - β₂ * w))
            + (α₁ * β₂ - α₂ * β₁) * (w * (1 - w)) = 0 := by
  obtain ⟨α₂, β₂, hα₂, hβ₂, hσ, w₁, w₂, w₃, h0, h12, h23, h3, z₁, z₂, z₃⟩ :=
    prop_five_c hα₁ hβ₁ hβ₁'
  refine ⟨α₂, β₂, hα₂, hβ₂, hσ, w₁, w₂, w₃, h0, h12, h23, h3, fun w hw => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact z₁
  · exact z₂
  · exact z₃

theorem five_solutions_iff_infinite_slope (α₁ β₁ : ℝ) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) :
    (∃ α₂ β₂ γ₁ γ₂ : ℝ, 0 < α₂ ∧ β₂ < 0 ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ {t : ℝ | 0 < t ∧ t < 1 ∧
      γ₁ * t ^ α₁ * (1 - t) ^ β₁ + γ₂ * t ^ α₂ * (1 - t) ^ β₂ = 1}.encard = 5) ↔ β₁ < 1 := by
  simp only [zeros_eq]
  exact exists_five_iff hα₁ hβ₁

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
  simp only [hZ, zeros_eq]
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩ :=
    SignChar.table (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) hγ₁ hγ₂
  exact ⟨fun a b => by exact_mod_cast (t1 a b).encard_le,
    fun a b => by exact_mod_cast (t2 a b).encard_le,
    fun a b => by exact_mod_cast (t3 a b).encard_le,
    fun a b => by exact_mod_cast (t4 a b).encard_le,
    fun a b => by exact_mod_cast (t5 a b).encard_le,
    fun a b c => by exact_mod_cast (t6 a b c).encard_le,
    fun a b => by exact_mod_cast (t7 a b).encard_le,
    fun a b => by exact_mod_cast (t8 a b).encard_le,
    fun a b => by exact_mod_cast (t9 a b).encard_le,
    fun a b c => by exact_mod_cast (t10 a b c).encard_le,
    fun a b => by exact_mod_cast (t11 a b).encard_le,
    fun a b c => by exact_mod_cast (t12 a b c).encard_le,
    fun a b => by exact_mod_cast (t13 a b).encard_le⟩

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
  simp only [hZ, zeros_eq]
  obtain ⟨⟨a1, b1, c1, d1, g1, h1, s1, s1', p1, q1, z1⟩,
    ⟨a3, b3, c3, d3, g3, h3, s3, s3', p3, q3, z3⟩,
    ⟨a4, b4, c4, d4, g4, h4, s4, s4', p4, q4, z4⟩,
    ⟨a6, b6, c6, d6, g6, h6, s6, s6', e6, p6, q6, z6⟩,
    ⟨a7, b7, c7, d7, g7, h7, s7, s7', e7, p7, q7, z7⟩,
    ⟨a8, b8, c8, d8, g8, h8, s8, s8', p8, q8, z8⟩,
    ⟨a9, b9, c9, d9, g9, h9, s9, s9', p9, q9, z9⟩,
    ⟨a10, b10, c10, d10, g10, h10, s10, s10', e10, p10, q10, z10⟩,
    ⟨a11, b11, c11, d11, g11, h11, s11, s11', e11, p11, q11, z11⟩⟩ := SignChar.table_attained
  refine ⟨⟨a1, b1, c1, d1, g1, h1, s1, s1', p1, q1, ?_⟩,
    ⟨b1, a1, d1, c1, g1, h1, ⟨s1.2, s1.1⟩, ⟨s1'.2, s1'.1⟩, p1, q1, ?_⟩,
    ⟨a3, b3, c3, d3, g3, h3, s3, s3', p3, q3, ?_⟩,
    ⟨a4, b4, c4, d4, g4, h4, s4, s4', p4, q4, ?_⟩,
    ⟨b4, a4, d4, c4, g4, h4, ⟨s4.2, s4.1⟩, ⟨s4'.2, s4'.1⟩, p4, q4, ?_⟩,
    ⟨a6, b6, c6, d6, g6, h6, s6, s6', e6, p6, q6, ?_⟩,
    ⟨a7, b7, c7, d7, g7, h7, s7, s7', e7, p7, q7, ?_⟩,
    ⟨a8, b8, c8, d8, g8, h8, s8, s8', p8, q8, ?_⟩,
    ⟨a9, b9, c9, d9, g9, h9, s9, s9', p9, q9, ?_⟩,
    ⟨a10, b10, c10, d10, g10, h10, s10, s10', e10, p10, q10, ?_⟩,
    ⟨a11, b11, c11, d11, g11, h11, s11, s11', e11, p11, q11, ?_⟩,
    ⟨b10, a10, d10, c10, g10, h10, ⟨s10.2, s10.1⟩, ⟨s10'.2, s10'.1⟩, by linarith, p10, q10, ?_⟩,
    ⟨b11, a11, d11, c11, g11, h11, ⟨s11.2, s11.1⟩, ⟨s11'.2, s11'.1⟩, by linarith, p11, q11, ?_⟩⟩
  · exact_mod_cast encard_eq_of_zerosGE z1 ((SignChar.table p1 q1).1 s1 s1')
  · exact_mod_cast encard_eq_of_zerosGE z1.reflect
      ((SignChar.table p1 q1).2.1 ⟨s1.2, s1.1⟩ ⟨s1'.2, s1'.1⟩)
  · exact_mod_cast encard_eq_of_zerosGE z3 ((SignChar.table p3 q3).2.2.1 s3 s3')
  · exact_mod_cast encard_eq_of_zerosGE z4 ((SignChar.table p4 q4).2.2.2.1 s4 s4')
  · exact_mod_cast encard_eq_of_zerosGE z4.reflect
      ((SignChar.table p4 q4).2.2.2.2.1 ⟨s4.2, s4.1⟩ ⟨s4'.2, s4'.1⟩)
  · exact_mod_cast encard_eq_of_zerosGE z6 ((SignChar.table p6 q6).2.2.2.2.2.1 s6 s6' e6)
  · exact_mod_cast encard_eq_of_zerosGE z7 ((SignChar.table p7 q7).2.2.2.2.2.2.1 s7 s7')
  · exact_mod_cast encard_eq_of_zerosGE z8 ((SignChar.table p8 q8).2.2.2.2.2.2.2.1 s8 s8')
  · exact_mod_cast encard_eq_of_zerosGE z9 ((SignChar.table p9 q9).2.2.2.2.2.2.2.2.1 s9 s9')
  · exact_mod_cast encard_eq_of_zerosGE z10
      ((SignChar.table p10 q10).2.2.2.2.2.2.2.2.2.1 s10 s10' e10)
  · exact_mod_cast encard_eq_of_zerosGE z11
      ((SignChar.table p11 q11).2.2.2.2.2.2.2.2.2.2.1 s11 s11')
  · exact_mod_cast encard_eq_of_zerosGE z10.reflect
      ((SignChar.table p10 q10).2.2.2.2.2.2.2.2.2.2.2.1 ⟨s10.2, s10.1⟩ ⟨s10'.2, s10'.1⟩
        (by linarith))
  · exact_mod_cast encard_eq_of_zerosGE z11.reflect
      ((SignChar.table p11 q11).2.2.2.2.2.2.2.2.2.2.2.2 ⟨s11.2, s11.1⟩ ⟨s11'.2, s11'.1⟩)

end TwoTrinomials
