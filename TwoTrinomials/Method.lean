module

public import Mathlib

@[expose] public section

/-!
# Two trinomials: sums of two sign-characteristic functions

This file and the ten other files listed below formalize the paper "Two trinomials revisited: exact
bounds for every sign pattern of the exponents, formally verified"
(preprint in preparation).  The notation follows the paper, except that the
variable is called `x` (the paper writes `λ`, which is reserved in Lean).

* `s α β x = x^α (1-x)^β` is a *sign-characteristic function* on `(0,1)`.  It is a *hump* if
  `α, β > 0`, a *valley* if `α, β < 0`, *increasing* if `α > 0 > β`, *decreasing* if
  `α < 0 < β`.
* `f = γ₁ s_{α₁,β₁} + γ₂ s_{α₂,β₂} - 1` with `γ₁, γ₂ > 0`.
* `ZerosLE g n` means that `g` has at most `n` zeros in `(0,1)`; the paper writes `Z(g) ≤ n`.
* `δ = α₁ β₂ - α₂ β₁` is always written out.

## Overview of the files

* this file: the method (Section 3 of the paper) and rows (a), (b), (c), (d) with `δ ≥ 0`,
  and (f) of Theorem 1;
* `Cubic.lean`: the cubic rule, rows (d) with `δ < 0`, (e), (g), and
  Theorem 1 as one statement `SignChar.table`;
* `FiniteSlope.lean`: Proposition 5(a), the bound three for a hump with `β₁ ≥ 1` plus an
  increasing term, as `SignChar.prop_five_a`;
* `ZeroExponents.lean`: zero exponents, Theorem 3 as `SignChar.table_all`;
* `Examples.lean`: the examples, Theorem 2 as `SignChar.table_attained`;
* `System.lean`: the reduction from two trinomials to `f`, the dependent case,
  and the bound five for the system as `SignChar.two_trinomials`.
* `ExactMaximum.lean`: Proposition 5(b), necessity, as `SignChar.prop_five_b_necessity`; the
  upper bound of Theorem A (`r` counts sign changes of `N`); limits of `φ`.
* `Attainment.lean`: zeros from alternating signs; attainment in rows (c) and (d) with `δ ≥ 0`.
* `Shapes.lean`: limits of `F_c`, attainment in all rows, Proposition 5(b) as
  `SignChar.prop_five_b`.
* `InfiniteSlope.lean`: Proposition 5(c) as `SignChar.prop_five_c`.
* `TheoremA.lean`: Theorem A with sign chains as `SignChar.theorem_A`.

## The method (Section 3 of the paper)

* `ℓ α β x = α (1-x) - β x`, with `x (1-x) s' = s ℓ` (`hasDerivAt_s`), and
  `x (1-x) f' = γ₁ s₁ ℓ₁ + γ₂ s₂ ℓ₂ =: crit` (`hasDerivAt_f`).
* **Step 1** (the mixed set): at a zero of `crit`, `ℓ₁` and `ℓ₂` have opposite signs or both
  vanish (`crit_ℓ₂`, `crit_ℓ₁`, `crit_ℓ₂_eq_zero`).
* **Step 2** (one logarithm): where `ℓ₁ ℓ₂ ≠ 0`, a zero of `crit` satisfies
  `φ = log γ₂ - log γ₁` with the log-ratio `φ = log (s₁ |ℓ₁|) - log (s₂ |ℓ₂|)`
  (`φ_eq_of_crit`).
* **Step 3** (one derivative): `φ' = (α₁-α₂)/x - (β₁-β₂)/(1-x) + δ/(ℓ₁ ℓ₂)` (`hasDerivAt_φ`),
  which also equals `(ℓ₁-ℓ₂)/(x(1-x)) + δ/(ℓ₁ ℓ₂)` (`φ'_eq`) and `N/(x(1-x) ℓ₁ ℓ₂)`
  (`φ'_eq_N`), with the values of the cubic `N` in `N_zero`, `N_one`, `N_of_ℓ₁_eq_zero`,
  `N_of_ℓ₂_eq_zero`.
* **Two lemmas on a pair of terms**: `φ' < 0` where `ℓ₁ < 0 < ℓ₂` and `δ ≥ 0` (`φ'_neg`, with
  the mirror statement `φ'_pos`), and `φ'` is strictly decreasing where `ℓ₁ > 0 > ℓ₂`, if
  `α₁ > α₂`, `β₁ > β₂`, `α₁ + β₁ > 0 > α₂ + β₂` and `δ ≥ 0` (`φ'_anti`).  They are stated with
  exactly these hypotheses, not for particular shapes.
* **Counting**: `Z(f) ≤ 1 + Z(f')` (`ZerosLE.f_of_crit`); the **sign rule** (`sign_rule_neg`,
  `sign_rule_pos`) and the **concave rule** (`concave_rule`).

Row (b) is proved with the sign rule: at a critical point of two valleys, `δ` and `ℓ₁` have
opposite signs, by `ℓ_wronskian`.  (The paper uses convexity.)
-/

open Real Set

namespace SignChar

/-! ## Counting zeros in `(0,1)` -/

/-- `ZerosLE g n`: the function `g` has at most `n` zeros in `(0,1)`.  In the paper: `Z(g) ≤ n`. -/
def ZerosLE (g : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ t : Finset ℝ, (∀ x ∈ t, 0 < x ∧ x < 1 ∧ g x = 0) → t.card ≤ n

/-- To show `Z(g) ≤ n`, it suffices to exclude `n + 1` zeros `e 0 < e 1 < ⋯ < e n`. -/
theorem zerosLE_of_no_chain {g : ℝ → ℝ} {n : ℕ}
    (h : ∀ e : Fin (n + 1) → ℝ, StrictMono e → (∀ i, 0 < e i ∧ e i < 1 ∧ g (e i) = 0) → False) :
    ZerosLE g n := by
  intro t ht
  by_contra hc
  obtain ⟨u, hut, hu⟩ := Finset.exists_subset_card_eq (show n + 1 ≤ t.card by omega)
  exact h (u.orderEmbOfFin hu) (u.orderEmbOfFin hu).strictMono
    (fun i => ht _ (hut (Finset.orderEmbOfFin_mem u hu i)))

/-- `Z(g) ≤ n` as a statement about the cardinality of the zero set. -/
theorem ZerosLE.encard_le {g : ℝ → ℝ} {n : ℕ} (h : ZerosLE g n) :
    {x : ℝ | 0 < x ∧ x < 1 ∧ g x = 0}.encard ≤ n := by
  by_contra hc
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ {x : ℝ | 0 < x ∧ x < 1 ∧ g x = 0}.encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hc)
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h1
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
  have hle := h hfin.toFinset (fun x hx => hts (hfin.mem_toFinset.mp hx))
  have hcard : (hfin.toFinset.card : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by
    rw [← hfin.encard_eq_coe_toFinset_card, ht]
  have : hfin.toFinset.card = n + 1 := by exact_mod_cast hcard
  omega

/-! ## Sign-characteristic functions and the linear functions `ℓ` -/

/-- The sign-characteristic function `s_{α,β}(x) = x^α (1-x)^β`. -/
noncomputable def s (α β x : ℝ) : ℝ := x ^ α * (1 - x) ^ β

/-- The linear function `ℓ_{α,β}(x) = α (1-x) - β x`; it satisfies `x (1-x) s' = s ℓ`. -/
def ℓ (α β x : ℝ) : ℝ := α * (1 - x) - β * x

theorem s_pos (α β : ℝ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < s α β x :=
  mul_pos (rpow_pos_of_pos h0 α) (rpow_pos_of_pos (sub_pos.mpr h1) β)

theorem log_s (α β : ℝ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    log (s α β x) = α * log x + β * log (1 - x) := by
  have h1' : (0 : ℝ) < 1 - x := sub_pos.mpr h1
  rw [s, log_mul (rpow_pos_of_pos h0 α).ne' (rpow_pos_of_pos h1' β).ne', log_rpow h0,
    log_rpow h1']

/-- `x (1-x) s' = s ℓ`. -/
theorem hasDerivAt_s (α β : ℝ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (s α β) (s α β x * ℓ α β x / (x * (1 - x))) x := by
  have hx : (1 : ℝ) - x ≠ 0 := (sub_pos.mpr h1).ne'
  have d1 : HasDerivAt (fun y : ℝ => y ^ α) (α * x ^ (α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl h0.ne')
  have d2 : HasDerivAt (fun y : ℝ => (1 - y) ^ β) (-1 * β * (1 - x) ^ (β - 1)) x :=
    ((hasDerivAt_id' x).const_sub 1).rpow_const (Or.inl hx)
  have key : HasDerivAt (s α β)
      (α * x ^ (α - 1) * (1 - x) ^ β + x ^ α * (-1 * β * (1 - x) ^ (β - 1))) x := d1.mul d2
  convert key using 1
  rw [rpow_sub_one h0.ne', rpow_sub_one hx]
  simp only [s, ℓ]
  field_simp
  ring

/-- `ℓ₁' ℓ₂ - ℓ₁ ℓ₂' = δ`: the Wronskian of the two linear functions is the constant `δ`. -/
theorem ℓ_wronskian (α₁ β₁ α₂ β₂ x : ℝ) :
    -(α₁ + β₁) * ℓ α₂ β₂ x + (α₂ + β₂) * ℓ α₁ β₁ x = α₁ * β₂ - α₂ * β₁ := by
  simp only [ℓ]; ring

theorem ℓ_sub (α β x y : ℝ) : ℓ α β x - ℓ α β y = (α + β) * (y - x) := by
  simp only [ℓ]; ring

/-- `ℓ` is decreasing if `α + β > 0`, in particular for a hump. -/
theorem ℓ_lt_of_sum_pos {α β x y : ℝ} (h : 0 < α + β) (hxy : x < y) : ℓ α β y < ℓ α β x := by
  have := ℓ_sub α β x y
  have : 0 < (α + β) * (y - x) := mul_pos h (sub_pos.mpr hxy)
  linarith

/-- `ℓ` is increasing if `α + β < 0`, in particular for a valley. -/
theorem ℓ_lt_of_sum_neg {α β x y : ℝ} (h : α + β < 0) (hxy : x < y) : ℓ α β x < ℓ α β y := by
  have := ℓ_sub α β x y
  have : (α + β) * (y - x) < 0 := mul_neg_of_neg_of_pos h (sub_pos.mpr hxy)
  linarith

/-- For an increasing term, `ℓ > 0` on `(0,1)`. -/
theorem ℓ_pos_of_increasing {α β x : ℝ} (hα : 0 < α) (hβ : β < 0) (h0 : 0 < x) (h1 : x < 1) :
    0 < ℓ α β x := by
  have := mul_pos hα (sub_pos.mpr h1)
  have := mul_neg_of_neg_of_pos hβ h0
  simp only [ℓ]
  linarith

/-- For a decreasing term, `ℓ < 0` on `(0,1)`. -/
theorem ℓ_neg_of_decreasing {α β x : ℝ} (hα : α < 0) (hβ : 0 < β) (h0 : 0 < x) (h1 : x < 1) :
    ℓ α β x < 0 := by
  have := mul_neg_of_neg_of_pos hα (sub_pos.mpr h1)
  have := mul_pos hβ h0
  simp only [ℓ]
  linarith

/-! ## The function `f`, its derivative, and Rolle's theorem -/

section Defs

variable (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ)

/-- `f = γ₁ s_{α₁,β₁} + γ₂ s_{α₂,β₂} - 1`. -/
noncomputable def f (x : ℝ) : ℝ := γ₁ * s α₁ β₁ x + γ₂ * s α₂ β₂ x - 1

/-- The numerator of the derivative: `x (1-x) f'(x) = γ₁ s₁ ℓ₁ + γ₂ s₂ ℓ₂`.
Its zeros in `(0,1)` are the critical points of `f`. -/
noncomputable def crit (x : ℝ) : ℝ :=
  γ₁ * s α₁ β₁ x * ℓ α₁ β₁ x + γ₂ * s α₂ β₂ x * ℓ α₂ β₂ x

/-- `φ = log (s₁ |ℓ₁|) - log (s₂ |ℓ₂|)`, written as
`(α₁-α₂) log x + (β₁-β₂) log (1-x) + log |ℓ₁| - log |ℓ₂|` (recall `Real.log x = log |x|`). -/
noncomputable def φ (x : ℝ) : ℝ :=
  (α₁ - α₂) * log x + (β₁ - β₂) * log (1 - x) + log (ℓ α₁ β₁ x) - log (ℓ α₂ β₂ x)

/-- The derivative of `φ`: `(α₁-α₂)/x - (β₁-β₂)/(1-x) + δ/(ℓ₁ ℓ₂)`. -/
noncomputable def φ' (x : ℝ) : ℝ :=
  (α₁ - α₂) / x - (β₁ - β₂) / (1 - x) + (α₁ * β₂ - α₂ * β₁) / (ℓ α₁ β₁ x * ℓ α₂ β₂ x)

/-- The cubic `N = (ℓ₁-ℓ₂) ℓ₁ ℓ₂ + δ x (1-x)`, the numerator of `φ'`. -/
def N (x : ℝ) : ℝ :=
  (ℓ α₁ β₁ x - ℓ α₂ β₂ x) * (ℓ α₁ β₁ x * ℓ α₂ β₂ x) + (α₁ * β₂ - α₂ * β₁) * (x * (1 - x))

end Defs

variable {α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ}

/-- `x (1-x) f' = γ₁ s₁ ℓ₁ + γ₂ s₂ ℓ₂`. -/
theorem hasDerivAt_f {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (f α₁ β₁ α₂ β₂ γ₁ γ₂) (crit α₁ β₁ α₂ β₂ γ₁ γ₂ x / (x * (1 - x))) x := by
  have key : HasDerivAt (f α₁ β₁ α₂ β₂ γ₁ γ₂)
      (γ₁ * (s α₁ β₁ x * ℓ α₁ β₁ x / (x * (1 - x)))
        + γ₂ * (s α₂ β₂ x * ℓ α₂ β₂ x / (x * (1 - x)))) x :=
    (((hasDerivAt_s α₁ β₁ h0 h1).const_mul γ₁).add
      ((hasDerivAt_s α₂ β₂ h0 h1).const_mul γ₂)).sub_const 1
  convert key using 1
  simp only [crit]
  ring

/-- Rolle's theorem for `f`: between two zeros of `f` there is a critical point. -/
theorem exists_crit {u v : ℝ} (h0 : 0 < u) (huv : u < v) (h1 : v < 1)
    (hu : f α₁ β₁ α₂ β₂ γ₁ γ₂ u = 0) (hv : f α₁ β₁ α₂ β₂ γ₁ γ₂ v = 0) :
    ∃ z, u < z ∧ z < v ∧ crit α₁ β₁ α₂ β₂ γ₁ γ₂ z = 0 := by
  have hd : ∀ x ∈ Icc u v, HasDerivAt (f α₁ β₁ α₂ β₂ γ₁ γ₂)
      (crit α₁ β₁ α₂ β₂ γ₁ γ₂ x / (x * (1 - x))) x := fun x hx =>
    hasDerivAt_f (h0.trans_le hx.1) (hx.2.trans_lt h1)
  obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero huv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (hu.trans hv.symm)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hne : z * (1 - z) ≠ 0 := (mul_pos (h0.trans hz.1) (sub_pos.mpr (hz.2.trans h1))).ne'
  exact ⟨z, hz.1, hz.2, (div_eq_zero_iff.mp hz0).resolve_right hne⟩

/-- **Counting, first part**: `Z(f) ≤ 1 + Z(f')`. -/
theorem ZerosLE.f_of_crit {n : ℕ} (h : ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) n) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (n + 1) := by
  apply zerosLE_of_no_chain
  intro e he hz
  have key : ∀ i : Fin (n + 1), ∃ y, e i.castSucc < y ∧ y < e i.succ ∧
      crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0 := fun i =>
    exists_crit (hz i.castSucc).1 (he (Fin.castSucc_lt_succ_iff.mpr le_rfl)) (hz i.succ).2.1
      (hz i.castSucc).2.2 (hz i.succ).2.2
  choose y hy1 hy2 hy3 using key
  have hmono : StrictMono y := by
    intro i j hij
    have : e i.succ ≤ e j.castSucc := he.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    exact (hy2 i).trans_le (this.trans (hy1 j).le)
  have hcard := h (Finset.univ.image y) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hz i.castSucc).1.trans (hy1 i), (hy2 i).trans (hz i.succ).2.1, hy3 i⟩)
  rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
    at hcard
  omega

/-! ## Step 1: the mixed set -/

/-- Two positive multiples that cancel have opposite signs. -/
theorem opp_sign {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p * x + q * y = 0) :
    (0 < x → y < 0) ∧ (x < 0 → 0 < y) := by
  constructor
  · intro hx
    by_contra hy
    have := mul_pos hp hx
    have := mul_nonneg hq.le (not_lt.mp hy)
    linarith
  · intro hx
    by_contra hy
    have := mul_neg_of_pos_of_neg hp hx
    have := mul_nonpos_of_nonneg_of_nonpos hq.le (not_lt.mp hy)
    linarith

/-- At a critical point, the sign of `ℓ₁` determines the opposite sign of `ℓ₂`. -/
theorem crit_ℓ₂ (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {y : ℝ} (h0 : 0 < y) (h1 : y < 1)
    (hc : crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0) :
    (0 < ℓ α₁ β₁ y → ℓ α₂ β₂ y < 0) ∧ (ℓ α₁ β₁ y < 0 → 0 < ℓ α₂ β₂ y) :=
  opp_sign (mul_pos hγ₁ (s_pos α₁ β₁ h0 h1)) (mul_pos hγ₂ (s_pos α₂ β₂ h0 h1)) hc

/-- At a critical point, the sign of `ℓ₂` determines the opposite sign of `ℓ₁`. -/
theorem crit_ℓ₁ (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {y : ℝ} (h0 : 0 < y) (h1 : y < 1)
    (hc : crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0) :
    (0 < ℓ α₂ β₂ y → ℓ α₁ β₁ y < 0) ∧ (ℓ α₂ β₂ y < 0 → 0 < ℓ α₁ β₁ y) :=
  opp_sign (mul_pos hγ₂ (s_pos α₂ β₂ h0 h1)) (mul_pos hγ₁ (s_pos α₁ β₁ h0 h1))
    (by simp only [crit] at hc; linarith)

/-- At a critical point where `ℓ₁` vanishes, `ℓ₂` vanishes as well. -/
theorem crit_ℓ₂_eq_zero (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {y : ℝ} (h0 : 0 < y) (h1 : y < 1)
    (hc : crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0) (h : ℓ α₁ β₁ y = 0) : ℓ α₂ β₂ y = 0 := by
  rcases lt_trichotomy (ℓ α₂ β₂ y) 0 with h2 | h2 | h2
  · have := (crit_ℓ₁ hγ₁ hγ₂ h0 h1 hc).2 h2
    linarith
  · exact h2
  · have := (crit_ℓ₁ hγ₁ hγ₂ h0 h1 hc).1 h2
    linarith

/-! ## Step 2: logarithms -/

/-- At a critical point where `ℓ₁ ℓ₂ ≠ 0`, we have `φ = log γ₂ - log γ₁`. -/
theorem φ_eq_of_crit (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {y : ℝ} (h0 : 0 < y) (h1 : y < 1)
    (hc : crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0) (hl₁ : ℓ α₁ β₁ y ≠ 0) (hl₂ : ℓ α₂ β₂ y ≠ 0) :
    φ α₁ β₁ α₂ β₂ y = log γ₂ - log γ₁ := by
  have s1 := s_pos α₁ β₁ h0 h1
  have s2 := s_pos α₂ β₂ h0 h1
  have h : γ₁ * s α₁ β₁ y * ℓ α₁ β₁ y = -(γ₂ * s α₂ β₂ y * ℓ α₂ β₂ y) := by
    simp only [crit] at hc; linarith
  have h' := congrArg Real.log h
  rw [log_neg_eq_log, log_mul (mul_pos hγ₁ s1).ne' hl₁, log_mul hγ₁.ne' s1.ne',
    log_mul (mul_pos hγ₂ s2).ne' hl₂, log_mul hγ₂.ne' s2.ne', log_s α₁ β₁ h0 h1,
    log_s α₂ β₂ h0 h1] at h'
  simp only [φ]
  linear_combination h'

/-! ## Step 3: one derivative -/

/-- `φ` has derivative `φ'` wherever `ℓ₁ ℓ₂ ≠ 0`. -/
theorem hasDerivAt_φ {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hl₁ : ℓ α₁ β₁ x ≠ 0)
    (hl₂ : ℓ α₂ β₂ x ≠ 0) :
    HasDerivAt (φ α₁ β₁ α₂ β₂) (φ' α₁ β₁ α₂ β₂ x) x := by
  have hx : (1 : ℝ) - x ≠ 0 := (sub_pos.mpr h1).ne'
  have d1 : HasDerivAt (fun y : ℝ => (α₁ - α₂) * log y) ((α₁ - α₂) * x⁻¹) x :=
    (Real.hasDerivAt_log h0.ne').const_mul _
  have d2 : HasDerivAt (fun y : ℝ => (β₁ - β₂) * log (1 - y)) ((β₁ - β₂) * (-1 / (1 - x))) x :=
    (((hasDerivAt_id' x).const_sub 1).log hx).const_mul _
  have l1 : HasDerivAt (ℓ α₁ β₁) (-(α₁ + β₁)) x := by
    have h : HasDerivAt (fun y : ℝ => α₁ * (1 - y) - β₁ * y) (α₁ * -1 - β₁ * 1) x :=
      (((hasDerivAt_id' x).const_sub 1).const_mul α₁).sub ((hasDerivAt_id' x).const_mul β₁)
    have e : α₁ * -1 - β₁ * 1 = -(α₁ + β₁) := by ring
    rw [e] at h
    exact h
  have l2 : HasDerivAt (ℓ α₂ β₂) (-(α₂ + β₂)) x := by
    have h : HasDerivAt (fun y : ℝ => α₂ * (1 - y) - β₂ * y) (α₂ * -1 - β₂ * 1) x :=
      (((hasDerivAt_id' x).const_sub 1).const_mul α₂).sub ((hasDerivAt_id' x).const_mul β₂)
    have e : α₂ * -1 - β₂ * 1 = -(α₂ + β₂) := by ring
    rw [e] at h
    exact h
  have d3 : HasDerivAt (fun y : ℝ => log (ℓ α₁ β₁ y)) (-(α₁ + β₁) / ℓ α₁ β₁ x) x := l1.log hl₁
  have d4 : HasDerivAt (fun y : ℝ => log (ℓ α₂ β₂ y)) (-(α₂ + β₂) / ℓ α₂ β₂ x) x := l2.log hl₂
  have key : HasDerivAt (φ α₁ β₁ α₂ β₂)
      ((α₁ - α₂) * x⁻¹ + (β₁ - β₂) * (-1 / (1 - x)) + -(α₁ + β₁) / ℓ α₁ β₁ x
        - -(α₂ + β₂) / ℓ α₂ β₂ x) x := ((d1.add d2).add d3).sub d4
  convert key using 1
  have hw := ℓ_wronskian α₁ β₁ α₂ β₂ x
  simp only [φ']
  rw [← hw]
  field_simp
  ring

/-- The middle expression for `φ'`: `(ℓ₁-ℓ₂)/(x(1-x)) + δ/(ℓ₁ ℓ₂)`. -/
theorem φ'_eq {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    φ' α₁ β₁ α₂ β₂ x = (ℓ α₁ β₁ x - ℓ α₂ β₂ x) / (x * (1 - x))
      + (α₁ * β₂ - α₂ * β₁) / (ℓ α₁ β₁ x * ℓ α₂ β₂ x) := by
  have h1' : 0 < 1 - x := sub_pos.mpr h1
  have e : (α₁ - α₂) / x - (β₁ - β₂) / (1 - x)
      = (ℓ α₁ β₁ x - ℓ α₂ β₂ x) / (x * (1 - x)) := by
    simp only [ℓ]; field_simp; ring
  simp only [φ']
  rw [e]

/-- `φ' = N / (x (1-x) ℓ₁ ℓ₂)`. -/
theorem φ'_eq_N {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hl₁ : ℓ α₁ β₁ x ≠ 0)
    (hl₂ : ℓ α₂ β₂ x ≠ 0) :
    φ' α₁ β₁ α₂ β₂ x = N α₁ β₁ α₂ β₂ x / (x * (1 - x) * (ℓ α₁ β₁ x * ℓ α₂ β₂ x)) := by
  have h1' : (1 : ℝ) - x ≠ 0 := (sub_pos.mpr h1).ne'
  have hx : x ≠ 0 := h0.ne'
  rw [φ'_eq h0 h1, N]
  field_simp

/-- `N(0) = α₁ α₂ (α₁ - α₂)`. -/
theorem N_zero (α₁ β₁ α₂ β₂ : ℝ) : N α₁ β₁ α₂ β₂ 0 = α₁ * α₂ * (α₁ - α₂) := by
  simp only [N, ℓ]; ring

/-- `N(1) = -β₁ β₂ (β₁ - β₂)`. -/
theorem N_one (α₁ β₁ α₂ β₂ : ℝ) : N α₁ β₁ α₂ β₂ 1 = -(β₁ * β₂ * (β₁ - β₂)) := by
  simp only [N, ℓ]; ring

/-- `N = δ x (1-x)` at a zero of `ℓ₁`. -/
theorem N_of_ℓ₁_eq_zero {x : ℝ} (h : ℓ α₁ β₁ x = 0) :
    N α₁ β₁ α₂ β₂ x = (α₁ * β₂ - α₂ * β₁) * (x * (1 - x)) := by
  simp only [N, h]; ring

/-- `N = δ x (1-x)` at a zero of `ℓ₂`. -/
theorem N_of_ℓ₂_eq_zero {x : ℝ} (h : ℓ α₂ β₂ x = 0) :
    N α₁ β₁ α₂ β₂ x = (α₁ * β₂ - α₂ * β₁) * (x * (1 - x)) := by
  simp only [N, h]; ring

/-- Rolle's theorem for `φ`: if `φ` takes the same value at two points of an interval on which
`ℓ₁ ℓ₂ ≠ 0`, then `φ'` vanishes in between. -/
theorem exists_φ'_eq_zero {u v : ℝ} (h0 : 0 < u) (huv : u < v) (h1 : v < 1)
    (hl₁ : ∀ x ∈ Icc u v, ℓ α₁ β₁ x ≠ 0) (hl₂ : ∀ x ∈ Icc u v, ℓ α₂ β₂ x ≠ 0)
    (he : φ α₁ β₁ α₂ β₂ u = φ α₁ β₁ α₂ β₂ v) :
    ∃ z, u < z ∧ z < v ∧ φ' α₁ β₁ α₂ β₂ z = 0 := by
  have hd : ∀ x ∈ Icc u v, HasDerivAt (φ α₁ β₁ α₂ β₂) (φ' α₁ β₁ α₂ β₂ x) x := fun x hx =>
    hasDerivAt_φ (h0.trans_le hx.1) (hx.2.trans_lt h1) (hl₁ x hx) (hl₂ x hx)
  obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero huv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) he
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact ⟨z, hz.1, hz.2, hz0⟩

/-! ## Counting: the sign rule -/

/-- **Lemma (monotone log-ratio).** If `ℓ₁ < 0 < ℓ₂` and `δ ≥ 0`, then `φ' < 0`.  No assumption on
the shapes of the two terms is used. -/
theorem φ'_neg (hδ : 0 ≤ α₁ * β₂ - α₂ * β₁) {z : ℝ} (h0 : 0 < z) (h1 : z < 1)
    (hl₁ : ℓ α₁ β₁ z < 0) (hl₂ : 0 < ℓ α₂ β₂ z) : φ' α₁ β₁ α₂ β₂ z < 0 := by
  have t1 : (ℓ α₁ β₁ z - ℓ α₂ β₂ z) / (z * (1 - z)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos h0 (sub_pos.mpr h1))
  have t2 : (α₁ * β₂ - α₂ * β₁) / (ℓ α₁ β₁ z * ℓ α₂ β₂ z) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hδ (mul_neg_of_neg_of_pos hl₁ hl₂).le
  rw [φ'_eq h0 h1]
  linarith

/-- The mirror statement of the lemma on a monotone log-ratio: if `ℓ₁ > 0 > ℓ₂` and `δ ≤ 0`, then
`φ' > 0`. -/
theorem φ'_pos (hδ : α₁ * β₂ - α₂ * β₁ ≤ 0) {z : ℝ} (h0 : 0 < z) (h1 : z < 1)
    (hl₁ : 0 < ℓ α₁ β₁ z) (hl₂ : ℓ α₂ β₂ z < 0) : 0 < φ' α₁ β₁ α₂ β₂ z := by
  have t1 : 0 < (ℓ α₁ β₁ z - ℓ α₂ β₂ z) / (z * (1 - z)) :=
    div_pos (by linarith) (mul_pos h0 (sub_pos.mpr h1))
  have t2 : 0 ≤ (α₁ * β₂ - α₂ * β₁) / (ℓ α₁ β₁ z * ℓ α₂ β₂ z) :=
    div_nonneg_of_nonpos hδ (mul_neg_of_pos_of_neg hl₁ hl₂).le
  rw [φ'_eq h0 h1]
  linarith

/-- **Sign rule**, case `ℓ₁ < 0 < ℓ₂` and `δ ≥ 0`: an interval `[u,v]` on which these signs hold
does not contain two critical points `u < v`. -/
theorem sign_rule_neg (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hδ : 0 ≤ α₁ * β₂ - α₂ * β₁) {u v : ℝ}
    (h0 : 0 < u) (huv : u < v) (h1 : v < 1)
    (hl₁ : ∀ x ∈ Icc u v, ℓ α₁ β₁ x < 0) (hl₂ : ∀ x ∈ Icc u v, 0 < ℓ α₂ β₂ x)
    (cu : crit α₁ β₁ α₂ β₂ γ₁ γ₂ u = 0) (cv : crit α₁ β₁ α₂ β₂ γ₁ γ₂ v = 0) : False := by
  have hu : u ∈ Icc u v := left_mem_Icc.mpr huv.le
  have hv : v ∈ Icc u v := right_mem_Icc.mpr huv.le
  have eu := φ_eq_of_crit hγ₁ hγ₂ h0 (huv.trans h1) cu (hl₁ u hu).ne (hl₂ u hu).ne'
  have ev := φ_eq_of_crit hγ₁ hγ₂ (h0.trans huv) h1 cv (hl₁ v hv).ne (hl₂ v hv).ne'
  obtain ⟨z, hz1, hz2, hz0⟩ := exists_φ'_eq_zero h0 huv h1 (fun x hx => (hl₁ x hx).ne)
    (fun x hx => (hl₂ x hx).ne') (eu.trans ev.symm)
  have hzI : z ∈ Icc u v := ⟨hz1.le, hz2.le⟩
  have := φ'_neg hδ (h0.trans hz1) (hz2.trans h1) (hl₁ z hzI) (hl₂ z hzI)
  linarith

/-- **Sign rule**, case `ℓ₁ > 0 > ℓ₂` and `δ ≤ 0`. -/
theorem sign_rule_pos (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hδ : α₁ * β₂ - α₂ * β₁ ≤ 0) {u v : ℝ}
    (h0 : 0 < u) (huv : u < v) (h1 : v < 1)
    (hl₁ : ∀ x ∈ Icc u v, 0 < ℓ α₁ β₁ x) (hl₂ : ∀ x ∈ Icc u v, ℓ α₂ β₂ x < 0)
    (cu : crit α₁ β₁ α₂ β₂ γ₁ γ₂ u = 0) (cv : crit α₁ β₁ α₂ β₂ γ₁ γ₂ v = 0) : False := by
  have hu : u ∈ Icc u v := left_mem_Icc.mpr huv.le
  have hv : v ∈ Icc u v := right_mem_Icc.mpr huv.le
  have eu := φ_eq_of_crit hγ₁ hγ₂ h0 (huv.trans h1) cu (hl₁ u hu).ne' (hl₂ u hu).ne
  have ev := φ_eq_of_crit hγ₁ hγ₂ (h0.trans huv) h1 cv (hl₁ v hv).ne' (hl₂ v hv).ne
  obtain ⟨z, hz1, hz2, hz0⟩ := exists_φ'_eq_zero h0 huv h1 (fun x hx => (hl₁ x hx).ne')
    (fun x hx => (hl₂ x hx).ne) (eu.trans ev.symm)
  have hzI : z ∈ Icc u v := ⟨hz1.le, hz2.le⟩
  have := φ'_pos hδ (h0.trans hz1) (hz2.trans h1) (hl₁ z hzI) (hl₂ z hzI)
  linarith

/-! ## The symmetry `x ↦ 1 - x` -/

theorem s_reflect (α β x : ℝ) : s α β (1 - x) = s β α x := by
  simp only [s]
  rw [sub_sub_cancel]
  ring

theorem f_reflect (α₁ β₁ α₂ β₂ γ₁ γ₂ x : ℝ) :
    f α₁ β₁ α₂ β₂ γ₁ γ₂ (1 - x) = f β₁ α₁ β₂ α₂ γ₁ γ₂ x := by
  simp only [f, s_reflect]

/-- Replacing `x` by `1 - x` exchanges the roles of `α` and `β` and keeps the number of zeros. -/
theorem ZerosLE.reflect {n : ℕ} (h : ZerosLE (f β₁ α₁ β₂ α₂ γ₁ γ₂) n) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) n := by
  intro t ht
  have hinj : Function.Injective (fun x : ℝ => 1 - x) := fun x y (hxy : 1 - x = 1 - y) => by
    linarith
  have := h (t.image (fun x => 1 - x)) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p, q, r⟩ := ht y hy
    refine ⟨by linarith, by linarith, ?_⟩
    rw [f_reflect]
    exact r)
  rwa [Finset.card_image_of_injective _ hinj] at this

/-! ## Row (a): two terms of the same monotone type -/

/-- **Row (a)**: two increasing terms give at most one zero. -/
theorem zerosLE_both_increasing (hα₁ : 0 < α₁) (hβ₁ : β₁ < 0) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1 := by
  refine ZerosLE.f_of_crit (n := 0) ?_
  apply zerosLE_of_no_chain
  intro e _ hz
  obtain ⟨h0, h1, hc⟩ := hz 0
  have := mul_pos (mul_pos hγ₁ (s_pos α₁ β₁ h0 h1)) (ℓ_pos_of_increasing hα₁ hβ₁ h0 h1)
  have := mul_pos (mul_pos hγ₂ (s_pos α₂ β₂ h0 h1)) (ℓ_pos_of_increasing hα₂ hβ₂ h0 h1)
  simp only [crit] at hc
  linarith

/-- **Row (a)**: two decreasing terms give at most one zero. -/
theorem zerosLE_both_decreasing (hα₁ : α₁ < 0) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1 :=
  (zerosLE_both_increasing hβ₁ hα₁ hβ₂ hα₂ hγ₁ hγ₂).reflect

/-! ## Row (d): decreasing and increasing, `δ ≥ 0` -/

/-- **Row (d)**: a decreasing term plus an increasing term with `δ ≥ 0` give at most two
zeros. -/
theorem zerosLE_decreasing_increasing (hα₁ : α₁ < 0) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂)
    (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hδ : 0 ≤ α₁ * β₂ - α₂ * β₁) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  refine ZerosLE.f_of_crit (n := 1) ?_
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  obtain ⟨p0, -, c0⟩ := hz 0
  obtain ⟨-, q1, c1⟩ := hz 1
  exact sign_rule_neg hγ₁ hγ₂ hδ p0 h01 q1
    (fun x hx => ℓ_neg_of_decreasing hα₁ hβ₁ (p0.trans_le hx.1) (hx.2.trans_lt q1))
    (fun x hx => ℓ_pos_of_increasing hα₂ hβ₂ (p0.trans_le hx.1) (hx.2.trans_lt q1)) c0 c1

/-! ## Row (c): valley and monotone -/

/-- **Row (c)**: a valley plus an increasing term give at most two zeros. -/
theorem zerosLE_valley_increasing (hα₁ : α₁ < 0) (hβ₁ : β₁ < 0) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  have hδ : 0 ≤ α₁ * β₂ - α₂ * β₁ := by
    have := mul_pos_of_neg_of_neg hα₁ hβ₂
    have := mul_neg_of_pos_of_neg hα₂ hβ₁
    linarith
  refine ZerosLE.f_of_crit (n := 1) ?_
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  obtain ⟨p0, -, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  -- the increasing term rises everywhere, so at a critical point the valley falls
  have l2 : ∀ x ∈ Icc (e 0) (e 1), 0 < ℓ α₂ β₂ x := fun x hx =>
    ℓ_pos_of_increasing hα₂ hβ₂ (p0.trans_le hx.1) (hx.2.trans_lt q1)
  have l1v : ℓ α₁ β₁ (e 1) < 0 :=
    (crit_ℓ₁ hγ₁ hγ₂ p1 q1 c1).1 (l2 _ (right_mem_Icc.mpr h01.le))
  have l1 : ∀ x ∈ Icc (e 0) (e 1), ℓ α₁ β₁ x < 0 := by
    intro x hx
    rcases hx.2.eq_or_lt with h | h
    · rw [h]; exact l1v
    · exact (ℓ_lt_of_sum_neg (add_neg hα₁ hβ₁) h).trans l1v
  exact sign_rule_neg hγ₁ hγ₂ hδ p0 h01 q1 l1 l2 c0 c1

/-- **Row (c)**: a valley plus a decreasing term give at most two zeros. -/
theorem zerosLE_valley_decreasing (hα₁ : α₁ < 0) (hβ₁ : β₁ < 0) (hα₂ : α₂ < 0) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 :=
  (zerosLE_valley_increasing hβ₁ hα₁ hβ₂ hα₂ hγ₁ hγ₂).reflect

/-! ## Row (b): two valleys -/

/-- **Row (b)**: two valleys give at most two zeros.  (The paper uses convexity; here the sign
rule is used: at a critical point the signs of `ℓ₁`, `ℓ₂` determine the sign of `δ`.) -/
theorem zerosLE_two_valleys (hα₁ : α₁ < 0) (hβ₁ : β₁ < 0) (hα₂ : α₂ < 0) (hβ₂ : β₂ < 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  refine ZerosLE.f_of_crit (n := 1) ?_
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  obtain ⟨p0, q0, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  have σ₁ : α₁ + β₁ < 0 := add_neg hα₁ hβ₁
  have σ₂ : α₂ + β₂ < 0 := add_neg hα₂ hβ₂
  have m1 := ℓ_lt_of_sum_neg σ₁ h01
  have m2 := ℓ_lt_of_sum_neg σ₂ h01
  have hw := ℓ_wronskian α₁ β₁ α₂ β₂ (e 1)
  rcases lt_trichotomy (ℓ α₁ β₁ (e 1)) 0 with hv | hv | hv
  · -- `ℓ₁ < 0 < ℓ₂` at the second critical point; then `δ > 0`
    have hv2 := (crit_ℓ₂ hγ₁ hγ₂ p1 q1 c1).2 hv
    have hδ : 0 ≤ α₁ * β₂ - α₂ * β₁ := by
      have := mul_pos (neg_pos.mpr σ₁) hv2
      have := mul_pos_of_neg_of_neg σ₂ hv
      linarith
    have hu2 := (crit_ℓ₂ hγ₁ hγ₂ p0 q0 c0).2 (m1.trans hv)
    refine sign_rule_neg hγ₁ hγ₂ hδ p0 h01 q1 ?_ ?_ c0 c1
    · intro x hx
      rcases hx.2.eq_or_lt with h | h
      · rw [h]; exact hv
      · exact (ℓ_lt_of_sum_neg σ₁ h).trans hv
    · intro x hx
      rcases hx.1.eq_or_lt with h | h
      · rw [← h]; exact hu2
      · exact hu2.trans (ℓ_lt_of_sum_neg σ₂ h)
  · -- a common zero of `ℓ₁`, `ℓ₂` at the second critical point: both are negative at the first
    have hv2 := crit_ℓ₂_eq_zero hγ₁ hγ₂ p1 q1 c1 hv
    have := (crit_ℓ₂ hγ₁ hγ₂ p0 q0 c0).2 (by linarith)
    linarith
  · -- `ℓ₁ > 0 > ℓ₂` at the second critical point; then `δ < 0`
    have hv2 := (crit_ℓ₂ hγ₁ hγ₂ p1 q1 c1).1 hv
    have hδ : α₁ * β₂ - α₂ * β₁ ≤ 0 := by
      have := mul_neg_of_pos_of_neg (neg_pos.mpr σ₁) hv2
      have := mul_neg_of_neg_of_pos σ₂ hv
      linarith
    have hu1 := (crit_ℓ₁ hγ₁ hγ₂ p0 q0 c0).2 (m2.trans hv2)
    refine sign_rule_pos hγ₁ hγ₂ hδ p0 h01 q1 ?_ ?_ c0 c1
    · intro x hx
      rcases hx.1.eq_or_lt with h | h
      · rw [← h]; exact hu1
      · exact hu1.trans (ℓ_lt_of_sum_neg σ₁ h)
    · intro x hx
      rcases hx.2.eq_or_lt with h | h
      · rw [h]; exact hv2
      · exact (ℓ_lt_of_sum_neg σ₂ h).trans hv2

/-! ## Row (f): hump and valley -/

/-- **Lemma (concave log-ratio).** Where `ℓ₁ > 0 > ℓ₂`, and if `α₁ > α₂`, `β₁ > β₂`,
`α₁ + β₁ > 0 > α₂ + β₂` and `δ ≥ 0`, all three terms of `φ'` are decreasing, so `φ'` is
strictly decreasing.  This holds in particular for a hump and a valley before the peak, if
the peak does not come after the bottom. -/
theorem φ'_anti (hα : α₂ < α₁) (hβ : β₂ < β₁) (hσ₁ : 0 < α₁ + β₁) (hσ₂ : α₂ + β₂ < 0)
    (hδ : 0 ≤ α₁ * β₂ - α₂ * β₁) {z₁ z₂ : ℝ} (h0 : 0 < z₁) (h12 : z₁ < z₂)
    (h1 : z₂ < 1) (hl₁ : 0 < ℓ α₁ β₁ z₂) (hl₂ : ℓ α₂ β₂ z₂ < 0) :
    φ' α₁ β₁ α₂ β₂ z₂ < φ' α₁ β₁ α₂ β₂ z₁ := by
  -- first term
  have t1 : (α₁ - α₂) / z₂ < (α₁ - α₂) / z₁ :=
    div_lt_div_of_pos_left (by linarith) h0 h12
  -- second term
  have t2 : (β₁ - β₂) / (1 - z₁) < (β₁ - β₂) / (1 - z₂) :=
    div_lt_div_of_pos_left (by linarith) (sub_pos.mpr h1) (by linarith)
  -- third term: `ℓ₁` and `-ℓ₂` are positive and decreasing, so `ℓ₁ ℓ₂` is negative and increasing
  have m1 := ℓ_lt_of_sum_pos hσ₁ h12
  have m2 := ℓ_lt_of_sum_neg hσ₂ h12
  have P2 : ℓ α₁ β₁ z₂ * ℓ α₂ β₂ z₂ < 0 := mul_neg_of_pos_of_neg hl₁ hl₂
  have P12 : ℓ α₁ β₁ z₁ * ℓ α₂ β₂ z₁ < ℓ α₁ β₁ z₂ * ℓ α₂ β₂ z₂ := by
    nlinarith [mul_pos (sub_pos.mpr m1) (neg_pos.mpr hl₂), mul_pos (hl₁.trans m1) (sub_pos.mpr m2)]
  have t3 : (α₁ * β₂ - α₂ * β₁) / (ℓ α₁ β₁ z₂ * ℓ α₂ β₂ z₂)
      ≤ (α₁ * β₂ - α₂ * β₁) / (ℓ α₁ β₁ z₁ * ℓ α₂ β₂ z₁) := by
    have h := mul_le_mul_of_nonneg_left (one_div_lt_one_div_of_neg_of_lt P2 P12).le hδ
    calc (α₁ * β₂ - α₂ * β₁) / (ℓ α₁ β₁ z₂ * ℓ α₂ β₂ z₂)
        = (α₁ * β₂ - α₂ * β₁) * (1 / (ℓ α₁ β₁ z₂ * ℓ α₂ β₂ z₂)) := by ring
      _ ≤ (α₁ * β₂ - α₂ * β₁) * (1 / (ℓ α₁ β₁ z₁ * ℓ α₂ β₂ z₁)) := h
      _ = (α₁ * β₂ - α₂ * β₁) / (ℓ α₁ β₁ z₁ * ℓ α₂ β₂ z₁) := by ring
  simp only [φ']
  linarith

/-- **Concave rule**: under the hypotheses of the lemma on a concave log-ratio, three critical
points `u < v < w` with `ℓ₁ > 0 > ℓ₂` at `w` are impossible.  For a hump and a valley this
says that there are at most two critical points before the peak. -/
theorem concave_rule (hα : α₂ < α₁) (hβ : β₂ < β₁) (hσ₁ : 0 < α₁ + β₁) (hσ₂ : α₂ + β₂ < 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hδ : 0 ≤ α₁ * β₂ - α₂ * β₁) {u v w : ℝ}
    (h0 : 0 < u) (huv : u < v) (hvw : v < w) (h1 : w < 1)
    (hl₁ : 0 < ℓ α₁ β₁ w) (hl₂ : ℓ α₂ β₂ w < 0)
    (cu : crit α₁ β₁ α₂ β₂ γ₁ γ₂ u = 0) (cv : crit α₁ β₁ α₂ β₂ γ₁ γ₂ v = 0)
    (cw : crit α₁ β₁ α₂ β₂ γ₁ γ₂ w = 0) : False := by
  have l1 : ∀ x ∈ Icc u w, 0 < ℓ α₁ β₁ x := by
    intro x hx
    rcases hx.2.eq_or_lt with h | h
    · rw [h]; exact hl₁
    · exact hl₁.trans (ℓ_lt_of_sum_pos hσ₁ h)
  have l2 : ∀ x ∈ Icc u w, ℓ α₂ β₂ x < 0 := by
    intro x hx
    rcases hx.2.eq_or_lt with h | h
    · rw [h]; exact hl₂
    · exact (ℓ_lt_of_sum_neg hσ₂ h).trans hl₂
  have hu : u ∈ Icc u w := ⟨le_rfl, (huv.trans hvw).le⟩
  have hv : v ∈ Icc u w := ⟨huv.le, hvw.le⟩
  have hw : w ∈ Icc u w := ⟨(huv.trans hvw).le, le_rfl⟩
  -- `φ` takes the same value at `u`, `v`, `w`
  have eu := φ_eq_of_crit hγ₁ hγ₂ h0 ((huv.trans hvw).trans h1) cu (l1 u hu).ne' (l2 u hu).ne
  have ev := φ_eq_of_crit hγ₁ hγ₂ (h0.trans huv) (hvw.trans h1) cv (l1 v hv).ne' (l2 v hv).ne
  have ew := φ_eq_of_crit hγ₁ hγ₂ ((h0.trans huv).trans hvw) h1 cw (l1 w hw).ne' (l2 w hw).ne
  -- so `φ'` vanishes twice, which contradicts that it is strictly decreasing
  obtain ⟨z₁, a1, b1, d1⟩ := exists_φ'_eq_zero h0 huv (hvw.trans h1)
    (fun x hx => (l1 x ⟨hx.1, hx.2.trans hvw.le⟩).ne')
    (fun x hx => (l2 x ⟨hx.1, hx.2.trans hvw.le⟩).ne) (eu.trans ev.symm)
  obtain ⟨z₂, a2, b2, d2⟩ := exists_φ'_eq_zero (h0.trans huv) hvw h1
    (fun x hx => (l1 x ⟨huv.le.trans hx.1, hx.2⟩).ne')
    (fun x hx => (l2 x ⟨huv.le.trans hx.1, hx.2⟩).ne) (ev.trans ew.symm)
  have hz₂ : z₂ ∈ Icc u w := ⟨(huv.trans a2).le, b2.le⟩
  have := φ'_anti hα hβ hσ₁ hσ₂ hδ (h0.trans a1) (b1.trans a2) (b2.trans h1) (l1 z₂ hz₂)
    (l2 z₂ hz₂)
  linarith

/-- **Hump and valley, peak before bottom (`δ > 0`)**: `f` has at most three critical
points: at most two before the peak and at most one after the bottom. -/
theorem zerosLE_crit_hump_valley_of_pos (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0)
    (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hδ : 0 < α₁ * β₂ - α₂ * β₁) :
    ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) 3 := by
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  have h12 : e 1 < e 2 := he (by decide)
  have h23 : e 2 < e 3 := he (by decide)
  obtain ⟨p0, -, c0⟩ := hz 0
  obtain ⟨-, -, c1⟩ := hz 1
  obtain ⟨p2, q2, c2⟩ := hz 2
  obtain ⟨-, q3, c3⟩ := hz 3
  rcases lt_trichotomy (ℓ α₁ β₁ (e 2)) 0 with h | h | h
  · -- the third critical point is after the bottom, hence so is the fourth: sign rule
    have h2 := (crit_ℓ₂ hγ₁ hγ₂ p2 q2 c2).2 h
    refine sign_rule_neg hγ₁ hγ₂ hδ.le p2 h23 q3 ?_ ?_ c2 c3
    · intro x hx
      rcases hx.1.eq_or_lt with hx' | hx'
      · rw [← hx']; exact h
      · exact (ℓ_lt_of_sum_pos (add_pos hα₁ hβ₁) hx').trans h
    · intro x hx
      rcases hx.1.eq_or_lt with hx' | hx'
      · rw [← hx']; exact h2
      · exact h2.trans (ℓ_lt_of_sum_neg (add_neg hα₂ hβ₂) hx')
  · -- a common zero of `ℓ₁` and `ℓ₂` would force `δ = 0`
    have h2 := crit_ℓ₂_eq_zero hγ₁ hγ₂ p2 q2 c2 h
    have hw := ℓ_wronskian α₁ β₁ α₂ β₂ (e 2)
    rw [h, h2, mul_zero, mul_zero, add_zero] at hw
    linarith
  · -- the third critical point is before the peak, hence so are the first two
    have h2 := (crit_ℓ₂ hγ₁ hγ₂ p2 q2 c2).1 h
    exact concave_rule (hα₂.trans hα₁) (hβ₂.trans hβ₁) (add_pos hα₁ hβ₁) (add_neg hα₂ hβ₂)
      hγ₁ hγ₂ hδ.le p0 h01 h12 q2 h h2 c0 c1 c2

/-! ### Peak and bottom at the same point (`δ = 0`) -/

/-- `θ = log (s₁/s₂) = (α₁-α₂) log x + (β₁-β₂) log (1-x)`. -/
noncomputable def θ (α₁ β₁ α₂ β₂ x : ℝ) : ℝ := (α₁ - α₂) * log x + (β₁ - β₂) * log (1 - x)

theorem hasDerivAt_θ {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (θ α₁ β₁ α₂ β₂) ((α₁ - α₂) / x - (β₁ - β₂) / (1 - x)) x := by
  have hx : (1 : ℝ) - x ≠ 0 := (sub_pos.mpr h1).ne'
  have d1 : HasDerivAt (fun y : ℝ => (α₁ - α₂) * log y) ((α₁ - α₂) * x⁻¹) x :=
    (Real.hasDerivAt_log h0.ne').const_mul _
  have d2 : HasDerivAt (fun y : ℝ => (β₁ - β₂) * log (1 - y)) ((β₁ - β₂) * (-1 / (1 - x))) x :=
    (((hasDerivAt_id' x).const_sub 1).log hx).const_mul _
  have key : HasDerivAt (θ α₁ β₁ α₂ β₂)
      ((α₁ - α₂) * x⁻¹ + (β₁ - β₂) * (-1 / (1 - x))) x := d1.add d2
  convert key using 1
  ring

/-- `log (s₁/s₂)` is strictly concave for a hump and a valley, so it takes each value at most
twice. -/
theorem θ_not_three (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0) (hβ₂ : β₂ < 0) {u v w : ℝ}
    (h0 : 0 < u) (huv : u < v) (hvw : v < w) (h1 : w < 1)
    (huv' : θ α₁ β₁ α₂ β₂ u = θ α₁ β₁ α₂ β₂ v)
    (hvw' : θ α₁ β₁ α₂ β₂ v = θ α₁ β₁ α₂ β₂ w) : False := by
  have hd : ∀ x ∈ Icc u w, HasDerivAt (θ α₁ β₁ α₂ β₂)
      ((α₁ - α₂) / x - (β₁ - β₂) / (1 - x)) x := fun x hx =>
    hasDerivAt_θ (h0.trans_le hx.1) (hx.2.trans_lt h1)
  obtain ⟨z₁, hz₁, hz₁0⟩ := exists_hasDerivAt_eq_zero huv
    (fun x hx => (hd x ⟨hx.1, hx.2.trans hvw.le⟩).continuousAt.continuousWithinAt) huv'
    (fun x hx => hd x ⟨hx.1.le, hx.2.le.trans hvw.le⟩)
  obtain ⟨z₂, hz₂, hz₂0⟩ := exists_hasDerivAt_eq_zero hvw
    (fun x hx => (hd x ⟨huv.le.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt) hvw'
    (fun x hx => hd x ⟨huv.le.trans hx.1.le, hx.2.le⟩)
  have p₁ : 0 < z₁ := h0.trans hz₁.1
  have h12 : z₁ < z₂ := hz₁.2.trans hz₂.1
  have q₂ : z₂ < 1 := hz₂.2.trans h1
  have t1 : (α₁ - α₂) / z₂ < (α₁ - α₂) / z₁ := div_lt_div_of_pos_left (by linarith) p₁ h12
  have t2 : (β₁ - β₂) / (1 - z₁) < (β₁ - β₂) / (1 - z₂) :=
    div_lt_div_of_pos_left (by linarith) (sub_pos.mpr q₂) (by linarith)
  linarith

/-- **Hump and valley, peak and bottom at the same point (`δ = 0`)**: `f` has at most three
critical points, namely the common turning point and at most two points where `s₁/s₂` takes a
certain value. -/
theorem zerosLE_crit_hump_valley_of_zero (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0)
    (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hδ : α₁ * β₂ - α₂ * β₁ = 0) :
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
  -- away from the common zero of `ℓ₁` and `ℓ₂`, a critical point satisfies `θ = K`
  have key : ∀ {y : ℝ}, 0 < y → y < 1 → crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0 → ℓ α₁ β₁ y ≠ 0 →
      θ α₁ β₁ α₂ β₂ y = log (-α₂) + log γ₂ - log α₁ - log γ₁ := by
    intro y hy0 hy1 hc hl
    have s1 := s_pos α₁ β₁ hy0 hy1
    have s2 := s_pos α₂ β₂ hy0 hy1
    have hprop : α₁ * ℓ α₂ β₂ y = α₂ * ℓ α₁ β₁ y := by
      simp only [ℓ]; linear_combination (-y) * hδ
    simp only [crit] at hc
    have hfac : (α₁ * (γ₁ * s α₁ β₁ y) + α₂ * (γ₂ * s α₂ β₂ y)) * ℓ α₁ β₁ y = 0 := by
      linear_combination α₁ * hc - (γ₂ * s α₂ β₂ y) * hprop
    have h : α₁ * (γ₁ * s α₁ β₁ y) = -α₂ * (γ₂ * s α₂ β₂ y) := by
      have := (mul_eq_zero.mp hfac).resolve_right hl
      linarith
    have h' := congrArg Real.log h
    rw [log_mul hα₁.ne' (mul_pos hγ₁ s1).ne', log_mul hγ₁.ne' s1.ne',
      log_mul (neg_pos.mpr hα₂).ne' (mul_pos hγ₂ s2).ne', log_mul hγ₂.ne' s2.ne',
      log_s α₁ β₁ hy0 hy1, log_s α₂ β₂ hy0 hy1] at h'
    simp only [θ]
    linear_combination h'
  -- `ℓ₁` is strictly decreasing, so it vanishes at most once
  have σ₁ : 0 < α₁ + β₁ := add_pos hα₁ hβ₁
  have ne_right : ∀ {x y : ℝ}, x < y → ℓ α₁ β₁ x = 0 → ℓ α₁ β₁ y ≠ 0 := by
    intro x y hxy hx hy
    have := ℓ_lt_of_sum_pos σ₁ hxy
    linarith
  by_cases l₀ : ℓ α₁ β₁ (e 0) = 0
  · have e₁ := key p1 q1 c1 (ne_right h01 l₀)
    have e₂ := key p2 q2 c2 (ne_right (h01.trans h12) l₀)
    have e₃ := key p3 q3 c3 (ne_right ((h01.trans h12).trans h23) l₀)
    exact θ_not_three hα₁ hβ₁ hα₂ hβ₂ p1 h12 h23 q3 (e₁.trans e₂.symm) (e₂.trans e₃.symm)
  · have e₀ := key p0 q0 c0 l₀
    by_cases l₁ : ℓ α₁ β₁ (e 1) = 0
    · have e₂ := key p2 q2 c2 (ne_right h12 l₁)
      have e₃ := key p3 q3 c3 (ne_right (h12.trans h23) l₁)
      exact θ_not_three hα₁ hβ₁ hα₂ hβ₂ p0 (h01.trans h12) h23 q3 (e₀.trans e₂.symm)
        (e₂.trans e₃.symm)
    · have e₁ := key p1 q1 c1 l₁
      by_cases l₂ : ℓ α₁ β₁ (e 2) = 0
      · have e₃ := key p3 q3 c3 (ne_right h23 l₂)
        exact θ_not_three hα₁ hβ₁ hα₂ hβ₂ p0 h01 (h12.trans h23) q3 (e₀.trans e₁.symm)
          (e₁.trans e₃.symm)
      · have e₂ := key p2 q2 c2 l₂
        exact θ_not_three hα₁ hβ₁ hα₂ hβ₂ p0 h01 h12 q2 (e₀.trans e₁.symm) (e₁.trans e₂.symm)

/-! ### The main theorem for row (f) -/

/-- **Row (f): a hump plus a valley gives at most four zeros.**
For `α₁, β₁ > 0 > α₂, β₂` and `γ₁, γ₂ > 0`, the function
`f = γ₁ s_{α₁,β₁} + γ₂ s_{α₂,β₂} - 1` has at most four zeros in `(0,1)`. -/
theorem zerosLE_hump_valley (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0) (hβ₂ : β₂ < 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  rcases lt_trichotomy (α₁ * β₂ - α₂ * β₁) 0 with h | h | h
  · -- peak after bottom: replace `x` by `1 - x`
    have h' : 0 < β₁ * α₂ - β₂ * α₁ := by
      have : β₁ * α₂ - β₂ * α₁ = -(α₁ * β₂ - α₂ * β₁) := by ring
      linarith
    exact (zerosLE_crit_hump_valley_of_pos hβ₁ hα₁ hβ₂ hα₂ hγ₁ hγ₂ h').f_of_crit.reflect
  · exact (zerosLE_crit_hump_valley_of_zero hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ h).f_of_crit
  · exact (zerosLE_crit_hump_valley_of_pos hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ h).f_of_crit

/-- Row (f) as a statement about the zero set: it has at most four elements. -/
theorem encard_zeros_hump_valley_le_four (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : α₂ < 0)
    (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    {x : ℝ | 0 < x ∧ x < 1 ∧ f α₁ β₁ α₂ β₂ γ₁ γ₂ x = 0}.encard ≤ 4 :=
  (zerosLE_hump_valley hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂).encard_le

end SignChar

