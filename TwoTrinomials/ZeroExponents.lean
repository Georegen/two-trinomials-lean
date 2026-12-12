module

public import TwoTrinomials.Cubic

@[expose] public section

/-!
# Two sign-characteristic functions: monotone terms with a zero exponent

A monotone term may have one zero exponent, e.g. `s_{α,0} = x^α` or `s_{0,β} = (1-x)^β`.
`IncreasingW α β` means `α ≥ 0 ≥ β` with `(α, β) ≠ (0, 0)`, and `DecreasingW` is the mirror
statement (both are defined in `Cubic.lean`, where row (g) is proved for them).
The upper bounds of the table remain true, with one exception: for `s₁ = 1 - x`, `s₂ = x` and
`γ₁ = γ₂ = 1` the function `f` vanishes identically.  So row (d) in general assumes that `f` is
not identically zero on `(0,1)`.  `table_all` is Theorem 3 of the paper, and `f_vanishes_iff`
shows that the exception is the only case in which `f` vanishes identically.
In row (g) a zero exponent lowers the bound to four (`zerosLE_hump_monotone_zero`).
-/

open Real Set

namespace SignChar

variable {α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ}

/-! ## Rows (a), (c) and (d) with `δ ≥ 0` -/

theorem zerosLE_both_increasingW (h₁ : IncreasingW α₁ β₁) (h₂ : IncreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1 := by
  refine ZerosLE.f_of_crit (n := 0) ?_
  apply zerosLE_of_no_chain
  intro e _ hz
  obtain ⟨h0, h1, hc⟩ := hz 0
  have := mul_pos (mul_pos hγ₁ (s_pos α₁ β₁ h0 h1)) (ℓ_pos_of_increasingW h₁ h0 h1)
  have := mul_pos (mul_pos hγ₂ (s_pos α₂ β₂ h0 h1)) (ℓ_pos_of_increasingW h₂ h0 h1)
  simp only [crit] at hc
  linarith

theorem zerosLE_both_decreasingW (h₁ : DecreasingW α₁ β₁) (h₂ : DecreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1 :=
  (zerosLE_both_increasingW h₁.swap h₂.swap hγ₁ hγ₂).reflect

theorem zerosLE_decreasing_increasingW (h₁ : DecreasingW α₁ β₁) (h₂ : IncreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hδ : 0 ≤ α₁ * β₂ - α₂ * β₁) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  refine ZerosLE.f_of_crit (n := 1) ?_
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  obtain ⟨p0, -, c0⟩ := hz 0
  obtain ⟨-, q1, c1⟩ := hz 1
  exact sign_rule_neg hγ₁ hγ₂ hδ p0 h01 q1
    (fun x hx => ℓ_neg_of_decreasingW h₁ (p0.trans_le hx.1) (hx.2.trans_lt q1))
    (fun x hx => ℓ_pos_of_increasingW h₂ (p0.trans_le hx.1) (hx.2.trans_lt q1)) c0 c1

theorem zerosLE_valley_increasingW (h₁ : Valley α₁ β₁) (h₂ : IncreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  obtain ⟨hα₁, hβ₁⟩ := h₁
  have hδ : 0 ≤ α₁ * β₂ - α₂ * β₁ := by nlinarith [h₂.1, h₂.2.1]
  refine ZerosLE.f_of_crit (n := 1) ?_
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  obtain ⟨p0, -, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  have l2 : ∀ x ∈ Icc (e 0) (e 1), 0 < ℓ α₂ β₂ x := fun x hx =>
    ℓ_pos_of_increasingW h₂ (p0.trans_le hx.1) (hx.2.trans_lt q1)
  have l1v : ℓ α₁ β₁ (e 1) < 0 :=
    (crit_ℓ₁ hγ₁ hγ₂ p1 q1 c1).1 (l2 _ (right_mem_Icc.mpr h01.le))
  have l1 : ∀ x ∈ Icc (e 0) (e 1), ℓ α₁ β₁ x < 0 := by
    intro x hx
    rcases hx.2.eq_or_lt with h | h
    · rw [h]; exact l1v
    · exact (ℓ_lt_of_sum_neg (add_neg hα₁ hβ₁) h).trans l1v
  exact sign_rule_neg hγ₁ hγ₂ hδ p0 h01 q1 l1 l2 c0 c1

theorem zerosLE_valley_decreasingW (h₁ : Valley α₁ β₁) (h₂ : DecreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 :=
  (zerosLE_valley_increasingW ⟨h₁.2, h₁.1⟩ h₂.swap hγ₁ hγ₂).reflect

/-! ## Row (d) in general -/

/-- The converse of Step 2: where `ℓ₁ < 0 < ℓ₂` and `φ = log γ₂ - log γ₁`, `f` has a critical
point. -/
theorem crit_of_φ_eq (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {y : ℝ} (h0 : 0 < y) (h1 : y < 1)
    (hl₁ : ℓ α₁ β₁ y < 0) (hl₂ : 0 < ℓ α₂ β₂ y) (hφ : φ α₁ β₁ α₂ β₂ y = log γ₂ - log γ₁) :
    crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0 := by
  have s1 := s_pos α₁ β₁ h0 h1
  have s2 := s_pos α₂ β₂ h0 h1
  have A : 0 < γ₁ * s α₁ β₁ y * (-ℓ α₁ β₁ y) := mul_pos (mul_pos hγ₁ s1) (neg_pos.mpr hl₁)
  have B : 0 < γ₂ * s α₂ β₂ y * ℓ α₂ β₂ y := mul_pos (mul_pos hγ₂ s2) hl₂
  have hlog : log (γ₁ * s α₁ β₁ y * (-ℓ α₁ β₁ y)) = log (γ₂ * s α₂ β₂ y * ℓ α₂ β₂ y) := by
    rw [log_mul (mul_pos hγ₁ s1).ne' (neg_pos.mpr hl₁).ne', log_mul hγ₁.ne' s1.ne',
      log_mul (mul_pos hγ₂ s2).ne' hl₂.ne', log_mul hγ₂.ne' s2.ne', log_s α₁ β₁ h0 h1,
      log_s α₂ β₂ h0 h1, log_neg_eq_log]
    simp only [φ] at hφ
    linear_combination hφ
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr A) (Set.mem_Ioi.mpr B) hlog
  simp only [crit]
  linarith

/-- A function with derivative zero on `(0,1)` is constant there (mean value theorem). -/
theorem const_of_deriv_zero {g g' : ℝ → ℝ} (hd : ∀ x, 0 < x → x < 1 → HasDerivAt g (g' x) x)
    (hz : ∀ x, 0 < x → x < 1 → g' x = 0) {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y)
    (hy1 : y < 1) : g x = g y := by
  have key : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 → g a = g b := by
    intro a b ha hab hb
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g g' hab
      (fun z hz => (hd z (ha.trans_le hz.1) (hz.2.trans_lt hb)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (ha.trans hz.1) (hz.2.trans hb))
    rw [hz c (ha.trans hc.1) (hc.2.trans hb)] at hc'
    have := (div_eq_zero_iff.mp hc'.symm).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  rcases lt_trichotomy x y with h | h | h
  · exact key hx0 h hy1
  · rw [h]
  · exact (key hy0 h hx1).symm

/-- Row (d) with zero exponents: unless the cubic `N` vanishes identically, `N(0) ≥ 0` and
`N(1) ≥ 0` leave no room for three zeros of `N` in `(0,1)`, so `Z(f) ≤ 4`. -/
theorem zerosLE_decreasing_increasingW_four_of_N (h₁ : DecreasingW α₁ β₁)
    (h₂ : IncreasingW α₂ β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hN : ¬ ∀ x, N α₁ β₁ α₂ β₂ x = 0) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  have l1 : ∀ x, 0 < x → x < 1 → ℓ α₁ β₁ x < 0 := fun x a b => ℓ_neg_of_decreasingW h₁ a b
  have l2 : ∀ x, 0 < x → x < 1 → 0 < ℓ α₂ β₂ x := fun x a b => ℓ_pos_of_increasingW h₂ a b
  refine ZerosLE.f_of_crit (n := 3) ?_
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  have h12 : e 1 < e 2 := he (by decide)
  have h23 : e 2 < e 3 := he (by decide)
  obtain ⟨p0, -, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  obtain ⟨p2, q2, c2⟩ := hz 2
  obtain ⟨-, q3, c3⟩ := hz 3
  obtain ⟨w₁, a1, b1, z1⟩ := exists_N_zero hγ₁ hγ₂ p0 h01 q1
    (fun x hx => (l1 x (p0.trans_le hx.1) (hx.2.trans_lt q1)).ne)
    (fun x hx => (l2 x (p0.trans_le hx.1) (hx.2.trans_lt q1)).ne') c0 c1
  obtain ⟨w₂, a2, b2, z2⟩ := exists_N_zero hγ₁ hγ₂ p1 h12 q2
    (fun x hx => (l1 x (p1.trans_le hx.1) (hx.2.trans_lt q2)).ne)
    (fun x hx => (l2 x (p1.trans_le hx.1) (hx.2.trans_lt q2)).ne') c1 c2
  obtain ⟨w₃, a3, b3, z3⟩ := exists_N_zero hγ₁ hγ₂ p2 h23 q3
    (fun x hx => (l1 x (p2.trans_le hx.1) (hx.2.trans_lt q3)).ne)
    (fun x hx => (l2 x (p2.trans_le hx.1) (hx.2.trans_lt q3)).ne') c2 c3
  have n0 : 0 ≤ N α₁ β₁ α₂ β₂ 0 := by
    rw [N_zero]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg h₁.1 h₂.1) (by linarith [h₁.1, h₂.1])
  have n1 : 0 ≤ N α₁ β₁ α₂ β₂ 1 := by
    rw [N_one]
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h₁.2.1 h₂.2.1)
      (show 0 ≤ β₁ - β₂ by linarith [h₁.2.1, h₂.2.1])
    linarith
  rw [N_cubic] at z1 z2 z3 n0 n1
  have fac := cubic_eq_of_three_zeros (b1.trans a2) (b2.trans a3) z1 z2 z3
  rw [fac] at n0 n1
  have hP : 0 < w₁ * w₂ * w₃ := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hQ : 0 < (1 - w₁) * (1 - w₂) * (1 - w₃) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have e0 : N₃ α₁ β₁ α₂ β₂ * (0 - w₁) * (0 - w₂) * (0 - w₃)
      = -(N₃ α₁ β₁ α₂ β₂ * (w₁ * w₂ * w₃)) := by ring
  have e1 : N₃ α₁ β₁ α₂ β₂ * (1 - w₁) * (1 - w₂) * (1 - w₃)
      = N₃ α₁ β₁ α₂ β₂ * ((1 - w₁) * (1 - w₂) * (1 - w₃)) := by ring
  rw [e0] at n0; rw [e1] at n1
  have hA : N₃ α₁ β₁ α₂ β₂ = 0 := by
    rcases lt_trichotomy (N₃ α₁ β₁ α₂ β₂) 0 with h | h | h
    · have := mul_neg_of_neg_of_pos h hQ; linarith
    · exact h
    · have := mul_pos h hP; linarith
  exact hN (fun x => by rw [N_cubic, fac x, hA]; ring)

/-- **Row (d) with zero exponents allowed**: a decreasing and an increasing term give at most
four zeros, unless `f` vanishes identically on `(0,1)` (this happens for `s₁ = 1 - x`, `s₂ = x`
and `γ₁ = γ₂ = 1`). -/
theorem zerosLE_decreasing_increasingW_four (h₁ : DecreasingW α₁ β₁) (h₂ : IncreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hf : ∃ x, 0 < x ∧ x < 1 ∧ f α₁ β₁ α₂ β₂ γ₁ γ₂ x ≠ 0) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4 := by
  have l1 : ∀ x, 0 < x → x < 1 → ℓ α₁ β₁ x < 0 := fun x a b => ℓ_neg_of_decreasingW h₁ a b
  have l2 : ∀ x, 0 < x → x < 1 → 0 < ℓ α₂ β₂ x := fun x a b => ℓ_pos_of_increasingW h₂ a b
  by_cases hN : ∀ x, N α₁ β₁ α₂ β₂ x = 0
  · -- `N ≡ 0`: `φ` is constant on `(0,1)`
    have hφc : ∀ x y, 0 < x → x < 1 → 0 < y → y < 1 → φ α₁ β₁ α₂ β₂ x = φ α₁ β₁ α₂ β₂ y :=
      fun x y a b c d => const_of_deriv_zero (g' := φ' α₁ β₁ α₂ β₂)
        (fun z hz0 hz1 => hasDerivAt_φ hz0 hz1 (l1 z hz0 hz1).ne (l2 z hz0 hz1).ne')
        (fun z hz0 hz1 => by
          rw [φ'_eq_N hz0 hz1 (l1 z hz0 hz1).ne (l2 z hz0 hz1).ne', hN z, zero_div]) a b c d
    by_cases hc : ∃ y, 0 < y ∧ y < 1 ∧ crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0
    · -- then `f' ≡ 0`, so `f` is a nonzero constant and has no zeros
      obtain ⟨y, hy0, hy1, hcy⟩ := hc
      have hK := φ_eq_of_crit hγ₁ hγ₂ hy0 hy1 hcy (l1 y hy0 hy1).ne (l2 y hy0 hy1).ne'
      have hcrit : ∀ x, 0 < x → x < 1 → crit α₁ β₁ α₂ β₂ γ₁ γ₂ x = 0 := fun x a b =>
        crit_of_φ_eq hγ₁ hγ₂ a b (l1 x a b) (l2 x a b) ((hφc x y a b hy0 hy1).trans hK)
      have hfc : ∀ x y, 0 < x → x < 1 → 0 < y → y < 1 →
          f α₁ β₁ α₂ β₂ γ₁ γ₂ x = f α₁ β₁ α₂ β₂ γ₁ γ₂ y :=
        fun x y a b c d => const_of_deriv_zero
          (g' := fun z => crit α₁ β₁ α₂ β₂ γ₁ γ₂ z / (z * (1 - z)))
          (fun z hz0 hz1 => hasDerivAt_f hz0 hz1)
          (fun z hz0 hz1 => by simp only [hcrit z hz0 hz1, zero_div]) a b c d
      obtain ⟨x₀, a0, b0, hx₀⟩ := hf
      intro t ht
      rcases t.eq_empty_or_nonempty with h | ⟨z, hz⟩
      · simp [h]
      · obtain ⟨a, b, hz0⟩ := ht z hz
        exact absurd ((hfc x₀ z a0 b0 a b).trans hz0) hx₀
    · -- no critical points: at most one zero
      refine (ZerosLE.f_of_crit (n := 0) ?_).mono (by norm_num)
      apply zerosLE_of_no_chain
      intro e _ hz
      obtain ⟨a, b, c⟩ := hz 0
      exact hc ⟨e 0, a, b, c⟩
  · exact zerosLE_decreasing_increasingW_four_of_N h₁ h₂ hγ₁ hγ₂ hN

/-! ## The table for all exponents -/

/-- Every exponent pair other than `(0,0)` gives one of the four shapes. -/
theorem shape_cases {α β : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    Hump α β ∨ Valley α β ∨ IncreasingW α β ∨ DecreasingW α β := by
  rcases lt_trichotomy α 0 with ha | ha | ha <;> rcases lt_trichotomy β 0 with hb | hb | hb
  · exact Or.inr (Or.inl ⟨ha, hb⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨ha.le, hb.ge, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha.le, hb.le, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨ha.ge, hb.le, by linarith⟩))
  · rcases h with h | h <;> contradiction
  · exact Or.inr (Or.inr (Or.inr ⟨ha.le, hb.le, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨ha.le, hb.le, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨ha.le, hb.le, by linarith⟩))
  · exact Or.inl ⟨ha, hb⟩

/-- **Theorem 3 of the paper: the table for all exponent pairs
`(αᵢ, βᵢ) ≠ (0,0)`**, upper bounds, for
`f = γ₁ s_{α₁,β₁} + γ₂ s_{α₂,β₂} - 1` with `γ₁, γ₂ > 0`.  Monotone terms may have one zero
exponent.  Row (d) in general assumes that `f` does not vanish identically on `(0,1)`. -/
theorem table_all (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    -- (a) both increasing, or both decreasing: 1
    (IncreasingW α₁ β₁ → IncreasingW α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1) ∧
    (DecreasingW α₁ β₁ → DecreasingW α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 1) ∧
    -- (b) two valleys: 2
    (Valley α₁ β₁ → Valley α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
    -- (c) valley and monotone: 2
    (Valley α₁ β₁ → IncreasingW α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
    (Valley α₁ β₁ → DecreasingW α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
    -- (d) decreasing and increasing: 2 if `δ ≥ 0`, 4 in general (if `f ≢ 0`)
    (DecreasingW α₁ β₁ → IncreasingW α₂ β₂ → 0 ≤ α₁ * β₂ - α₂ * β₁ →
      ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
    (DecreasingW α₁ β₁ → IncreasingW α₂ β₂ → (∃ x, 0 < x ∧ x < 1 ∧ f α₁ β₁ α₂ β₂ γ₁ γ₂ x ≠ 0) →
      ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4) ∧
    -- (e) two humps: 4
    (Hump α₁ β₁ → Hump α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4) ∧
    -- (f) hump and valley: 4
    (Hump α₁ β₁ → Valley α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4) ∧
    -- (g) hump and increasing: 3 if `σ₂ ≤ σ₁`, 5 in general
    (Hump α₁ β₁ → IncreasingW α₂ β₂ → α₂ + β₂ ≤ α₁ + β₁ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3) ∧
    (Hump α₁ β₁ → IncreasingW α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5) ∧
    -- (g) for a decreasing term
    (Hump α₁ β₁ → DecreasingW α₂ β₂ → α₂ + β₂ ≤ α₁ + β₁ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3) ∧
    (Hump α₁ β₁ → DecreasingW α₂ β₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5) :=
  ⟨fun h₁ h₂ => zerosLE_both_increasingW h₁ h₂ hγ₁ hγ₂,
   fun h₁ h₂ => zerosLE_both_decreasingW h₁ h₂ hγ₁ hγ₂,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_two_valleys a b c d hγ₁ hγ₂,
   fun h₁ h₂ => zerosLE_valley_increasingW h₁ h₂ hγ₁ hγ₂,
   fun h₁ h₂ => zerosLE_valley_decreasingW h₁ h₂ hγ₁ hγ₂,
   fun h₁ h₂ hδ => zerosLE_decreasing_increasingW h₁ h₂ hγ₁ hγ₂ hδ,
   fun h₁ h₂ hf => zerosLE_decreasing_increasingW_four h₁ h₂ hγ₁ hγ₂ hf,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_two_humps a b c d hγ₁ hγ₂,
   fun ⟨a, b⟩ ⟨c, d⟩ => zerosLE_hump_valley a b c d hγ₁ hγ₂,
   fun ⟨a, b⟩ h₂ h => zerosLE_hump_increasing_threeW a b h₂ hγ₁ hγ₂ h,
   fun ⟨a, b⟩ h₂ => zerosLE_hump_increasingW a b h₂ hγ₁ hγ₂,
   fun ⟨a, b⟩ h₂ h => zerosLE_hump_decreasing_threeW a b h₂ hγ₁ hγ₂ h,
   fun ⟨a, b⟩ h₂ => zerosLE_hump_decreasingW a b h₂ hγ₁ hγ₂⟩

/-- The exception in row (d): `s₁ = 1 - x`, `s₂ = x`, `γ₁ = γ₂ = 1` give `f = 0`. -/
theorem f_eq_zero_example (x : ℝ) : f 0 1 1 0 1 1 x = 0 := by
  simp only [f, s, rpow_zero, rpow_one]; ring

/-! ## Row (g) with a zero exponent: at most four zeros -/

/-- A hump plus `x^{α₂}`: `N(1) = 0`, so `N` has at most two zeros after the peak and `f` at most
three critical points. -/
theorem zerosLE_crit_hump_power (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₂ : IncreasingW α₂ 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : ZerosLE (crit α₁ β₁ α₂ 0 γ₁ γ₂) 3 := by
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  have h12 : e 1 < e 2 := he (by decide)
  have h23 : e 2 < e 3 := he (by decide)
  obtain ⟨p0, q0, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  obtain ⟨p2, q2, c2⟩ := hz 2
  obtain ⟨-, q3, c3⟩ := hz 3
  obtain ⟨s0, lt0⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p0 q0 c0
  obtain ⟨s1, -⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p1 q1 c1
  obtain ⟨s2, -⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p2 q2 c2
  have L0 := ℓ_ne_afterW hα₁ hβ₁ h₂ p0 q1 s0
  have L1 := ℓ_ne_afterW hα₁ hβ₁ h₂ p1 q2 s1
  have L2 := ℓ_ne_afterW hα₁ hβ₁ h₂ p2 q3 s2
  obtain ⟨w₁, a1, b1, z1⟩ := exists_N_zero hγ₁ hγ₂ p0 h01 q1 L0.1 L0.2 c0 c1
  obtain ⟨w₂, a2, b2, z2⟩ := exists_N_zero hγ₁ hγ₂ p1 h12 q2 L1.1 L1.2 c1 c2
  obtain ⟨w₃, a3, b3, z3⟩ := exists_N_zero hγ₁ hγ₂ p2 h23 q3 L2.1 L2.2 c2 c3
  obtain ⟨n1, -⟩ := N_signs_hump_increasingW hα₁ hβ₁ h₂
  have z4 : N α₁ β₁ α₂ 0 1 = 0 := by rw [N_one]; ring
  rw [N_cubic] at z1 z2 z3 z4 n1
  have fac := cubic_eq_of_three_zeros (b1.trans a2) (b2.trans a3) z1 z2 z3
  rw [fac] at z4 n1
  -- the fourth zero `1` forces the cubic coefficient to vanish, so `N` would vanish everywhere
  have hA : N₃ α₁ β₁ α₂ 0 = 0 := by
    have hp : 0 < (1 - w₁) * (1 - w₂) * (1 - w₃) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have : N₃ α₁ β₁ α₂ 0 * ((1 - w₁) * (1 - w₂) * (1 - w₃)) = 0 := by linear_combination z4
    exact (mul_eq_zero.mp this).resolve_right hp.ne'
  rw [hA] at n1
  simp at n1

/-- **Row (g) with a zero exponent**: a hump plus a monotone term with a zero exponent give at
most four zeros. -/
theorem zerosLE_hump_monotone_zero (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    (IncreasingW α₂ β₂ → (α₂ = 0 ∨ β₂ = 0) → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4) ∧
    (DecreasingW α₂ β₂ → (α₂ = 0 ∨ β₂ = 0) → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 4) := by
  have inc : ∀ {a₁ b₁ a₂ b₂ : ℝ}, 0 < a₁ → 0 < b₁ → IncreasingW a₂ b₂ → (a₂ = 0 ∨ b₂ = 0) →
      ZerosLE (f a₁ b₁ a₂ b₂ γ₁ γ₂) 4 := by
    intro a₁ b₁ a₂ b₂ ha hb h₂ hz
    rcases hz with rfl | rfl
    · exact (zerosLE_hump_increasing_threeW ha hb h₂ hγ₁ hγ₂ (by linarith [h₂.2.1])).mono
        (by norm_num)
    · exact (zerosLE_crit_hump_power ha hb h₂ hγ₁ hγ₂).f_of_crit
  exact ⟨fun h₂ hz => inc hα₁ hβ₁ h₂ hz,
    fun h₂ hz => (inc hβ₁ hα₁ h₂.swap hz.symm).reflect⟩

/-- A function vanishing on `(0,1)` has infinitely many zeros there. -/
theorem not_zerosLE_of_vanish {g : ℝ → ℝ} {n : ℕ} (hg : ∀ x, 0 < x → x < 1 → g x = 0) :
    ¬ ZerosLE g n := by
  intro h
  have hinj : Function.Injective (fun i : ℕ => 1 / ((i : ℝ) + 2)) := by
    intro i j hij
    simp only [one_div, inv_inj] at hij
    exact_mod_cast add_right_cancel hij
  have hlt : ∀ i : ℕ, 1 / ((i : ℝ) + 2) < 1 := fun i => by
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have := h ((Finset.range (n + 1)).image (fun i : ℕ => 1 / ((i : ℝ) + 2))) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨by positivity, hlt i, hg _ (by positivity) (hlt i)⟩)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
  omega

/-- A decreasing and an increasing term: `f` vanishes identically only for
`s₁ = 1 - x`, `s₂ = x`, `γ₁ = γ₂ = 1`. -/
theorem vanish_decreasing_increasing (h₁ : DecreasingW α₁ β₁) (h₂ : IncreasingW α₂ β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hf : ∀ x, 0 < x → x < 1 → f α₁ β₁ α₂ β₂ γ₁ γ₂ x = 0) :
    α₁ = 0 ∧ β₁ = 1 ∧ α₂ = 1 ∧ β₂ = 0 ∧ γ₁ = 1 ∧ γ₂ = 1 := by
  have hN : ∀ x, N α₁ β₁ α₂ β₂ x = 0 := by
    by_contra hN
    exact not_zerosLE_of_vanish hf (zerosLE_decreasing_increasingW_four_of_N h₁ h₂ hγ₁ hγ₂ hN)
  have hδ : α₁ * β₂ - α₂ * β₁ < 0 := by
    by_contra hδ
    exact not_zerosLE_of_vanish hf
      (zerosLE_decreasing_increasingW h₁ h₂ hγ₁ hγ₂ (not_lt.mp hδ))
  obtain ⟨ha1, hb1, -⟩ := h₁
  obtain ⟨ha2, hb2, -⟩ := h₂
  have n0 := hN 0
  have n1 := hN 1
  rw [N_zero] at n0
  rw [N_one, neg_eq_zero] at n1
  have hα₁ : α₁ = 0 := by
    rcases mul_eq_zero.mp n0 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · subst h; nlinarith
    · linarith
  subst hα₁
  have hβ₂ : β₂ = 0 := by
    rcases mul_eq_zero.mp n1 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · subst h; nlinarith
      · exact h
    · linarith
  subst hβ₂
  have hp : 0 < α₂ * β₁ := by linarith
  have e2 := hN (1 / 2)
  have e3 := hN (1 / 3)
  simp only [N, ℓ] at e2 e3
  have k2 : (β₁ - α₂) * (1 / 2) + α₂ - 1 = 0 := by
    have : α₂ * β₁ * ((β₁ - α₂) * (1 / 2) + α₂ - 1) = 0 := by linear_combination 4 * e2
    exact (mul_eq_zero.mp this).resolve_left hp.ne'
  have k3 : (β₁ - α₂) * (1 / 3) + α₂ - 1 = 0 := by
    have : α₂ * β₁ * ((β₁ - α₂) * (1 / 3) + α₂ - 1) = 0 := by linear_combination (9 / 2) * e3
    exact (mul_eq_zero.mp this).resolve_left hp.ne'
  obtain ⟨rfl, rfl⟩ : α₂ = 1 ∧ β₁ = 1 := ⟨by linarith, by linarith⟩
  have f2 := hf (1 / 2) (by norm_num) (by norm_num)
  have f3 := hf (1 / 3) (by norm_num) (by norm_num)
  norm_num [f, s] at f2 f3
  exact ⟨rfl, rfl, rfl, rfl, by linarith, by linarith⟩

/-- **When `f` vanishes identically** (Theorem 3 of the paper): for exponent pairs other than
`(0,0)`, `f` vanishes on `(0,1)` exactly for `{s₁, s₂} = {1 - x, x}` and `γ₁ = γ₂ = 1`. -/
theorem f_vanishes_iff (h₁ : α₁ ≠ 0 ∨ β₁ ≠ 0) (h₂ : α₂ ≠ 0 ∨ β₂ ≠ 0) (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) :
    (∀ x, 0 < x → x < 1 → f α₁ β₁ α₂ β₂ γ₁ γ₂ x = 0) ↔
      ((α₁ = 0 ∧ β₁ = 1 ∧ α₂ = 1 ∧ β₂ = 0) ∨ (α₁ = 1 ∧ β₁ = 0 ∧ α₂ = 0 ∧ β₂ = 1)) ∧
        γ₁ = 1 ∧ γ₂ = 1 := by
  constructor
  · intro hf
    have nz : ∀ {n : ℕ}, ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) n → False :=
      fun h => not_zerosLE_of_vanish hf h
    have hf' : ∀ x, 0 < x → x < 1 → f α₂ β₂ α₁ β₁ γ₂ γ₁ x = 0 := by rwa [← f_swap]
    obtain ⟨ia, ia', ib, ic, ic', -, -, ie, iff, -, ig, -, ig'⟩ :=
      table_all (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) hγ₁ hγ₂
    obtain ⟨-, -, -, jc, jc', -, -, -, jf, -, jg, -, jg'⟩ :=
      table_all (α₁ := α₂) (β₁ := β₂) (α₂ := α₁) (β₂ := β₁) hγ₂ hγ₁
    rcases shape_cases h₁ with s₁ | s₁ | s₁ | s₁ <;> rcases shape_cases h₂ with s₂ | s₂ | s₂ | s₂
    · exact (nz (ie s₁ s₂)).elim
    · exact (nz (iff s₁ s₂)).elim
    · exact (nz (ig s₁ s₂)).elim
    · exact (nz (ig' s₁ s₂)).elim
    · exact (nz (jf s₂ s₁).swap).elim
    · exact (nz (ib s₁ s₂)).elim
    · exact (nz (ic s₁ s₂)).elim
    · exact (nz (ic' s₁ s₂)).elim
    · exact (nz (jg s₂ s₁).swap).elim
    · exact (nz (jc s₂ s₁).swap).elim
    · exact (nz (ia s₁ s₂)).elim
    · obtain ⟨a, b, c, d, e, g⟩ := vanish_decreasing_increasing s₂ s₁ hγ₂ hγ₁ hf'
      exact ⟨Or.inr ⟨c, d, a, b⟩, g, e⟩
    · exact (nz (jg' s₂ s₁).swap).elim
    · exact (nz (jc' s₂ s₁).swap).elim
    · obtain ⟨a, b, c, d, e, g⟩ := vanish_decreasing_increasing s₁ s₂ hγ₁ hγ₂ hf
      exact ⟨Or.inl ⟨a, b, c, d⟩, e, g⟩
    · exact (nz (ia' s₁ s₂)).elim
  · rintro ⟨h | h, rfl, rfl⟩ x _ _
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact f_eq_zero_example x
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rw [f_swap]; exact f_eq_zero_example x

end SignChar

