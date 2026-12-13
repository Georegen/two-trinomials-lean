module

public import TwoTrinomials.Cubic

@[expose] public section

/-!
# Hump and increasing term: the bound three if `β₁ ≥ 1` (Proposition 5(a))

Let term 1 be a hump (`α₁, β₁ > 0`) and term 2 increasing (`α₂ > 0 > β₂`).  Row (g) of the
table gives `Z(f) ≤ 5`, and `Z(f) ≤ 3` if `σ₂ ≤ σ₁` (`zerosLE_hump_increasing_three` in
`Cubic.lean`).  Proposition 5(a) of the paper adds a second condition for the bound three:
`β₁ ≥ 1`, that is, the hump vanishes at `x = 1` at least linearly and has finite slope there,
the end where the increasing term is unbounded.  So five solutions need a hump with infinite
slope at that end.

**Idea of the proof.** All critical points of `f` lie in the mixed set `J = (λ₁*, 1)`, where
the hump falls and the increasing term rises.  By Rolle's theorem for `φ`, between two
critical points `φ'` has a zero, so it suffices that `φ'` has at most one zero in `J`; then `f'`
has at most two zeros and `Z(f) ≤ 3`.  With `u = (1-x)/x`, which maps `J` decreasingly onto
`(0, β₁/α₁)`,
`(1-x) φ'(x) = ψ₀(u) + D(u)` (`one_sub_mul_φ'`), where
* `ψ₀(u) = 1 - β₁ + (α₁-α₂) u + σ₁ u/(β₁ - α₁ u)` is convex, with `ψ₀(0) = 1 - β₁ ≤ 0`;
* `D(u) = β₂ + β₂/α₂ + (σ₂ β₂/α₂)/(α₂ u - β₂)` is negative and increasing if `σ₂ ≥ 0`
  (`D_neg`, `D_mono`).
At a zero `b` of the sum, `ψ₀(b) = -D(b) > 0 ≥ ψ₀(0)`, so by convexity `ψ₀` is strictly
increasing after `b` (`ψ₀_lt`, the chord inequality written out for this `ψ₀`), and so is the
sum.  Hence the sum has no second zero `a > b` (`φ'_zeros_finite_slope`).

The paper argues with the smallest zero of the sum; here two zeros are compared directly,
which is the same argument.  The case `σ₂ ≤ σ₁` is taken from `Cubic.lean`; otherwise
`σ₂ > σ₁ > 0`, and only `σ₂ ≥ 0` is used.

* `zerosLE_crit_hump_increasing_finite_slope`: at most two critical points;
* `zerosLE_hump_increasing_three_finite_slope`: `Z(f) ≤ 3` if `β₁ ≥ 1`;
* `prop_five_a`: Proposition 5(a), `Z(f) ≤ 3` if `σ₂ ≤ σ₁` or `β₁ ≥ 1`;
* `zerosLE_hump_decreasing_three_finite_slope`: the mirror statement for a decreasing term,
  with `α₁ ≥ 1`.
-/

open Real Set

namespace SignChar

/-- `ψ₀(u) = 1 - β₁ + (α₁ - α₂) u + σ₁ u / (β₁ - α₁ u)`, the convex part of `(1-x) φ'` in the
variable `u = (1-x)/x`. -/
noncomputable def ψ₀ (α₁ β₁ α₂ u : ℝ) : ℝ :=
  1 - β₁ + (α₁ - α₂) * u + (α₁ + β₁) * u / (β₁ - α₁ * u)

/-- `D(u) = β₂ + β₂/α₂ + (σ₂ β₂/α₂)/(α₂ u - β₂)`, the increasing part of `(1-x) φ'` in the
variable `u = (1-x)/x`. -/
noncomputable def D (α₂ β₂ u : ℝ) : ℝ :=
  β₂ + β₂ / α₂ + (α₂ + β₂) * β₂ / α₂ / (α₂ * u - β₂)

variable {α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ}

/-- `(1-x) φ' = ψ₀(u) + D(u)` with `u = (1-x)/x`, wherever `ℓ₁ ℓ₂ ≠ 0`. -/
theorem one_sub_mul_φ' (hα₂ : α₂ ≠ 0) {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hl₁ : ℓ α₁ β₁ x ≠ 0) (hl₂ : ℓ α₂ β₂ x ≠ 0) :
    (1 - x) * φ' α₁ β₁ α₂ β₂ x = ψ₀ α₁ β₁ α₂ ((1 - x) / x) + D α₂ β₂ ((1 - x) / x) := by
  have hx : x ≠ 0 := h0.ne'
  have h1' : (1 : ℝ) - x ≠ 0 := (sub_pos.mpr h1).ne'
  have e1 : β₁ - α₁ * ((1 - x) / x) = -ℓ α₁ β₁ x / x := by simp only [ℓ]; field_simp; ring
  have e2 : α₂ * ((1 - x) / x) - β₂ = ℓ α₂ β₂ x / x := by simp only [ℓ]; field_simp
  -- `δ/(ℓ₁ ℓ₂) = -σ₁/ℓ₁ + σ₂/ℓ₂`
  have e3 : (α₁ * β₂ - α₂ * β₁) / (ℓ α₁ β₁ x * ℓ α₂ β₂ x)
      = -(α₁ + β₁) / ℓ α₁ β₁ x + (α₂ + β₂) / ℓ α₂ β₂ x := by
    rw [← ℓ_wronskian α₁ β₁ α₂ β₂ x]; field_simp
  simp only [ψ₀, D, φ']
  rw [e1, e2, e3]
  have hL₂ : ℓ α₂ β₂ x = α₂ * (1 - x) - β₂ * x := rfl
  generalize ℓ α₁ β₁ x = L₁ at hl₁ ⊢
  generalize ℓ α₂ β₂ x = L₂ at hl₂ hL₂ ⊢
  field_simp
  subst hL₂
  ring

/-- `ψ₀(0) = 1 - β₁`. -/
theorem ψ₀_zero (α₁ β₁ α₂ : ℝ) : ψ₀ α₁ β₁ α₂ 0 = 1 - β₁ := by
  simp [ψ₀]

/-- `D < 0` for `u ≥ 0`, if `α₂ > 0 > β₂` and `σ₂ ≥ 0`. -/
theorem D_neg (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) (hσ₂ : 0 ≤ α₂ + β₂) {u : ℝ} (hu : 0 ≤ u) :
    D α₂ β₂ u < 0 := by
  have hP : 0 < α₂ * u - β₂ := by nlinarith
  have t2 : β₂ / α₂ < 0 := div_neg_of_neg_of_pos hβ₂ hα₂
  have t3 : (α₂ + β₂) * β₂ / α₂ / (α₂ * u - β₂) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hσ₂ hβ₂.le) hα₂.le) hP.le
  simp only [D]
  linarith

/-- `D` is increasing on `u ≥ 0`, if `α₂ > 0 > β₂` and `σ₂ ≥ 0`. -/
theorem D_mono (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) (hσ₂ : 0 ≤ α₂ + β₂) {a b : ℝ} (hb : 0 ≤ b)
    (hba : b ≤ a) : D α₂ β₂ b ≤ D α₂ β₂ a := by
  have hQ : 0 < α₂ * b - β₂ := by nlinarith
  have hPQ : α₂ * b - β₂ ≤ α₂ * a - β₂ := by nlinarith
  have hc : (α₂ + β₂) * β₂ / α₂ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hσ₂ hβ₂.le) hα₂.le
  have h := mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le hQ hPQ) hc
  simp only [D, div_eq_mul_one_div ((α₂ + β₂) * β₂ / α₂)]
  linarith

/-- **`ψ₀` is strictly increasing after a point where it exceeds `ψ₀(0)`.**  This is the chord
inequality for the convex function `ψ₀` on `[0, β₁/α₁)`, written out: for `0 < b < a` with
`α₁ a < β₁`,
`(ψ₀(a) - ψ₀(b))/(a - b) = α₁ - α₂ + σ₁ β₁/((β₁ - α₁ a)(β₁ - α₁ b))`
`  > α₁ - α₂ + σ₁/(β₁ - α₁ b) = (ψ₀(b) - ψ₀(0))/b`. -/
theorem ψ₀_lt (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (ha : α₁ * a < β₁) (h : ψ₀ α₁ β₁ α₂ 0 < ψ₀ α₁ β₁ α₂ b) :
    ψ₀ α₁ β₁ α₂ b < ψ₀ α₁ β₁ α₂ a := by
  have hA : 0 < β₁ - α₁ * a := by linarith
  have hB : 0 < β₁ - α₁ * b := by nlinarith
  have e0 : ψ₀ α₁ β₁ α₂ b - ψ₀ α₁ β₁ α₂ 0
      = b * (α₁ - α₂ + (α₁ + β₁) / (β₁ - α₁ * b)) := by
    simp only [ψ₀]; field_simp; ring
  have e1 : ψ₀ α₁ β₁ α₂ a - ψ₀ α₁ β₁ α₂ b
      = (a - b) * (α₁ - α₂ + (α₁ + β₁) / (β₁ - α₁ * b))
        + (a - b) * ((α₁ + β₁) * α₁ * a / ((β₁ - α₁ * a) * (β₁ - α₁ * b))) := by
    simp only [ψ₀]; field_simp; ring
  -- the slope of the chord from `0` to `b` is positive
  have hK : 0 < α₁ - α₂ + (α₁ + β₁) / (β₁ - α₁ * b) :=
    pos_of_mul_pos_right (show 0 < b * _ by linarith) hb.le
  have t1 := mul_pos (sub_pos.mpr hba) hK
  have t2 : 0 < (a - b) * ((α₁ + β₁) * α₁ * a / ((β₁ - α₁ * a) * (β₁ - α₁ * b))) :=
    mul_pos (sub_pos.mpr hba)
      (div_pos (mul_pos (mul_pos (add_pos hα₁ hβ₁) hα₁) (hb.trans hba)) (mul_pos hA hB))
  linarith

/-- **`φ'` has at most one zero in the mixed set** (`β₁ ≥ 1`, `σ₂ ≥ 0`): two zeros `z₁ < z₂`
of `φ'` where the hump falls and the increasing term rises are impossible. -/
theorem φ'_zeros_finite_slope (hα₁ : 0 < α₁) (hβ₁ : 1 ≤ β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0)
    (hσ₂ : 0 ≤ α₂ + β₂) {z₁ z₂ : ℝ} (h0 : 0 < z₁) (h12 : z₁ < z₂) (h1 : z₂ < 1)
    (hl₁ : ℓ α₁ β₁ z₁ < 0) (n₁ : φ' α₁ β₁ α₂ β₂ z₁ = 0) (n₂ : φ' α₁ β₁ α₂ β₂ z₂ = 0) :
    False := by
  have hz₂ : 0 < z₂ := h0.trans h12
  have hβ₁' : 0 < β₁ := by linarith
  have l₁₂ : ℓ α₁ β₁ z₂ < 0 := (ℓ_lt_of_sum_pos (add_pos hα₁ hβ₁') h12).trans hl₁
  -- the zeros of `(1-x) φ' = ψ₀(u) + D(u)` in the variable `u = (1-x)/x`
  have ea := one_sub_mul_φ' (α₁ := α₁) (β₁ := β₁) (β₂ := β₂) hα₂.ne' h0 (h12.trans h1) hl₁.ne
    (ℓ_pos_of_increasing hα₂ hβ₂ h0 (h12.trans h1)).ne'
  have eb := one_sub_mul_φ' (α₁ := α₁) (β₁ := β₁) (β₂ := β₂) hα₂.ne' hz₂ h1 l₁₂.ne
    (ℓ_pos_of_increasing hα₂ hβ₂ hz₂ h1).ne'
  rw [n₁, mul_zero] at ea
  rw [n₂, mul_zero] at eb
  set a := (1 - z₁) / z₁ with ha_def
  set b := (1 - z₂) / z₂ with hb_def
  have hb : 0 < b := div_pos (sub_pos.mpr h1) hz₂
  have hba : b < a := by
    rw [hb_def, ha_def, div_lt_div_iff₀ hz₂ h0]; nlinarith
  have ha : α₁ * a < β₁ := by
    rw [ha_def, ← mul_div_assoc, div_lt_iff₀ h0]
    simp only [ℓ] at hl₁; linarith
  -- at the zero `b`: `ψ₀(b) = -D(b) > 0 ≥ ψ₀(0)`
  have hD := D_neg hα₂ hβ₂ hσ₂ hb.le (u := b)
  have hψ : ψ₀ α₁ β₁ α₂ 0 < ψ₀ α₁ β₁ α₂ b := by rw [ψ₀_zero]; linarith
  have := ψ₀_lt (α₂ := α₂) hα₁ hβ₁' hb hba ha hψ
  have := D_mono hα₂ hβ₂ hσ₂ hb.le hba.le
  linarith

/-- **Hump and increasing term with `β₁ ≥ 1` and `σ₂ ≥ 0`: at most two critical points.**
All critical points lie after the peak, and between two of them `φ'` vanishes; by
`φ'_zeros_finite_slope` this happens at most once. -/
theorem zerosLE_crit_hump_increasing_finite_slope (hα₁ : 0 < α₁) (hβ₁ : 1 ≤ β₁) (hα₂ : 0 < α₂)
    (hβ₂ : β₂ < 0) (hσ₂ : 0 ≤ α₂ + β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  apply zerosLE_of_no_chain
  intro e he hz
  have h01 : e 0 < e 1 := he (by decide)
  have h12 : e 1 < e 2 := he (by decide)
  obtain ⟨p0, q0, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  obtain ⟨-, q2, c2⟩ := hz 2
  have hβ₁' : 0 < β₁ := by linarith
  have h₂ : IncreasingW α₂ β₂ := IncreasingW.of_strict ⟨hα₂, hβ₂⟩
  obtain ⟨s0, -⟩ := crit_after_peakW hα₁ hβ₁' h₂ hγ₁ hγ₂ p0 q0 c0
  obtain ⟨s1, -⟩ := crit_after_peakW hα₁ hβ₁' h₂ hγ₁ hγ₂ p1 q1 c1
  have L0 := ℓ_ne_afterW hα₁ hβ₁' h₂ p0 q1 s0
  have L1 := ℓ_ne_afterW hα₁ hβ₁' h₂ p1 q2 s1
  -- Rolle's theorem for `φ`: `φ'` vanishes at `z₁ ∈ (e 0, e 1)` and at `z₂ ∈ (e 1, e 2)`
  obtain ⟨z₁, a1, b1, n1⟩ := exists_N_zero hγ₁ hγ₂ p0 h01 q1 L0.1 L0.2 c0 c1
  obtain ⟨z₂, a2, b2, n2⟩ := exists_N_zero hγ₁ hγ₂ p1 h12 q2 L1.1 L1.2 c1 c2
  have hz₁ : z₁ ∈ Icc (e 0) (e 1) := ⟨a1.le, b1.le⟩
  have hz₂ : z₂ ∈ Icc (e 1) (e 2) := ⟨a2.le, b2.le⟩
  have φ₁ : φ' α₁ β₁ α₂ β₂ z₁ = 0 := by
    rw [φ'_eq_N (p0.trans a1) (b1.trans q1) (L0.1 z₁ hz₁) (L0.2 z₁ hz₁), n1, zero_div]
  have φ₂ : φ' α₁ β₁ α₂ β₂ z₂ = 0 := by
    rw [φ'_eq_N (p1.trans a2) (b2.trans q2) (L1.1 z₂ hz₂) (L1.2 z₂ hz₂), n2, zero_div]
  have l₁ : ℓ α₁ β₁ z₁ < 0 := (ℓ_lt_of_sum_pos (add_pos hα₁ hβ₁') a1).trans s0
  exact φ'_zeros_finite_slope hα₁ hβ₁ hα₂ hβ₂ hσ₂ (p0.trans a1) (b1.trans a2) (b2.trans q2) l₁
    φ₁ φ₂

/-- **Proposition 5(a), the case `β₁ ≥ 1`**: a hump that vanishes at `x = 1` at least linearly
plus an increasing term give at most three zeros.  If `σ₂ ≤ σ₁` this is row (g) of the table;
otherwise `σ₂ > σ₁ > 0`, and there are at most two critical points. -/
theorem zerosLE_hump_increasing_three_finite_slope (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hβ : 1 ≤ β₁) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 := by
  rcases le_or_gt (α₂ + β₂) (α₁ + β₁) with h | h
  · exact zerosLE_hump_increasing_three hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ h
  · exact (zerosLE_crit_hump_increasing_finite_slope hα₁ hβ hα₂ hβ₂ (by linarith) hγ₁
      hγ₂).f_of_crit

/-- **Proposition 5(a)**: for a hump plus an increasing term, `Z(f) ≤ 3` if `σ₂ ≤ σ₁` or
`β₁ ≥ 1`. -/
theorem prop_five_a (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (h : α₂ + β₂ ≤ α₁ + β₁ ∨ 1 ≤ β₁) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 := by
  rcases h with h | h
  · exact zerosLE_hump_increasing_three hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ h
  · exact zerosLE_hump_increasing_three_finite_slope hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ h

/-- **Proposition 5(a) for a decreasing term** (replace `x` by `1 - x`, which exchanges `α` and
`β`): a hump with `α₁ ≥ 1` plus a decreasing term give at most three zeros. -/
theorem zerosLE_hump_decreasing_three_finite_slope (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : α₂ < 0) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hα : 1 ≤ α₁) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 3 :=
  (zerosLE_hump_increasing_three_finite_slope hβ₁ hα₁ hβ₂ hα₂ hγ₁ hγ₂ hα).reflect

end SignChar
