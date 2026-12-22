module

public import TwoTrinomials.ExactMaximum

@[expose] public section

/-!
# Attainment in Theorem A: level crossings

Theorem A of the paper says `max_{γ₁,γ₂>0} Z(f) = 1 + k + r`.  The upper bound of `theorem_A`
is `chain_of_zerosGE` in `TheoremA.lean`; the upper bound with sign changes
(Proposition 6) is in `ExactMaximum.lean`.  This file proves the general tool for the
attainment and a few helpers; the attainment row by row is in `Shapes.lean`.

* **Level crossings** (`zerosGE_of_alternating`): if `g` is continuous on `(0,1)` and has
  alternating signs at `ν₀ < ν₁ < ⋯ < ν_{m-1}` and the opposite signs near `0` and near `1`, then
  `g` has `m + 1` zeros.  Applied to `g = γ₁ F_c - 1`: if `F_c` lies alternately above and
  below the level `1/γ₁` at the `νᵢ`, and towards the ends on the other side of the level, then
  `f` has `m + 1` zeros.  Only the values at the `νᵢ` and the end behaviour matter.
* Helpers: `continuousOn_φ` where `ℓ₁ ℓ₂ ≠ 0`; `crit_neg_of_lt` (`F_c` falls where `φ > c` and
  `ℓ₁ < 0 < ℓ₂`); `f_lt_of_crit_neg` (mean value theorem); `f_div_eq`
  (`f = (F_c - L)/L` for `γ₁ = 1/L`, `γ₂ = e^c/L`); `turning_point_valley`.
-/

open Real Set Filter Topology

namespace SignChar

variable {α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ}

/-! ## Level crossings -/

/-- **Level crossings.** Let `g` be continuous on `(0,1)`, and let `ν 0 < ν 1 < ⋯ < ν (m-1)`
in `(0,1)` be points where `g` has alternating signs, `(-1)^i e g(νᵢ) > 0`, while near `0` the
sign of `g` is that of `-e` and near `1` that of `(-1)^m e`.  Then `g` has at least `m + 1` zeros
in `(0,1)`.  For `g = γ₁ F_c - 1` this is the step of the proof of Theorem A: `1/γ₁` below all
local maxima and above all local minima of `F_c`, and `F_c` on the other side of `1/γ₁` towards
the ends.  (The points are indexed by `ℕ`; only `ν 0, …, ν (m-1)` matter.) -/
theorem zerosGE_of_alternating {g : ℝ → ℝ} (hc : ContinuousOn g (Ioo 0 1)) {m : ℕ}
    (ν : ℕ → ℝ) (hν : ∀ i < m, 0 < ν i ∧ ν i < 1) (hmono : ∀ i, i + 1 < m → ν i < ν (i + 1))
    {e : ℝ} (hs : ∀ i < m, 0 < (-1) ^ i * e * g (ν i))
    (h0 : ∀ᶠ x in 𝓝[>] 0, 0 < -e * g x) (h1 : ∀ᶠ x in 𝓝[<] 1, 0 < (-1) ^ m * e * g x) :
    ZerosGE g (m + 1) := by
  have ea : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range m, x < ν i :=
    (Finset.eventually_all _).mpr fun i hi =>
      nhdsWithin_le_nhds (Iio_mem_nhds (hν i (Finset.mem_range.mp hi)).1)
  have eb : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∀ i ∈ Finset.range m, ν i < x :=
    (Finset.eventually_all _).mpr fun i hi =>
      nhdsWithin_le_nhds (Ioi_mem_nhds (hν i (Finset.mem_range.mp hi)).2)
  have ea2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 / 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  have eb2 : ∀ᶠ x in 𝓝[<] (1 : ℝ), 1 / 2 < x := nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  obtain ⟨a, ha0, ha, haν, ha2⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi 0).and (h0.and (ea.and ea2))).exists
  obtain ⟨b, hb1, hb, hbν, hb2⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Iio 1).and (h1.and (eb.and eb2))).exists
  simp only [Finset.mem_range] at haν hbν
  have hane : e ≠ 0 := by rintro rfl; simp at ha
  -- the points `a, ν 0, …, ν (m-1), b`
  let q : ℕ → ℝ := fun k => if k = 0 then a else if k - 1 < m then ν (k - 1) else b
  have q_lt : ∀ k, k < m + 1 → q k < q (k + 1) := by
    intro k hk
    simp only [q]
    rcases k with _ | k
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, ↓reduceIte]
      split_ifs with h
      · exact haν 0 h
      · linarith
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, ↓reduceIte]
      have hk' : k < m := by omega
      simp only [hk', ↓reduceIte]
      split_ifs with h
      · exact hmono k h
      · exact hbν k hk'
  have q_sign : ∀ k, k < m + 2 → 0 < (-1) ^ k * (-e) * g (q k) := by
    intro k hk
    simp only [q]
    rcases k with _ | k
    · simpa using ha
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, ↓reduceIte]
      split_ifs with h
      · have := hs k h
        have e1 : (-1 : ℝ) ^ (k + 1) * -e * g (ν k) = (-1) ^ k * e * g (ν k) := by ring
        rw [e1]; exact this
      · have hkm : k = m := by omega
        subst hkm
        have e1 : (-1 : ℝ) ^ (k + 1) * -e * g b = (-1) ^ k * e * g b := by ring
        rw [e1]; exact hb
  have q_in : ∀ k, k < m + 2 → 0 < q k ∧ q k < 1 := by
    intro k hk
    simp only [q]
    split_ifs with h h'
    · exact ⟨ha0, by linarith⟩
    · exact hν _ h'
    · exact ⟨by linarith, hb1⟩
  refine zerosGE_of_signs (fun k : Fin (m + 2) => q k) ?_ (q_in 0 (by omega)).1
    (q_in (m + 1) (by omega)).2 hc ?_
  · exact Fin.strictMono_iff_lt_succ.mpr fun i => q_lt i i.isLt
  · intro i
    have A := q_sign i (by omega)
    have B := q_sign (i + 1) (by omega)
    simp only [Fin.val_castSucc, Fin.val_succ]
    have sq : ((-1 : ℝ) ^ (i : ℕ)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have key : ((-1) ^ (i : ℕ) * -e * g (q i)) * ((-1) ^ ((i : ℕ) + 1) * -e * g (q (i + 1)))
        = -(e * e) * (g (q i) * g (q (i + 1))) := by
      rw [pow_succ]; linear_combination (-(e * e) * (g (q i) * g (q (i + 1)))) * sq
    have hpos := mul_pos A B
    rw [key] at hpos
    nlinarith [mul_self_pos.mpr hane]

/-! ## Helpers -/

/-- `φ` is continuous where `ℓ₁ ℓ₂ ≠ 0`. -/
theorem continuousOn_φ {S : Set ℝ} (hS : ∀ x ∈ S, 0 < x ∧ x < 1)
    (hl : ∀ x ∈ S, ℓ α₁ β₁ x ≠ 0 ∧ ℓ α₂ β₂ x ≠ 0) : ContinuousOn (φ α₁ β₁ α₂ β₂) S :=
  fun x hx => (hasDerivAt_φ (hS x hx).1 (hS x hx).2 (hl x hx).1 (hl x hx).2).continuousAt
    |>.continuousWithinAt

/-- Where `ℓ₁ < 0 < ℓ₂`, `F_c` falls where `φ > c`. -/
theorem crit_neg_of_lt (c : ℝ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hl₁ : ℓ α₁ β₁ x < 0)
    (hl₂ : 0 < ℓ α₂ β₂ x) (h : c < φ α₁ β₁ α₂ β₂ x) : crit α₁ β₁ α₂ β₂ 1 (exp c) x < 0 := by
  rw [crit_eq_exp_sub c h0 h1 (mul_neg_of_neg_of_pos hl₁ hl₂)]
  exact mul_neg_of_pos_of_neg (mul_pos (s_pos α₂ β₂ h0 h1) hl₂)
    (sub_neg.mpr (exp_lt_exp.mpr h))

/-- If `f'` is negative on `(u,v)`, then `f(v) < f(u)` (mean value theorem). -/
theorem f_lt_of_crit_neg {u v : ℝ} (h0 : 0 < u) (huv : u < v) (h1 : v < 1)
    (h : ∀ x ∈ Ioo u v, crit α₁ β₁ α₂ β₂ γ₁ γ₂ x < 0) :
    f α₁ β₁ α₂ β₂ γ₁ γ₂ v < f α₁ β₁ α₂ β₂ γ₁ γ₂ u := by
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope (f α₁ β₁ α₂ β₂ γ₁ γ₂)
    (fun x => crit α₁ β₁ α₂ β₂ γ₁ γ₂ x / (x * (1 - x))) huv
    ((continuousOn_f α₁ β₁ α₂ β₂ γ₁ γ₂).mono fun x hx => ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩)
    (fun x hx => hasDerivAt_f (h0.trans hx.1) (hx.2.trans h1))
  have hneg : crit α₁ β₁ α₂ β₂ γ₁ γ₂ z / (z * (1 - z)) < 0 :=
    div_neg_of_neg_of_pos (h z hz) (mul_pos (h0.trans hz.1) (sub_pos.mpr (hz.2.trans h1)))
  rw [hz'] at hneg
  have := (div_neg_iff.mp hneg)
  rcases this with ⟨_, h2⟩ | ⟨h2, _⟩
  · linarith
  · linarith

/-- `f` with `γ₁ = 1/L`, `γ₂ = e^c/L` is `(F_c - L)/L`, where `F_c = f 1 (e^c) + 1`. -/
theorem f_div_eq {L c x : ℝ} (hL : L ≠ 0) :
    f α₁ β₁ α₂ β₂ (1 / L) (exp c / L) x = (f α₁ β₁ α₂ β₂ 1 (exp c) x + 1 - L) / L := by
  simp only [f]; field_simp; ring

/-- The turning point `λ₁* = α₁/(α₁+β₁)` of a valley lies in `(0,1)`. -/
theorem turning_point_valley {α β : ℝ} (hα : α < 0) (hβ : β < 0) :
    0 < α / (α + β) ∧ α / (α + β) < 1 ∧ ℓ α β (α / (α + β)) = 0 := by
  have hσ : α + β < 0 := add_neg hα hβ
  refine ⟨div_pos_of_neg_of_neg hα hσ, (div_lt_one_of_neg hσ).mpr (by linarith), ?_⟩
  have h : (α + β) * (α / (α + β)) = α := mul_div_cancel₀ α hσ.ne
  simp only [ℓ]; linear_combination -h

end SignChar
