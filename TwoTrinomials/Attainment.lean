module

public import TwoTrinomials.ExactMaximum

@[expose] public section

/-!
# Attainment in Theorem A: level crossings and solutions of `φ = c`

Theorem A of the paper says `max_{γ₁,γ₂>0} Z(f) = 1 + k + r`.  The upper bound is in
`ExactMaximum.lean`.  This file proves general tools for the attainment and the attainment in
the cases with one critical point.

* **Level crossings** (`zerosGE_of_alternating`): if `g` is continuous on `(0,1)` and has
  alternating signs at `ν₀ < ν₁ < ⋯ < ν_{m-1}` and the opposite signs near `0` and near `1`, then
  `g` has `m + 1` zeros.  Applied to `g = γ₁ F_c - 1`: if `F_c` has alternately local maxima and
  minima at the `νᵢ`, the level `1/γ₁` lies below all maxima and above all minima, and towards
  the ends `F_c` lies on the other side of the level, then `f` has `m + 1` zeros.  For this lower
  bound only the values at the `νᵢ` and the end behaviour matter, not the monotonicity of `F_c`.
* **Solutions of `φ = c`** by the intermediate value theorem (`exists_eq_of_tendsto_atBot_left`
  and three variants): for a function continuous on a piece, tending to `±∞` at one end and on
  the other side of `c` at some point; `continuousOn_φ` where `ℓ₁ ℓ₂ ≠ 0`, and `φ_strictAntiOn`
  (Lemma 1 integrated: `φ` strictly decreasing where `ℓ₁ < 0 < ℓ₂` and `δ ≥ 0`).
* **One critical point** (`zerosGE_two_of_one_min`): if `F_c = s₁ + e^c s₂` falls on `(0,ν)`
  and rises on `(ν,1)`, then `γ₁ = 1/L`, `γ₂ = e^c/L` with `L` slightly above `F_c(ν)` give two
  zeros of `f = γ₁ F_c - 1`.  This needs no limits of `F_c` at `0` and `1`: three points
  `ν/2 < ν < (ν+1)/2` suffice.
* **Theorem A with `1 + k + r = 2`**: row (d) with `δ ≥ 0` (`attain_decreasing_increasing`) and
  row (c) (`attain_valley_increasing`).  The mixed set is one interval (`(0,1)`, resp.
  `(0,λ₁*)`) on which `ℓ₁ < 0 < ℓ₂`, and `φ` decreases strictly from `+∞` to `-∞`, so `φ = c`
  has exactly one solution `ν` for every `c`; by `crit_eq_exp_sub`, `F_c' < 0` before `ν` and
  `F_c' > 0` after it (also beyond the mixed set, where both terms rise).  For every ratio
  `γ₂/γ₁ = e^c` there are coefficients with two zeros, and with the upper bounds of Theorem 1,
  `max Z(f) = 2` (`max_decreasing_increasing`, `max_valley_increasing`).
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


/-! ## Solutions of `φ = c` by the intermediate value theorem -/

/-- **Solutions of `g = c` by the intermediate value theorem.** If `g` is continuous on `(u,w]`,
tends to `-∞` at `u` and `c < g(w)`, then `g = c` somewhere in `(u,w)`; the three variants below
treat `+∞` and the right end.  Used for `g = φ` on a piece of the mixed set. -/
theorem exists_eq_of_tendsto_atBot_left {g : ℝ → ℝ} {u w c : ℝ} (huw : u < w)
    (hc : ContinuousOn g (Ioc u w)) (hlim : Tendsto g (𝓝[>] u) atBot) (hw : c < g w) :
    ∃ x ∈ Ioo u w, g x = c := by
  obtain ⟨a, ha, hau, haw⟩ := ((hlim.eventually (eventually_lt_atBot c)).and
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] u, x ∈ Ioi u).and
      (nhdsWithin_le_nhds (Iio_mem_nhds huw)))).exists
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Ioo haw.le
    (hc.mono (Icc_subset_Ioc hau le_rfl)) ⟨ha, hw⟩
  exact ⟨x, ⟨hau.trans hx.1, hx.2⟩, hgx⟩

theorem exists_eq_of_tendsto_atTop_left {g : ℝ → ℝ} {u w c : ℝ} (huw : u < w)
    (hc : ContinuousOn g (Ioc u w)) (hlim : Tendsto g (𝓝[>] u) atTop) (hw : g w < c) :
    ∃ x ∈ Ioo u w, g x = c := by
  obtain ⟨a, ha, hau, haw⟩ := ((hlim.eventually (eventually_gt_atTop c)).and
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] u, x ∈ Ioi u).and
      (nhdsWithin_le_nhds (Iio_mem_nhds huw)))).exists
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Ioo' haw.le
    (hc.mono (Icc_subset_Ioc hau le_rfl)) ⟨hw, ha⟩
  exact ⟨x, ⟨hau.trans hx.1, hx.2⟩, hgx⟩

theorem exists_eq_of_tendsto_atBot_right {g : ℝ → ℝ} {w v c : ℝ} (hwv : w < v)
    (hc : ContinuousOn g (Ico w v)) (hlim : Tendsto g (𝓝[<] v) atBot) (hw : c < g w) :
    ∃ x ∈ Ioo w v, g x = c := by
  obtain ⟨b, hb, hbv, hwb⟩ := ((hlim.eventually (eventually_lt_atBot c)).and
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] v, x ∈ Iio v).and
      (nhdsWithin_le_nhds (Ioi_mem_nhds hwv)))).exists
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Ioo' hwb.le
    (hc.mono (Icc_subset_Ico_right hbv)) ⟨hb, hw⟩
  exact ⟨x, ⟨hx.1, hx.2.trans hbv⟩, hgx⟩

theorem exists_eq_of_tendsto_atTop_right {g : ℝ → ℝ} {w v c : ℝ} (hwv : w < v)
    (hc : ContinuousOn g (Ico w v)) (hlim : Tendsto g (𝓝[<] v) atTop) (hw : g w < c) :
    ∃ x ∈ Ioo w v, g x = c := by
  obtain ⟨b, hb, hbv, hwb⟩ := ((hlim.eventually (eventually_gt_atTop c)).and
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] v, x ∈ Iio v).and
      (nhdsWithin_le_nhds (Ioi_mem_nhds hwv)))).exists
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Ioo hwb.le
    (hc.mono (Icc_subset_Ico_right hbv)) ⟨hw, hb⟩
  exact ⟨x, ⟨hx.1, hx.2.trans hbv⟩, hgx⟩

/-- `φ` is continuous where `ℓ₁ ℓ₂ ≠ 0`. -/
theorem continuousOn_φ {S : Set ℝ} (hS : ∀ x ∈ S, 0 < x ∧ x < 1)
    (hl : ∀ x ∈ S, ℓ α₁ β₁ x ≠ 0 ∧ ℓ α₂ β₂ x ≠ 0) : ContinuousOn (φ α₁ β₁ α₂ β₂) S :=
  fun x hx => (hasDerivAt_φ (hS x hx).1 (hS x hx).2 (hl x hx).1 (hl x hx).2).continuousAt
    |>.continuousWithinAt

/-- **Lemma 1 (monotone log-ratio), integrated**: where `ℓ₁ < 0 < ℓ₂` and `δ ≥ 0`, `φ` is
strictly decreasing. -/
theorem φ_strictAntiOn (hδ : 0 ≤ α₁ * β₂ - α₂ * β₁) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hl₁ : ∀ x ∈ Ioo u v, ℓ α₁ β₁ x < 0) (hl₂ : ∀ x ∈ Ioo u v, 0 < ℓ α₂ β₂ x) :
    StrictAntiOn (φ α₁ β₁ α₂ β₂) (Ioo u v) := by
  have hS : ∀ x ∈ Ioo u v, 0 < x ∧ x < 1 := fun x hx => ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩
  refine strictAntiOn_of_deriv_neg (convex_Ioo u v)
    (continuousOn_φ hS fun x hx => ⟨(hl₁ x hx).ne, (hl₂ x hx).ne'⟩) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_φ (hS x hx).1 (hS x hx).2 (hl₁ x hx).ne (hl₂ x hx).ne').deriv]
  exact φ'_neg hδ (hS x hx).1 (hS x hx).2 (hl₁ x hx) (hl₂ x hx)

/-- Where `ℓ₁ < 0 < ℓ₂`, `F_c` falls where `φ > c`. -/
theorem crit_neg_of_lt (c : ℝ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hl₁ : ℓ α₁ β₁ x < 0)
    (hl₂ : 0 < ℓ α₂ β₂ x) (h : c < φ α₁ β₁ α₂ β₂ x) : crit α₁ β₁ α₂ β₂ 1 (exp c) x < 0 := by
  rw [crit_eq_exp_sub c h0 h1 (mul_neg_of_neg_of_pos hl₁ hl₂)]
  exact mul_neg_of_pos_of_neg (mul_pos (s_pos α₂ β₂ h0 h1) hl₂)
    (sub_neg.mpr (exp_lt_exp.mpr h))

/-! ## One critical point: two zeros -/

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

/-- If `f'` is positive on `(u,v)`, then `f(u) < f(v)`. -/
theorem f_lt_of_crit_pos {u v : ℝ} (h0 : 0 < u) (huv : u < v) (h1 : v < 1)
    (h : ∀ x ∈ Ioo u v, 0 < crit α₁ β₁ α₂ β₂ γ₁ γ₂ x) :
    f α₁ β₁ α₂ β₂ γ₁ γ₂ u < f α₁ β₁ α₂ β₂ γ₁ γ₂ v := by
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope (f α₁ β₁ α₂ β₂ γ₁ γ₂)
    (fun x => crit α₁ β₁ α₂ β₂ γ₁ γ₂ x / (x * (1 - x))) huv
    ((continuousOn_f α₁ β₁ α₂ β₂ γ₁ γ₂).mono fun x hx => ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩)
    (fun x hx => hasDerivAt_f (h0.trans hx.1) (hx.2.trans h1))
  have hpos : 0 < crit α₁ β₁ α₂ β₂ γ₁ γ₂ z / (z * (1 - z)) :=
    div_pos (h z hz) (mul_pos (h0.trans hz.1) (sub_pos.mpr (hz.2.trans h1)))
  rw [hz'] at hpos
  have := (div_pos_iff.mp hpos)
  rcases this with ⟨h2, _⟩ | ⟨_, h2⟩
  · linarith
  · linarith

/-- `f` with `γ₁ = 1/L`, `γ₂ = e^c/L` is `(F_c - L)/L`, where `F_c = f 1 (e^c) + 1`. -/
theorem f_div_eq {L c x : ℝ} (hL : L ≠ 0) :
    f α₁ β₁ α₂ β₂ (1 / L) (exp c / L) x = (f α₁ β₁ α₂ β₂ 1 (exp c) x + 1 - L) / L := by
  simp only [f]; field_simp; ring

/-- **One minimum, two zeros.** If `F_c = s₁ + e^c s₂` falls on `(0,ν)` and rises on `(ν,1)`,
then for `γ₁ = 1/L`, `γ₂ = e^c/L` with `L` slightly above `F_c(ν)`, `f = γ₁ F_c - 1` has two
zeros. -/
theorem zerosGE_two_of_one_min {c ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1)
    (hneg : ∀ x, 0 < x → x < ν → crit α₁ β₁ α₂ β₂ 1 (exp c) x < 0)
    (hpos : ∀ x, ν < x → x < 1 → 0 < crit α₁ β₁ α₂ β₂ 1 (exp c) x) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  set F := fun x => f α₁ β₁ α₂ β₂ 1 (exp c) x + 1 with hF
  set u := ν / 2
  set w := (ν + 1) / 2
  have hu0 : 0 < u := by positivity
  have huν : u < ν := by simp only [u]; linarith
  have hνw : ν < w := by simp only [w]; linarith
  have hw1 : w < 1 := by simp only [w]; linarith
  have A : F ν < F u := by
    simp only [F]
    linarith [f_lt_of_crit_neg hu0 huν h1 (fun x hx => hneg x (hu0.trans hx.1) hx.2)]
  have B : F ν < F w := by
    simp only [F]
    linarith [f_lt_of_crit_pos h0 hνw hw1 (fun x hx => hpos x hx.1 (hx.2.trans hw1))]
  have Fpos : 0 < F ν := by
    simp only [F, f]
    have := s_pos α₁ β₁ h0 h1
    have := s_pos α₂ β₂ h0 h1
    have := exp_pos c
    nlinarith
  set L := (F ν + min (F u) (F w)) / 2
  have hL1 : F ν < L := by simp only [L]; have := lt_min A B; linarith
  have hL2 : L < F u := by simp only [L]; have := min_le_left (F u) (F w); linarith
  have hL3 : L < F w := by simp only [L]; have := min_le_right (F u) (F w); linarith
  have hL : 0 < L := Fpos.trans hL1
  refine ⟨1 / L, exp c / L, by positivity, by positivity, by ring, ?_⟩
  have e : ∀ x, f α₁ β₁ α₂ β₂ (1 / L) (exp c / L) x = (F x - L) / L := fun x => f_div_eq hL.ne'
  refine zerosGE_of_signs ![u, ν, w] ?_ hu0 hw1 (continuousOn_f _ _ _ _ _ _) ?_
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i
    · exact huν
    · exact hνw
  · intro i
    fin_cases i
    · show f α₁ β₁ α₂ β₂ (1 / L) (exp c / L) u * f α₁ β₁ α₂ β₂ (1 / L) (exp c / L) ν < 0
      rw [e, e]
      exact mul_neg_of_pos_of_neg (div_pos (by linarith) hL) (div_neg_of_neg_of_pos (by linarith) hL)
    · show f α₁ β₁ α₂ β₂ (1 / L) (exp c / L) ν * f α₁ β₁ α₂ β₂ (1 / L) (exp c / L) w < 0
      rw [e, e]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hL) (div_pos (by linarith) hL)

/-! ## Row (d) with `δ ≥ 0` -/

/-- **Theorem A, attainment, row (d) with `δ ≥ 0`.** For a decreasing term plus an increasing
term with `δ ≥ 0`, the mixed set is `(0,1)`, `N` has no sign change there (`r = 0`), and for
every ratio `γ₂/γ₁ = e^c` there are coefficients with two zeros, `1 + k + r = 2`. -/
theorem attain_decreasing_increasing (hα₁ : α₁ < 0) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂)
    (hβ₂ : β₂ < 0) (hδ : 0 ≤ α₁ * β₂ - α₂ * β₁) (c : ℝ) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  have hl₁ : ∀ x ∈ Ioo (0 : ℝ) 1, ℓ α₁ β₁ x < 0 := fun x hx =>
    ℓ_neg_of_decreasing hα₁ hβ₁ hx.1 hx.2
  have hl₂ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < ℓ α₂ β₂ x := fun x hx =>
    ℓ_pos_of_increasing hα₂ hβ₂ hx.1 hx.2
  have hcont : ContinuousOn (φ α₁ β₁ α₂ β₂) (Ioo 0 1) :=
    continuousOn_φ (fun x hx => hx) fun x hx => ⟨(hl₁ x hx).ne, (hl₂ x hx).ne'⟩
  have anti := φ_strictAntiOn hδ le_rfl le_rfl hl₁ hl₂
  have lim0 := tendsto_φ_zero_atTop (β₁ := β₁) (β₂ := β₂) hα₁.ne hα₂.ne' (by linarith)
  have lim1 := tendsto_φ_one_atBot (α₁ := α₁) (α₂ := α₂) hβ₁.ne' hβ₂.ne (by linarith)
  -- the solution `ν` of `φ = c`
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨ν, hν, hνc⟩ : ∃ ν ∈ Ioo (0 : ℝ) 1, φ α₁ β₁ α₂ β₂ ν = c := by
    rcases lt_trichotomy (φ α₁ β₁ α₂ β₂ (1 / 2)) c with h | h | h
    · obtain ⟨x, hx, hxc⟩ := exists_eq_of_tendsto_atTop_left (by norm_num : (0 : ℝ) < 1 / 2)
        (hcont.mono fun y hy => ⟨hy.1, hy.2.trans_lt (by norm_num)⟩) lim0 h
      exact ⟨x, ⟨hx.1, hx.2.trans (by norm_num)⟩, hxc⟩
    · exact ⟨1 / 2, hhalf, h⟩
    · obtain ⟨x, hx, hxc⟩ := exists_eq_of_tendsto_atBot_right (by norm_num : (1 / 2 : ℝ) < 1)
        (hcont.mono fun y hy => ⟨by linarith [hy.1], hy.2⟩) lim1 h
      exact ⟨x, ⟨by linarith [hx.1], hx.2⟩, hxc⟩
  refine zerosGE_two_of_one_min hν.1 hν.2 (fun x hx0 hxν => ?_) (fun x hνx hx1 => ?_)
  · have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hxν.trans hν.2⟩
    exact crit_neg_of_lt c hx0 hx.2 (hl₁ x hx) (hl₂ x hx) (hνc ▸ anti hx hν hxν)
  · have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hν.1.trans hνx, hx1⟩
    exact (crit_pos_iff c hx.1 hx1 (hl₁ x hx) (hl₂ x hx)).mpr (hνc ▸ anti hν hx hνx)

/-- **Theorem A for row (d) with `δ ≥ 0`**: `max Z(f) = 2`. -/
theorem max_decreasing_increasing (hα₁ : α₁ < 0) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂)
    (hβ₂ : β₂ < 0) (hδ : 0 ≤ α₁ * β₂ - α₂ * β₁) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  obtain ⟨γ₁, γ₂, h1, h2, -, h⟩ := attain_decreasing_increasing hα₁ hβ₁ hα₂ hβ₂ hδ 0
  exact ⟨⟨γ₁, γ₂, h1, h2, h⟩, fun γ₁ γ₂ h1 h2 =>
    zerosLE_decreasing_increasing hα₁ hβ₁ hα₂ hβ₂ h1 h2 hδ⟩


/-! ## Row (c) -/

/-- The turning point `λ₁* = α₁/(α₁+β₁)` of a valley lies in `(0,1)`. -/
theorem turning_point_valley {α β : ℝ} (hα : α < 0) (hβ : β < 0) :
    0 < α / (α + β) ∧ α / (α + β) < 1 ∧ ℓ α β (α / (α + β)) = 0 := by
  have hσ : α + β < 0 := add_neg hα hβ
  refine ⟨div_pos_of_neg_of_neg hα hσ, (div_lt_one_of_neg hσ).mpr (by linarith), ?_⟩
  have h : (α + β) * (α / (α + β)) = α := mul_div_cancel₀ α hσ.ne
  simp only [ℓ]; linear_combination -h

/-- **Theorem A, attainment, row (c)**: for a valley plus an increasing term, the mixed set is
`(0, λ₁*)`, `N` has no sign change there (`r = 0`), and for every ratio `γ₂/γ₁ = e^c` there are
coefficients with two zeros, `1 + k + r = 2`. -/
theorem attain_valley_increasing (hα₁ : α₁ < 0) (hβ₁ : β₁ < 0) (hα₂ : 0 < α₂)
    (hβ₂ : β₂ < 0) (c : ℝ) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ γ₂ = γ₁ * exp c ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  have hδ : 0 ≤ α₁ * β₂ - α₂ * β₁ := by
    have := mul_pos_of_neg_of_neg hα₁ hβ₂
    have := mul_neg_of_pos_of_neg hα₂ hβ₁
    linarith
  obtain ⟨t0, t1, tl⟩ := turning_point_valley hα₁ hβ₁
  set τ := α₁ / (α₁ + β₁)
  have hσ : α₁ + β₁ < 0 := add_neg hα₁ hβ₁
  have hℓ : ∀ x, ℓ α₁ β₁ x = (α₁ + β₁) * (τ - x) := fun x => by
    have := ℓ_sub α₁ β₁ x τ; rw [tl] at this; linarith
  have hl₁ : ∀ x ∈ Ioo (0 : ℝ) τ, ℓ α₁ β₁ x < 0 := fun x hx => by
    rw [hℓ]; exact mul_neg_of_neg_of_pos hσ (sub_pos.mpr hx.2)
  have hl₁' : ∀ x, τ ≤ x → 0 ≤ ℓ α₁ β₁ x := fun x hx => by
    rw [hℓ]; exact mul_nonneg_of_nonpos_of_nonpos hσ.le (by linarith)
  have hl₂ : ∀ x ∈ Ioo (0 : ℝ) τ, 0 < ℓ α₂ β₂ x := fun x hx =>
    ℓ_pos_of_increasing hα₂ hβ₂ hx.1 (hx.2.trans t1)
  have hcont : ContinuousOn (φ α₁ β₁ α₂ β₂) (Ioo 0 τ) :=
    continuousOn_φ (fun x hx => ⟨hx.1, hx.2.trans t1⟩) fun x hx => ⟨(hl₁ x hx).ne, (hl₂ x hx).ne'⟩
  have anti := φ_strictAntiOn hδ le_rfl t1.le hl₁ hl₂
  have lim0 := tendsto_φ_zero_atTop (β₁ := β₁) (β₂ := β₂) hα₁.ne hα₂.ne' (by linarith)
  have limτ : Tendsto (φ α₁ β₁ α₂ β₂) (𝓝[<] τ) atBot :=
    (tendsto_φ_turning_point₁ t0 t1 hσ.ne tl (ℓ_pos_of_increasing hα₂ hβ₂ t0 t1).ne').mono_left
      (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  -- the solution `ν` of `φ = c` in the mixed set
  set m := τ / 2
  have hm : m ∈ Ioo (0 : ℝ) τ := ⟨by positivity, by simp only [m]; linarith⟩
  obtain ⟨ν, hν, hνc⟩ : ∃ ν ∈ Ioo (0 : ℝ) τ, φ α₁ β₁ α₂ β₂ ν = c := by
    rcases lt_trichotomy (φ α₁ β₁ α₂ β₂ m) c with h | h | h
    · obtain ⟨x, hx, hxc⟩ := exists_eq_of_tendsto_atTop_left hm.1
        (hcont.mono fun y hy => ⟨hy.1, hy.2.trans_lt hm.2⟩) lim0 h
      exact ⟨x, ⟨hx.1, hx.2.trans hm.2⟩, hxc⟩
    · exact ⟨m, hm, h⟩
    · obtain ⟨x, hx, hxc⟩ := exists_eq_of_tendsto_atBot_right hm.2
        (hcont.mono fun y hy => ⟨hm.1.trans_le hy.1, hy.2⟩) limτ h
      exact ⟨x, ⟨hm.1.trans hx.1, hx.2⟩, hxc⟩
  refine zerosGE_two_of_one_min hν.1 (hν.2.trans t1) (fun x hx0 hxν => ?_)
    (fun x hνx hx1 => ?_)
  · have hx : x ∈ Ioo (0 : ℝ) τ := ⟨hx0, hxν.trans hν.2⟩
    exact crit_neg_of_lt c hx0 (hx.2.trans t1) (hl₁ x hx) (hl₂ x hx) (hνc ▸ anti hx hν hxν)
  · rcases lt_or_ge x τ with hxτ | hxτ
    · have hx : x ∈ Ioo (0 : ℝ) τ := ⟨hν.1.trans hνx, hxτ⟩
      exact (crit_pos_iff c hx.1 hx1 (hl₁ x hx) (hl₂ x hx)).mpr (hνc ▸ anti hν hx hνx)
    · -- outside the mixed set both terms rise
      have hx0 : 0 < x := t0.trans_le hxτ
      simp only [crit]
      have := mul_nonneg (mul_nonneg zero_le_one (s_pos α₁ β₁ hx0 hx1).le) (hl₁' x hxτ)
      have := mul_pos (mul_pos (exp_pos c) (s_pos α₂ β₂ hx0 hx1))
        (ℓ_pos_of_increasing hα₂ hβ₂ hx0 hx1)
      linarith

/-- **Theorem A for row (c)** (valley plus increasing term): `max Z(f) = 2`. -/
theorem max_valley_increasing (hα₁ : α₁ < 0) (hβ₁ : β₁ < 0) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) :
    (∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧ ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2) ∧
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ → ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 2 := by
  obtain ⟨γ₁, γ₂, h1, h2, -, h⟩ := attain_valley_increasing hα₁ hβ₁ hα₂ hβ₂ 0
  exact ⟨⟨γ₁, γ₂, h1, h2, h⟩, fun γ₁ γ₂ h1 h2 =>
    zerosLE_valley_increasing hα₁ hβ₁ hα₂ hβ₂ h1 h2⟩

end SignChar
