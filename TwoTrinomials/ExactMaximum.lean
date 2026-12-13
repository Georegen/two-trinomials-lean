module

public import TwoTrinomials.Examples

@[expose] public section

/-!
# Towards the exact maximum (Theorem A) and Proposition 5(b)

Theorem A of the paper says that for nonzero exponents, if `ℓ₁` and `ℓ₂` have no common zero,
`max_{γ₁,γ₂>0} Z(f) = 1 + k + r`, where `k ≤ 2` is the number of intervals of the mixed set and `r`
the number of **sign changes** of the cubic `N` in the mixed set.  This file proves the upper
bound of Theorem A, the necessity part of Proposition 5(b), and building blocks for the
attainment part.

**Idea.** On an interval of the mixed set, `ℓ₁ ℓ₂ < 0`, so `φ' = N/(λ(1-λ) ℓ₁ ℓ₂)` has the sign
of `-N`.  Where `N` does not change sign, `φ` is monotone; two critical points of `f` there have
the same value of `φ` (Step 2), so `φ` would be constant between them and `N` would vanish on an
interval, hence everywhere.  So each piece without a sign change of `N` contains at most one
critical point, and `r` sign changes give at most `r + 1` critical points per interval.

* **Proposition 5(b), necessity** (`prop_five_b_necessity`): for a hump plus an increasing term,
  five zeros of `f` force `σ₂ > σ₁` and three distinct zeros of `N` in `(λ₁*, 1)`.
* **Theorem A, upper bound**: `N_eq_zero_of_crit_of_no_sign_change` (the key step),
  `crit_zerosInLE_one_of_no_sign_change` (no sign change: at most one critical point),
  `crit_zerosInLE_of_sign_changes` (`r` sign changes: at most `r + 1`), and
  `zerosLE_of_mixed_one_sign_changes`, `zerosLE_of_mixed_two_sign_changes`
  (`Z(f) ≤ 1 + k + r`).  "At most `r` sign changes in `(a,b)`" is expressed by cut points
  `a = t₀ < t₁ < ⋯ < t_{r+1} = b` such that `N ≥ 0` or `N ≤ 0` on each piece `(tᵢ, tᵢ₊₁)`.
  `exists_N_ne_zero`: `N` is not the zero polynomial if the mixed set is not empty.
* **Building blocks for attainment**: `crit_eq_exp_sub`, the identity
  `λ(1-λ) F_c' = s₂ ℓ₂ (e^c - e^φ)` on the mixed set, with `F_c = s₁ + e^c s₂`
  (`crit 1 (e^c)` in Lean, and `crit_eq_mul` reduces to `γ₁ = 1`), so `F_c' > 0` iff `φ < c`
  where `ℓ₁ < 0 < ℓ₂` (`crit_pos_iff`); the limits of `φ`:
  `-∞` at a turning point of term 1 and `+∞` at one of term 2
  (`tendsto_φ_turning_point₁`, `tendsto_φ_turning_point₂`), at `0` and `1`
  (`tendsto_φ_zero_atBot`, `_atTop`, `tendsto_φ_one_atBot`, `_atTop`), and
  `tendsto_φ_hump_increasing`: `φ → -∞` at both ends of `(λ₁*, 1)` for a hump plus an
  increasing term.

The tools for the attainment part of Theorem A, and its first cases, are in
`TwoTrinomials/Attainment.lean`; the attainment in all rows and the sufficiency part of
Proposition 5(b) are in `TwoTrinomials/Shapes.lean`.
-/

open Real Set Filter Topology

namespace SignChar

variable {α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ}

/-! ## Proposition 5(b), necessity -/

/-- Five zeros of `f` give four critical points `y₀ < y₁ < y₂ < y₃` in `(0,1)`. -/
theorem four_crit_of_zerosGE_five (h : ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5) :
    ∃ y : Fin 4 → ℝ, StrictMono y ∧ ∀ i, 0 < y i ∧ y i < 1 ∧ crit α₁ β₁ α₂ β₂ γ₁ γ₂ (y i) = 0 := by
  obtain ⟨t, ht, hz⟩ := h
  set e := t.orderEmbOfFin ht
  have he : StrictMono e := e.strictMono
  have hze : ∀ i, 0 < e i ∧ e i < 1 ∧ f α₁ β₁ α₂ β₂ γ₁ γ₂ (e i) = 0 := fun i =>
    hz _ (Finset.orderEmbOfFin_mem t ht i)
  have key : ∀ i : Fin 4, ∃ y, e i.castSucc < y ∧ y < e i.succ ∧
      crit α₁ β₁ α₂ β₂ γ₁ γ₂ y = 0 := fun i =>
    exists_crit (hze i.castSucc).1 (he Fin.castSucc_lt_succ) (hze i.succ).2.1
      (hze i.castSucc).2.2 (hze i.succ).2.2
  choose y hy1 hy2 hy3 using key
  have hmono : StrictMono y := by
    intro i j hij
    have : e i.succ ≤ e j.castSucc := he.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    exact (hy2 i).trans_le (this.trans (hy1 j).le)
  exact ⟨y, hmono, fun i => ⟨(hze i.castSucc).1.trans (hy1 i), (hy2 i).trans (hze i.succ).2.1,
    hy3 i⟩⟩

/-- **Proposition 5(b), necessity.** For a hump plus an increasing term, if `f` has five zeros
in `(0,1)`, then `σ₂ > σ₁` and the cubic `N` has three distinct zeros in the mixed set
`(λ₁*, 1)`, `λ₁* = α₁/(α₁+β₁)`. -/
theorem prop_five_b_necessity (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (h : ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5) :
    α₁ + β₁ < α₂ + β₂ ∧ ∃ w₁ w₂ w₃, α₁ / (α₁ + β₁) < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 1 ∧
      N α₁ β₁ α₂ β₂ w₁ = 0 ∧ N α₁ β₁ α₂ β₂ w₂ = 0 ∧ N α₁ β₁ α₂ β₂ w₃ = 0 := by
  refine ⟨?_, ?_⟩
  · by_contra hσ
    have h3 := (zerosLE_hump_increasing_three hα₁ hβ₁ hα₂ hβ₂ hγ₁ hγ₂ (not_lt.mp hσ)).mono
      (show 3 ≤ 4 by norm_num)
    exact not_zerosLE_of_zerosGE h h3
  have h₂ : IncreasingW α₂ β₂ := IncreasingW.of_strict ⟨hα₂, hβ₂⟩
  obtain ⟨y, hy, hz⟩ := four_crit_of_zerosGE_five h
  have h01 : y 0 < y 1 := hy (by decide)
  have h12 : y 1 < y 2 := hy (by decide)
  have h23 : y 2 < y 3 := hy (by decide)
  obtain ⟨p0, q0, c0⟩ := hz 0
  obtain ⟨p1, q1, c1⟩ := hz 1
  obtain ⟨p2, q2, c2⟩ := hz 2
  obtain ⟨p3, q3, c3⟩ := hz 3
  obtain ⟨s0, lt0⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p0 q0 c0
  obtain ⟨s1, -⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p1 q1 c1
  obtain ⟨s2, -⟩ := crit_after_peakW hα₁ hβ₁ h₂ hγ₁ hγ₂ p2 q2 c2
  have L0 := ℓ_ne_afterW hα₁ hβ₁ h₂ p0 q1 s0
  have L1 := ℓ_ne_afterW hα₁ hβ₁ h₂ p1 q2 s1
  have L2 := ℓ_ne_afterW hα₁ hβ₁ h₂ p2 q3 s2
  obtain ⟨w₁, a1, b1, z1⟩ := exists_N_zero hγ₁ hγ₂ p0 h01 q1 L0.1 L0.2 c0 c1
  obtain ⟨w₂, a2, b2, z2⟩ := exists_N_zero hγ₁ hγ₂ p1 h12 q2 L1.1 L1.2 c1 c2
  obtain ⟨w₃, a3, b3, z3⟩ := exists_N_zero hγ₁ hγ₂ p2 h23 q3 L2.1 L2.2 c2 c3
  exact ⟨w₁, w₂, w₃, lt0.trans a1, b1.trans a2, b2.trans a3, b3.trans q3, z1, z2, z3⟩

/-! ## The upper bound of Theorem A: sign changes instead of zeros -/

/-- A cubic `N` with four distinct zeros vanishes everywhere. -/
theorem N_eq_zero_of_four_zeros {w₁ w₂ w₃ w₄ : ℝ} (h12 : w₁ < w₂) (h23 : w₂ < w₃) (h34 : w₃ < w₄)
    (z1 : N α₁ β₁ α₂ β₂ w₁ = 0) (z2 : N α₁ β₁ α₂ β₂ w₂ = 0) (z3 : N α₁ β₁ α₂ β₂ w₃ = 0)
    (z4 : N α₁ β₁ α₂ β₂ w₄ = 0) (x : ℝ) : N α₁ β₁ α₂ β₂ x = 0 := by
  rw [N_cubic] at z1 z2 z3 z4 ⊢
  have fac := cubic_eq_of_three_zeros h12 h23 z1 z2 z3
  rw [fac] at z4 ⊢
  have hp : 0 < (w₄ - w₁) * (w₄ - w₂) * (w₄ - w₃) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have : N₃ α₁ β₁ α₂ β₂ * ((w₄ - w₁) * (w₄ - w₂) * (w₄ - w₃)) = 0 := by linear_combination z4
  rw [(mul_eq_zero.mp this).resolve_right hp.ne']
  ring

/-- A cubic `N` that vanishes on an open interval vanishes everywhere. -/
theorem N_eq_zero_of_Ioo {u v : ℝ} (huv : u < v) (h : ∀ z ∈ Ioo u v, N α₁ β₁ α₂ β₂ z = 0)
    (x : ℝ) : N α₁ β₁ α₂ β₂ x = 0 := by
  have d : 0 < (v - u) / 5 := div_pos (by linarith) (by norm_num)
  have m : ∀ k : ℝ, 0 < k → k < 5 → u + k * ((v - u) / 5) ∈ Ioo u v := fun k hk hk5 =>
    ⟨by nlinarith, by nlinarith⟩
  exact N_eq_zero_of_four_zeros (w₁ := u + 1 * ((v - u) / 5)) (w₂ := u + 2 * ((v - u) / 5))
    (w₃ := u + 3 * ((v - u) / 5)) (w₄ := u + 4 * ((v - u) / 5)) (by nlinarith) (by nlinarith)
    (by nlinarith) (h _ (m 1 (by norm_num) (by norm_num))) (h _ (m 2 (by norm_num) (by norm_num)))
    (h _ (m 3 (by norm_num) (by norm_num))) (h _ (m 4 (by norm_num) (by norm_num))) x

/-- **No sign change, two critical points.** If `u < v` are critical points of `f` in the mixed
set (`ℓ₁ ℓ₂ < 0` on `[u,v]`) and `N` does not change sign on `(u,v)`, then `N` is the zero
polynomial.  Indeed `φ'` has the sign of `-N` there, so `φ` is monotone on `[u,v]`; since
`φ(u) = φ(v)`, `φ` is constant on `[u,v]`, so `φ' = 0` and hence `N = 0` on `(u,v)`. -/
theorem N_eq_zero_of_crit_of_no_sign_change (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {u v : ℝ}
    (h0 : 0 < u) (huv : u < v) (h1 : v < 1)
    (hmix : ∀ x ∈ Icc u v, ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0)
    (hN : (∀ x ∈ Ioo u v, 0 ≤ N α₁ β₁ α₂ β₂ x) ∨ (∀ x ∈ Ioo u v, N α₁ β₁ α₂ β₂ x ≤ 0))
    (cu : crit α₁ β₁ α₂ β₂ γ₁ γ₂ u = 0) (cv : crit α₁ β₁ α₂ β₂ γ₁ γ₂ v = 0) (x : ℝ) :
    N α₁ β₁ α₂ β₂ x = 0 := by
  have hne : ∀ x ∈ Icc u v, ℓ α₁ β₁ x ≠ 0 ∧ ℓ α₂ β₂ x ≠ 0 := fun x hx => by
    have := hmix x hx
    exact ⟨fun h => by simp [h] at this, fun h => by simp [h] at this⟩
  have hu : u ∈ Icc u v := left_mem_Icc.mpr huv.le
  have hv : v ∈ Icc u v := right_mem_Icc.mpr huv.le
  have eu := φ_eq_of_crit hγ₁ hγ₂ h0 (huv.trans h1) cu (hne u hu).1 (hne u hu).2
  have ev := φ_eq_of_crit hγ₁ hγ₂ (h0.trans huv) h1 cv (hne v hv).1 (hne v hv).2
  have heq : φ α₁ β₁ α₂ β₂ u = φ α₁ β₁ α₂ β₂ v := eu.trans ev.symm
  have hd : ∀ x ∈ Icc u v, HasDerivAt (φ α₁ β₁ α₂ β₂) (φ' α₁ β₁ α₂ β₂ x) x := fun x hx =>
    hasDerivAt_φ (h0.trans_le hx.1) (hx.2.trans_lt h1) (hne x hx).1 (hne x hx).2
  have hcont : ContinuousOn (φ α₁ β₁ α₂ β₂) (Icc u v) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  have hd' : ∀ x ∈ interior (Icc u v), HasDerivWithinAt (φ α₁ β₁ α₂ β₂) (φ' α₁ β₁ α₂ β₂ x)
      (interior (Icc u v)) x := fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
  have hden : ∀ z ∈ Ioo u v, z * (1 - z) * (ℓ α₁ β₁ z * ℓ α₂ β₂ z) < 0 := fun z hz =>
    mul_neg_of_pos_of_neg (mul_pos (h0.trans hz.1) (sub_pos.mpr (hz.2.trans h1)))
      (hmix z (Ioo_subset_Icc_self hz))
  have hφ'N : ∀ z ∈ Ioo u v, φ' α₁ β₁ α₂ β₂ z
      = N α₁ β₁ α₂ β₂ z / (z * (1 - z) * (ℓ α₁ β₁ z * ℓ α₂ β₂ z)) := fun z hz =>
    φ'_eq_N (h0.trans hz.1) (hz.2.trans h1) (hne z (Ioo_subset_Icc_self hz)).1
      (hne z (Ioo_subset_Icc_self hz)).2
  have hconst : ∀ z ∈ Ioo u v, φ α₁ β₁ α₂ β₂ z = φ α₁ β₁ α₂ β₂ u := by
    intro z hz
    have hzI : z ∈ Icc u v := Ioo_subset_Icc_self hz
    rcases hN with hN | hN
    · have anti : AntitoneOn (φ α₁ β₁ α₂ β₂) (Icc u v) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u v) hcont hd' (fun y hy => by
          rw [interior_Icc] at hy
          rw [hφ'N y hy]
          exact div_nonpos_of_nonneg_of_nonpos (hN y hy) (hden y hy).le)
      have := anti hu hzI hz.1.le
      have := anti hzI hv hz.2.le
      linarith
    · have mono : MonotoneOn (φ α₁ β₁ α₂ β₂) (Icc u v) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v) hcont hd' (fun y hy => by
          rw [interior_Icc] at hy
          rw [hφ'N y hy]
          exact div_nonneg_of_nonpos (hN y hy) (hden y hy).le)
      have := mono hu hzI hz.1.le
      have := mono hzI hv hz.2.le
      linarith
  refine N_eq_zero_of_Ioo huv (fun z hz => ?_) x
  have hloc : (fun _ => φ α₁ β₁ α₂ β₂ u) =ᶠ[𝓝 z] φ α₁ β₁ α₂ β₂ := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy using (hconst y hy).symm
  have h0' : HasDerivAt (φ α₁ β₁ α₂ β₂) 0 z :=
    (hasDerivAt_const z (φ α₁ β₁ α₂ β₂ u)).congr_of_eventuallyEq hloc.symm
  have hz0 := (hd z (Ioo_subset_Icc_self hz)).unique h0'
  rw [hφ'N z hz] at hz0
  exact (div_eq_zero_iff.mp hz0).resolve_right (hden z hz).ne

/-- **Sign-change rule, one piece.** Let `(a,b) ⊆ (0,1)` be an interval of the mixed set and
let `N` not be the zero polynomial.  If `N` does not change sign on `(p,q)`, then `f'` has at
most one zero in `[p,q] ∩ (a,b)`. -/
theorem no_two_crit_of_no_sign_change (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hmix : ∀ x, a < x → x < b → ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0)
    (hNz : ∃ x, N α₁ β₁ α₂ β₂ x ≠ 0) {p q : ℝ}
    (hN : (∀ x ∈ Ioo p q, 0 ≤ N α₁ β₁ α₂ β₂ x) ∨ (∀ x ∈ Ioo p q, N α₁ β₁ α₂ β₂ x ≤ 0))
    {u v : ℝ} (hau : a < u) (huv : u < v) (hvb : v < b) (hpu : p ≤ u) (hvq : v ≤ q)
    (cu : crit α₁ β₁ α₂ β₂ γ₁ γ₂ u = 0) (cv : crit α₁ β₁ α₂ β₂ γ₁ γ₂ v = 0) : False := by
  obtain ⟨x, hx⟩ := hNz
  have hsub : Ioo u v ⊆ Ioo p q := Ioo_subset_Ioo hpu hvq
  refine hx (N_eq_zero_of_crit_of_no_sign_change hγ₁ hγ₂ (ha.trans_lt hau) huv
    (hvb.trans_le hb) (fun y hy => hmix y (hau.trans_le hy.1) (hy.2.trans_lt hvb)) ?_ cu cv x)
  rcases hN with hN | hN
  · exact Or.inl fun y hy => hN y (hsub hy)
  · exact Or.inr fun y hy => hN y (hsub hy)

/-- **Sign-change rule.** On an interval `(a,b)` of the mixed set on which `N` does not change
sign (and `N` is not the zero polynomial), `f'` has at most one zero. -/
theorem crit_zerosInLE_one_of_no_sign_change (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hmix : ∀ x, a < x → x < b → ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0)
    (hNz : ∃ x, N α₁ β₁ α₂ β₂ x ≠ 0)
    (hN : (∀ x ∈ Ioo a b, 0 ≤ N α₁ β₁ α₂ β₂ x) ∨ (∀ x ∈ Ioo a b, N α₁ β₁ α₂ β₂ x ≤ 0)) :
    ZerosInLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) a b 1 := by
  apply zerosInLE_of_no_chain
  intro e he hz
  exact no_two_crit_of_no_sign_change hγ₁ hγ₂ ha hb hmix hNz hN (hz 0).1 (he (by decide))
    (hz 1).2.1 (hz 0).1.le (hz 1).2.1.le (hz 0).2.2 (hz 1).2.2

/-- A point of `(t 0, t (r+1))` lies in one of the closed pieces `[t i, t (i+1)]`. -/
theorem exists_piece {r : ℕ} (t : Fin (r + 2) → ℝ) {x : ℝ} (h0 : t 0 < x)
    (h1 : x < t (Fin.last (r + 1))) : ∃ i : Fin (r + 1), t i.castSucc ≤ x ∧ x ≤ t i.succ := by
  classical
  let S := Finset.univ.filter (fun j : Fin (r + 2) => t j ≤ x)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0.le⟩⟩
  have hjS := Finset.max'_mem S hS
  have hj : S.max' hS ≠ Fin.last (r + 1) := by
    intro h
    have := (Finset.mem_filter.mp hjS).2
    rw [h] at this
    linarith
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hj
  refine ⟨i, hi ▸ (Finset.mem_filter.mp hjS).2, ?_⟩
  by_contra hc
  have hmem : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hc).le⟩
  have := Finset.le_max' S i.succ hmem
  rw [← hi] at this
  exact absurd this (not_le.mpr Fin.castSucc_lt_succ)

/-- **The upper bound of Theorem A on one interval of the mixed set.** If `N` (not the zero
polynomial) has at most `r` sign changes in `(a,b)`, in the sense that `(a,b)` is cut by points
`a = t₀ < t₁ < ⋯ < t_{r+1} = b` into pieces on each of which `N` does not change sign, then
`f'` has at most `r + 1` zeros in `(a,b)`.  This refines `crit_zerosInLE`, where `r` counts
zeros. -/
theorem crit_zerosInLE_of_sign_changes (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hmix : ∀ x, a < x → x < b → ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0)
    (hNz : ∃ x, N α₁ β₁ α₂ β₂ x ≠ 0) {r : ℕ} (t : Fin (r + 2) → ℝ) (ht0 : t 0 = a)
    (ht1 : t (Fin.last (r + 1)) = b)
    (hN : ∀ i : Fin (r + 1), (∀ x ∈ Ioo (t i.castSucc) (t i.succ), 0 ≤ N α₁ β₁ α₂ β₂ x) ∨
      (∀ x ∈ Ioo (t i.castSucc) (t i.succ), N α₁ β₁ α₂ β₂ x ≤ 0)) :
    ZerosInLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) a b (r + 1) := by
  classical
  intro s hs
  have hp : ∀ x, ∃ i : Fin (r + 1), a < x → x < b → t i.castSucc ≤ x ∧ x ≤ t i.succ := by
    intro x
    by_cases h : a < x ∧ x < b
    · obtain ⟨i, hi⟩ := exists_piece t (ht0 ▸ h.1) (ht1 ▸ h.2)
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose g hg using hp
  have hinj : Set.InjOn g s := by
    have key : ∀ x ∈ s, ∀ y ∈ s, x < y → g x = g y → False := by
      intro x hx y hy hxy hgxy
      obtain ⟨ax, xb, cx⟩ := hs x hx
      obtain ⟨ay, yb, cy⟩ := hs y hy
      obtain ⟨px, -⟩ := hg x ax xb
      obtain ⟨-, qy⟩ := hg y ay yb
      rw [← hgxy] at qy
      exact no_two_crit_of_no_sign_change hγ₁ hγ₂ ha hb hmix hNz (hN (g x)) ax hxy yb px qy cx cy
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact (key x hx y hy h hxy).elim
    · exact h
    · exact (key y hy x hx h hxy.symm).elim
  calc s.card = (s.image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = r + 1 := Finset.card_fin _

/-- For nonzero exponents, `N` is the zero polynomial only if the two terms have the same
exponents, and then the mixed set is empty.  So `N` is not the zero polynomial if the mixed set
is not empty (first step of the proof of Theorem A). -/
theorem exists_N_ne_zero (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) {y : ℝ}
    (hy : ℓ α₁ β₁ y * ℓ α₂ β₂ y < 0) : ∃ x, N α₁ β₁ α₂ β₂ x ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 := hc 0
  have h1 := hc 1
  rw [N_zero] at h0
  rw [N_one] at h1
  have ea : α₁ = α₂ := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (mul_ne_zero hα₁ hα₂)
    · linarith
  have eb : β₁ = β₂ := by
    have h1' : β₁ * β₂ * (β₁ - β₂) = 0 := by linarith
    rcases mul_eq_zero.mp h1' with h | h
    · exact absurd h (mul_ne_zero hβ₁ hβ₂)
    · linarith
  subst ea eb
  nlinarith [mul_self_nonneg (ℓ α₁ β₁ y)]

/-- From critical points on one interval of the mixed set to zeros of `f`. -/
theorem zerosLE_of_mixed_one_crit (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {a b : ℝ}
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0))
    (hmix : ∀ x, 0 < x → x < 1 → (ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0 ↔ a < x ∧ x < b)) {m : ℕ}
    (hc : ZerosInLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) a b m) : ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (m + 1) := by
  have : ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) m := fun t ht => hc t (fun x hx => by
    obtain ⟨h0, h1, hz⟩ := ht x hx
    exact ⟨((hmix x h0 h1).mp (mixed_of_crit hγ₁ hγ₂ h0 h1 hz (hcom x h0 h1))).1,
      ((hmix x h0 h1).mp (mixed_of_crit hγ₁ hγ₂ h0 h1 hz (hcom x h0 h1))).2, hz⟩)
  exact this.f_of_crit

/-- From critical points on two intervals of the mixed set to zeros of `f`. -/
theorem zerosLE_of_mixed_two_crit (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {a₁ b₁ a₂ b₂ : ℝ}
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0))
    (hmix : ∀ x, 0 < x → x < 1 →
      (ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0 ↔ (a₁ < x ∧ x < b₁) ∨ (a₂ < x ∧ x < b₂))) {m₁ m₂ : ℕ}
    (hc₁ : ZerosInLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) a₁ b₁ m₁)
    (hc₂ : ZerosInLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) a₂ b₂ m₂) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (m₁ + m₂ + 1) := by
  have hcrit : ZerosLE (crit α₁ β₁ α₂ β₂ γ₁ γ₂) (m₁ + m₂) := by
    classical
    intro t ht
    have hin : ∀ x ∈ t, (a₁ < x ∧ x < b₁) ∨ (a₂ < x ∧ x < b₂) := fun x hx => by
      obtain ⟨h0, h1, hz⟩ := ht x hx
      exact (hmix x h0 h1).mp (mixed_of_crit hγ₁ hγ₂ h0 h1 hz (hcom x h0 h1))
    let t₁ := t.filter (fun x => a₁ < x ∧ x < b₁)
    let t₂ := t.filter (fun x => a₂ < x ∧ x < b₂)
    have hsub : t ⊆ t₁ ∪ t₂ := fun x hx => by
      rcases hin x hx with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    have e₁ : t₁.card ≤ m₁ := hc₁ t₁ fun x hx => by
      obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
      exact ⟨h.1, h.2, (ht x hx).2.2⟩
    have e₂ : t₂.card ≤ m₂ := hc₂ t₂ fun x hx => by
      obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
      exact ⟨h.1, h.2, (ht x hx).2.2⟩
    calc t.card ≤ (t₁ ∪ t₂).card := Finset.card_le_card hsub
      _ ≤ t₁.card + t₂.card := Finset.card_union_le _ _
      _ ≤ m₁ + m₂ := add_le_add e₁ e₂
  exact hcrit.f_of_crit

/-- **Theorem A, upper bound, mixed set one interval `(a,b)`**: if `N` has at most `r` sign
changes in `(a,b)` (cut points `a = t₀ < ⋯ < t_{r+1} = b`, no sign change on each piece), then
`Z(f) ≤ 1 + 1 + r`.  All four exponents are nonzero, as in the paper. -/
theorem zerosLE_of_mixed_one_sign_changes (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hβ₂ : β₂ ≠ 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1)
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0))
    (hmix : ∀ x, 0 < x → x < 1 → (ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0 ↔ a < x ∧ x < b)) {r : ℕ}
    (t : Fin (r + 2) → ℝ) (ht0 : t 0 = a) (ht1 : t (Fin.last (r + 1)) = b)
    (hN : ∀ i : Fin (r + 1), (∀ x ∈ Ioo (t i.castSucc) (t i.succ), 0 ≤ N α₁ β₁ α₂ β₂ x) ∨
      (∀ x ∈ Ioo (t i.castSucc) (t i.succ), N α₁ β₁ α₂ β₂ x ≤ 0)) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (1 + 1 + r) := by
  have hm : ∀ x, a < x → x < b → ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0 := fun x h1 h2 =>
    (hmix x (ha.trans_lt h1) (h2.trans_le hb)).mpr ⟨h1, h2⟩
  have hNz := exists_N_ne_zero hα₁ hβ₁ hα₂ hβ₂ (hm ((a + b) / 2) (by linarith) (by linarith))
  have := zerosLE_of_mixed_one_crit hγ₁ hγ₂ hcom hmix
    (crit_zerosInLE_of_sign_changes hγ₁ hγ₂ ha hb hm hNz t ht0 ht1 hN)
  rwa [show r + 1 + 1 = 1 + 1 + r by ring] at this

/-- **Theorem A, upper bound, mixed set two intervals**: with `r₁`, `r₂` sign changes of `N` in
the two intervals, `Z(f) ≤ 1 + 2 + (r₁ + r₂)`. -/
theorem zerosLE_of_mixed_two_sign_changes (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hβ₂ : β₂ ≠ 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁)
    (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1) (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ 1)
    (hcom : ∀ x, 0 < x → x < 1 → ¬ (ℓ α₁ β₁ x = 0 ∧ ℓ α₂ β₂ x = 0))
    (hmix : ∀ x, 0 < x → x < 1 →
      (ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0 ↔ (a₁ < x ∧ x < b₁) ∨ (a₂ < x ∧ x < b₂))) {r₁ r₂ : ℕ}
    (t₁ : Fin (r₁ + 2) → ℝ) (ht₁0 : t₁ 0 = a₁) (ht₁1 : t₁ (Fin.last (r₁ + 1)) = b₁)
    (hN₁ : ∀ i : Fin (r₁ + 1), (∀ x ∈ Ioo (t₁ i.castSucc) (t₁ i.succ), 0 ≤ N α₁ β₁ α₂ β₂ x) ∨
      (∀ x ∈ Ioo (t₁ i.castSucc) (t₁ i.succ), N α₁ β₁ α₂ β₂ x ≤ 0))
    (t₂ : Fin (r₂ + 2) → ℝ) (ht₂0 : t₂ 0 = a₂) (ht₂1 : t₂ (Fin.last (r₂ + 1)) = b₂)
    (hN₂ : ∀ i : Fin (r₂ + 1), (∀ x ∈ Ioo (t₂ i.castSucc) (t₂ i.succ), 0 ≤ N α₁ β₁ α₂ β₂ x) ∨
      (∀ x ∈ Ioo (t₂ i.castSucc) (t₂ i.succ), N α₁ β₁ α₂ β₂ x ≤ 0)) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) (1 + 2 + (r₁ + r₂)) := by
  have hm₁ : ∀ x, a₁ < x → x < b₁ → ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0 := fun x h1 h2 =>
    (hmix x (ha₁.trans_lt h1) (h2.trans_le hb₁)).mpr (Or.inl ⟨h1, h2⟩)
  have hm₂ : ∀ x, a₂ < x → x < b₂ → ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0 := fun x h1 h2 =>
    (hmix x (ha₂.trans_lt h1) (h2.trans_le hb₂)).mpr (Or.inr ⟨h1, h2⟩)
  have hNz := exists_N_ne_zero hα₁ hβ₁ hα₂ hβ₂ (hm₁ ((a₁ + b₁) / 2) (by linarith) (by linarith))
  have := zerosLE_of_mixed_two_crit hγ₁ hγ₂ hcom hmix
    (crit_zerosInLE_of_sign_changes hγ₁ hγ₂ ha₁ hb₁ hm₁ hNz t₁ ht₁0 ht₁1 hN₁)
    (crit_zerosInLE_of_sign_changes hγ₁ hγ₂ ha₂ hb₂ hm₂ hNz t₂ ht₂0 ht₂1 hN₂)
  rwa [show r₁ + 1 + (r₂ + 1) + 1 = 1 + 2 + (r₁ + r₂) by ring] at this

/-! ## Building blocks for attainment: `F_c` and the limits of `φ` -/

/-- `f = γ₁ F_c - 1` with `F_c = s₁ + e^c s₂` and `e^c = γ₂/γ₁`: only the ratio of the
coefficients matters for the critical points, `crit γ₁ γ₂ = γ₁ · crit 1 (γ₂/γ₁)`. -/
theorem crit_eq_mul (hγ₁ : 0 < γ₁) (x : ℝ) :
    crit α₁ β₁ α₂ β₂ γ₁ γ₂ x = γ₁ * crit α₁ β₁ α₂ β₂ 1 (γ₂ / γ₁) x := by
  simp only [crit]; field_simp

/-- `e^φ = s₁ |ℓ₁| / (s₂ |ℓ₂|)` on `(0,1)` where `ℓ₁ ℓ₂ ≠ 0`. -/
theorem exp_φ {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hl₁ : ℓ α₁ β₁ x ≠ 0) (hl₂ : ℓ α₂ β₂ x ≠ 0) :
    exp (φ α₁ β₁ α₂ β₂ x) = s α₁ β₁ x * |ℓ α₁ β₁ x| / (s α₂ β₂ x * |ℓ α₂ β₂ x|) := by
  have e : φ α₁ β₁ α₂ β₂ x = log (s α₁ β₁ x) - log (s α₂ β₂ x) + log (ℓ α₁ β₁ x)
      - log (ℓ α₂ β₂ x) := by
    rw [log_s α₁ β₁ h0 h1, log_s α₂ β₂ h0 h1]; simp only [φ]; ring
  rw [e, exp_sub, exp_add, exp_sub, exp_log (s_pos α₁ β₁ h0 h1), exp_log (s_pos α₂ β₂ h0 h1),
    exp_log_eq_abs hl₁, exp_log_eq_abs hl₂]
  have := s_pos α₂ β₂ h0 h1
  have := abs_pos.mpr hl₂
  field_simp

/-- **The identity `λ(1-λ) F_c' = s₂ ℓ₂ (e^c - e^φ)` on the mixed set** (proofs of
Proposition 5(b) and Theorem A).  Here `crit 1 (e^c) = λ(1-λ) F_c'` with `F_c = s₁ + e^c s₂`
(`hasDerivAt_f`).  So on an interval of the mixed set where `ℓ₂ > 0`, `F_c' > 0` exactly where
`φ < c`, and the critical points of `F_c` are the solutions of `φ = c`. -/
theorem crit_eq_exp_sub (c : ℝ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hmix : ℓ α₁ β₁ x * ℓ α₂ β₂ x < 0) :
    crit α₁ β₁ α₂ β₂ 1 (exp c) x
      = s α₂ β₂ x * ℓ α₂ β₂ x * (exp c - exp (φ α₁ β₁ α₂ β₂ x)) := by
  have hl₁ : ℓ α₁ β₁ x ≠ 0 := fun h => by simp [h] at hmix
  have hl₂ : ℓ α₂ β₂ x ≠ 0 := fun h => by simp [h] at hmix
  rw [exp_φ h0 h1 hl₁ hl₂]
  have hs := (s_pos α₂ β₂ h0 h1).ne'
  simp only [crit]
  rcases lt_or_gt_of_ne hl₁ with h | h
  · have h' : 0 < ℓ α₂ β₂ x := by
      by_contra hc; nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le (not_lt.mp hc)]
    rw [abs_of_neg h, abs_of_pos h']
    field_simp
    ring
  · have h' : ℓ α₂ β₂ x < 0 := by
      by_contra hc; nlinarith [mul_nonneg h.le (not_lt.mp hc)]
    rw [abs_of_pos h, abs_of_neg h']
    field_simp
    ring

/-- On the part of the mixed set where `ℓ₁ < 0 < ℓ₂`, `F_c` rises exactly where `φ < c`:
`crit 1 (e^c) > 0 ↔ φ < c`. -/
theorem crit_pos_iff (c : ℝ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hl₁ : ℓ α₁ β₁ x < 0)
    (hl₂ : 0 < ℓ α₂ β₂ x) : 0 < crit α₁ β₁ α₂ β₂ 1 (exp c) x ↔ φ α₁ β₁ α₂ β₂ x < c := by
  rw [crit_eq_exp_sub c h0 h1 (mul_neg_of_neg_of_pos hl₁ hl₂)]
  have hp : 0 < s α₂ β₂ x * ℓ α₂ β₂ x := mul_pos (s_pos α₂ β₂ h0 h1) hl₂
  rw [mul_pos_iff_of_pos_left hp, sub_pos, exp_lt_exp]

theorem continuousAt_log_ℓ {α β x : ℝ} (h : ℓ α β x ≠ 0) :
    ContinuousAt (fun y => log (ℓ α β y)) x := by
  have : Continuous (ℓ α β) := by unfold ℓ; fun_prop
  exact this.continuousAt.log h

/-- `ℓ` tends to `0` from either side at its zero, if it is not constant. -/
theorem tendsto_ℓ_nhdsNE {α β τ : ℝ} (hσ : α + β ≠ 0) (hτ : ℓ α β τ = 0) :
    Tendsto (ℓ α β) (𝓝[≠] τ) (𝓝[≠] 0) := by
  have hc : Continuous (ℓ α β) := by unfold ℓ; fun_prop
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := hc.continuousAt (x := τ)
    rw [ContinuousAt, hτ] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have e := ℓ_sub α β x τ
    rw [hτ, sub_zero] at e
    rw [Set.mem_compl_singleton_iff, e]
    exact mul_ne_zero hσ (sub_ne_zero.mpr (Ne.symm hx))

/-- **`φ → -∞` at a turning point of term 1** (where `ℓ₁ = 0` and `ℓ₂ ≠ 0`). -/
theorem tendsto_φ_turning_point₁ {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (hσ : α₁ + β₁ ≠ 0)
    (hτ : ℓ α₁ β₁ τ = 0) (hl₂ : ℓ α₂ β₂ τ ≠ 0) :
    Tendsto (φ α₁ β₁ α₂ β₂) (𝓝[≠] τ) atBot := by
  have hA : ContinuousAt (fun x => (α₁ - α₂) * log x + (β₁ - β₂) * log (1 - x)
      - log (ℓ α₂ β₂ x)) τ := by
    have c1 : ContinuousAt log τ := continuousAt_log h0.ne'
    have c2 : ContinuousAt (fun x => log (1 - x)) τ :=
      (continuousAt_const.sub continuousAt_id).log (sub_pos.mpr h1).ne'
    exact ((c1.const_mul _).add (c2.const_mul _)).sub (continuousAt_log_ℓ hl₂)
  have hlog : Tendsto (fun x => log (ℓ α₁ β₁ x)) (𝓝[≠] τ) atBot :=
    tendsto_log_nhdsNE_zero.comp (tendsto_ℓ_nhdsNE hσ hτ)
  have := hlog.atBot_add (hA.tendsto.mono_left nhdsWithin_le_nhds)
  refine this.congr fun x => ?_
  simp only [φ]; ring

/-- **`φ → +∞` at a turning point of term 2** (where `ℓ₂ = 0` and `ℓ₁ ≠ 0`). -/
theorem tendsto_φ_turning_point₂ {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (hσ : α₂ + β₂ ≠ 0)
    (hτ : ℓ α₂ β₂ τ = 0) (hl₁ : ℓ α₁ β₁ τ ≠ 0) :
    Tendsto (φ α₁ β₁ α₂ β₂) (𝓝[≠] τ) atTop := by
  have hA : ContinuousAt (fun x => (α₁ - α₂) * log x + (β₁ - β₂) * log (1 - x)
      + log (ℓ α₁ β₁ x)) τ := by
    have c1 : ContinuousAt log τ := continuousAt_log h0.ne'
    have c2 : ContinuousAt (fun x => log (1 - x)) τ :=
      (continuousAt_const.sub continuousAt_id).log (sub_pos.mpr h1).ne'
    exact ((c1.const_mul _).add (c2.const_mul _)).add (continuousAt_log_ℓ hl₁)
  have hlog : Tendsto (fun x => -log (ℓ α₂ β₂ x)) (𝓝[≠] τ) atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsNE_zero.comp (tendsto_ℓ_nhdsNE hσ hτ))
  have := hlog.atTop_add (hA.tendsto.mono_left nhdsWithin_le_nhds)
  refine this.congr fun x => ?_
  simp only [φ]; ring

/-- The part of `φ` without `log λ` is continuous at `0` if `α₁, α₂ ≠ 0`. -/
theorem continuousAt_φ_rest_zero (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    ContinuousAt (fun x => (β₁ - β₂) * log (1 - x) + log (ℓ α₁ β₁ x) - log (ℓ α₂ β₂ x)) 0 := by
  have c2 : ContinuousAt (fun x => log (1 - x)) 0 :=
    (continuousAt_const.sub continuousAt_id).log (by norm_num)
  have l1 : ℓ α₁ β₁ 0 ≠ 0 := by simp [ℓ, hα₁]
  have l2 : ℓ α₂ β₂ 0 ≠ 0 := by simp [ℓ, hα₂]
  exact ((c2.const_mul _).add (continuousAt_log_ℓ l1)).sub (continuousAt_log_ℓ l2)

/-- The part of `φ` without `log (1-λ)` is continuous at `1` if `β₁, β₂ ≠ 0`. -/
theorem continuousAt_φ_rest_one (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    ContinuousAt (fun x => (α₁ - α₂) * log x + log (ℓ α₁ β₁ x) - log (ℓ α₂ β₂ x)) 1 := by
  have c1 : ContinuousAt log 1 := continuousAt_log one_ne_zero
  have l1 : ℓ α₁ β₁ 1 ≠ 0 := by simp [ℓ, hβ₁]
  have l2 : ℓ α₂ β₂ 1 ≠ 0 := by simp [ℓ, hβ₂]
  exact ((c1.const_mul _).add (continuousAt_log_ℓ l1)).sub (continuousAt_log_ℓ l2)

/-- **`φ` at `0`**: `φ = (α₁-α₂) log λ + O(1)`, so `φ → -∞` if `α₁ > α₂` (and `+∞` if
`α₁ < α₂`, `tendsto_φ_zero_atTop`).  The mixed set reaches `0` only if `α₁ α₂ < 0`. -/
theorem tendsto_φ_zero_atBot (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (h : α₂ < α₁) :
    Tendsto (φ α₁ β₁ α₂ β₂) (𝓝[>] 0) atBot := by
  have := (tendsto_log_nhdsGT_zero.const_mul_atBot (sub_pos.mpr h)).atBot_add
    ((continuousAt_φ_rest_zero (β₁ := β₁) (β₂ := β₂) hα₁ hα₂).tendsto.mono_left
      nhdsWithin_le_nhds)
  refine this.congr fun x => ?_
  simp only [φ]; ring

theorem tendsto_φ_zero_atTop (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (h : α₁ < α₂) :
    Tendsto (φ α₁ β₁ α₂ β₂) (𝓝[>] 0) atTop := by
  have := (tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (sub_neg.mpr h)).atTop_add
    ((continuousAt_φ_rest_zero (β₁ := β₁) (β₂ := β₂) hα₁ hα₂).tendsto.mono_left
      nhdsWithin_le_nhds)
  refine this.congr fun x => ?_
  simp only [φ]; ring

/-- `1 - λ → 0⁺` for `λ → 1⁻`. -/
theorem tendsto_one_sub_nhdsLT_one : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr hx

/-- **`φ` at `1`**: `φ = (β₁-β₂) log (1-λ) + O(1)`, so `φ → -∞` if `β₁ > β₂` (and `+∞` if
`β₁ < β₂`, `tendsto_φ_one_atTop`). -/
theorem tendsto_φ_one_atBot (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (h : β₂ < β₁) :
    Tendsto (φ α₁ β₁ α₂ β₂) (𝓝[<] 1) atBot := by
  have := ((tendsto_log_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one).const_mul_atBot
    (sub_pos.mpr h)).atBot_add
    ((continuousAt_φ_rest_one (α₁ := α₁) (α₂ := α₂) hβ₁ hβ₂).tendsto.mono_left
      nhdsWithin_le_nhds)
  refine this.congr fun x => ?_
  simp only [φ, Function.comp]; ring

theorem tendsto_φ_one_atTop (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (h : β₁ < β₂) :
    Tendsto (φ α₁ β₁ α₂ β₂) (𝓝[<] 1) atTop := by
  have := ((tendsto_log_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one).const_mul_atBot_of_neg
    (sub_neg.mpr h)).atTop_add
    ((continuousAt_φ_rest_one (α₁ := α₁) (α₂ := α₂) hβ₁ hβ₂).tendsto.mono_left
      nhdsWithin_le_nhds)
  refine this.congr fun x => ?_
  simp only [φ, Function.comp]; ring

/-- **Hump plus increasing term**: `φ → -∞` at both ends of the mixed set `(λ₁*, 1)` (proof of
Proposition 5(b)). -/
theorem tendsto_φ_hump_increasing (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : β₂ < 0) :
    Tendsto (φ α₁ β₁ α₂ β₂) (𝓝[>] (α₁ / (α₁ + β₁))) atBot ∧
      Tendsto (φ α₁ β₁ α₂ β₂) (𝓝[<] 1) atBot := by
  obtain ⟨t0, t1, tl⟩ := turning_point hα₁ hβ₁
  refine ⟨?_, tendsto_φ_one_atBot hβ₁.ne' hβ₂.ne (by linarith)⟩
  exact (tendsto_φ_turning_point₁ t0 t1 (by linarith) tl
    (ℓ_pos_of_increasing hα₂ hβ₂ t0 t1).ne').mono_left
    (nhdsWithin_mono _ fun x hx => ne_of_gt hx)

end SignChar
