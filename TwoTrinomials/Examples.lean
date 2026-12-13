module

public import TwoTrinomials.ZeroExponents

@[expose] public section

/-!
# Two sign-characteristic functions: the bounds of the table are attained

For every row of the table there are exponents of that row and positive coefficients such that
`f` has as many zeros as the bound allows (Theorem 2 of the paper, `table_attained`).  The zeros
are found from sign changes of `f` at rational points (intermediate value theorem,
`zerosGE_of_signs`).  For integer exponents `f` is rational at rational points, and `norm_num`
computes its sign exactly.  For rational exponents `p/q`, rational bounds `L ≤ x^(p/q) ≤ U`
follow from `L^q ≤ x^p ≤ U^q` (`rpow_ge_of_pow`, `rpow_le_of_pow`).  There are two examples
with five zeros: the polynomial system `10 x⁵ + 7 y² - 4 y = 0`, `10 y⁵ + 7 x² - 4 x = 0`
(`example_polynomial_five`), and the earlier system `x⁵/y + a y = 1`, `y⁵/x + b x = 1`,
`a = b = 1.392`, of the fewnomials paper of Müller and Regensburger (`example_paper_five`).
-/

open Real Set

namespace SignChar

/-- `ZerosGE g n`: the function `g` has at least `n` zeros in `(0,1)`. -/
def ZerosGE (g : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ t : Finset ℝ, t.card = n ∧ ∀ x ∈ t, 0 < x ∧ x < 1 ∧ g x = 0

/-- Alternating signs at `n + 1` points of `(0,1)` give `n` zeros. -/
theorem zerosGE_of_signs {g : ℝ → ℝ} {n : ℕ} (p : Fin (n + 1) → ℝ) (hp : StrictMono p)
    (h0 : 0 < p 0) (h1 : p (Fin.last n) < 1) (hc : ContinuousOn g (Ioo 0 1))
    (hs : ∀ i : Fin n, g (p i.castSucc) * g (p i.succ) < 0) : ZerosGE g n := by
  have lo : ∀ i, 0 < p i := fun i => h0.trans_le (hp.monotone (Fin.zero_le i))
  have hi : ∀ i, p i < 1 := fun i => (hp.monotone (Fin.le_last i)).trans_lt h1
  have key : ∀ i : Fin n, ∃ z, p i.castSucc < z ∧ z < p i.succ ∧ g z = 0 := by
    intro i
    have hab : p i.castSucc < p i.succ := hp Fin.castSucc_lt_succ
    have hcont : ContinuousOn g (Icc (p i.castSucc) (p i.succ)) :=
      hc.mono fun x hx => ⟨(lo _).trans_le hx.1, hx.2.trans_lt (hi _)⟩
    rcases mul_neg_iff.mp (hs i) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Ioo' hab.le hcont ⟨hb, ha⟩
      exact ⟨z, hz.1, hz.2, hgz⟩
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Ioo hab.le hcont ⟨ha, hb⟩
      exact ⟨z, hz.1, hz.2, hgz⟩
  choose z hz1 hz2 hz3 using key
  have hmono : StrictMono z := fun i j hij =>
    (hz2 i).trans_le ((hp.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hz1 j).le)
  refine ⟨Finset.univ.image z, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(lo _).trans (hz1 i), (hz2 i).trans (hi _), hz3 i⟩

theorem continuousOn_f (α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ) : ContinuousOn (f α₁ β₁ α₂ β₂ γ₁ γ₂) (Ioo 0 1) :=
  fun _ hx => (hasDerivAt_f hx.1 hx.2).continuousAt.continuousWithinAt

/-- `ZerosLE` and `ZerosGE` together: exactly `n` zeros. -/
theorem not_zerosLE_of_zerosGE {g : ℝ → ℝ} {n : ℕ} (h : ZerosGE g (n + 1)) : ¬ ZerosLE g n := by
  obtain ⟨t, ht, hz⟩ := h
  intro hle
  have := hle t hz
  omega

/-! ## Certified bounds for powers with rational exponents -/

/-- `(x^e)^q = x^p` if `e q = p`. -/
theorem rpow_pow_eq {x e : ℝ} (p : ℤ) (q : ℕ) (hx : 0 < x) (he : e * q = p) :
    (x ^ e) ^ q = x ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, he, Real.rpow_intCast]

/-- A lower bound for `x^e`, `e = p/q`, from `L^q ≤ x^p`. -/
theorem rpow_ge_of_pow {x L e : ℝ} (p : ℤ) (q : ℕ) (hx : 0 < x) (hq : 0 < q) (he : e * q = p)
    (_hL : 0 ≤ L) (h : L ^ q ≤ x ^ p) : L ≤ x ^ e :=
  le_of_pow_le_pow_left₀ hq.ne' (Real.rpow_nonneg hx.le e) (by rw [rpow_pow_eq p q hx he]; exact h)

/-- An upper bound for `x^e`, `e = p/q`, from `x^p ≤ U^q`. -/
theorem rpow_le_of_pow {x U e : ℝ} (p : ℤ) (q : ℕ) (hx : 0 < x) (hq : 0 < q) (he : e * q = p)
    (hU : 0 ≤ U) (h : x ^ p ≤ U ^ q) : x ^ e ≤ U :=
  le_of_pow_le_pow_left₀ hq.ne' hU (by rw [rpow_pow_eq p q hx he]; exact h)

/-- Lower bounds for the four powers give `f > 0`. -/
theorem f_pos_of_lower {α₁ β₁ α₂ β₂ γ₁ γ₂ x L₁ M₁ L₂ M₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (h₁ : L₁ ≤ x ^ α₁) (h₂ : M₁ ≤ (1 - x) ^ β₁) (h₃ : L₂ ≤ x ^ α₂) (h₄ : M₂ ≤ (1 - x) ^ β₂)
    (p₁ : 0 ≤ L₁) (p₂ : 0 ≤ M₁) (p₃ : 0 ≤ L₂) (p₄ : 0 ≤ M₂)
    (h : 1 < γ₁ * L₁ * M₁ + γ₂ * L₂ * M₂) : 0 < f α₁ β₁ α₂ β₂ γ₁ γ₂ x := by
  have t1 : γ₁ * L₁ * M₁ ≤ γ₁ * s α₁ β₁ x := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ p₂ (p₁.trans h₁)) hγ₁
  have t2 : γ₂ * L₂ * M₂ ≤ γ₂ * s α₂ β₂ x := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul h₃ h₄ p₄ (p₃.trans h₃)) hγ₂
  simp only [f]; linarith

/-- Upper bounds for the four powers give `f < 0`. -/
theorem f_neg_of_upper {α₁ β₁ α₂ β₂ γ₁ γ₂ x U₁ V₁ U₂ V₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hx0 : 0 < x) (hx1 : x < 1)
    (h₁ : x ^ α₁ ≤ U₁) (h₂ : (1 - x) ^ β₁ ≤ V₁) (h₃ : x ^ α₂ ≤ U₂) (h₄ : (1 - x) ^ β₂ ≤ V₂)
    (h : γ₁ * U₁ * V₁ + γ₂ * U₂ * V₂ < 1) : f α₁ β₁ α₂ β₂ γ₁ γ₂ x < 0 := by
  have hy : 0 ≤ 1 - x := by linarith
  have t1 : γ₁ * s α₁ β₁ x ≤ γ₁ * U₁ * V₁ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂
      (Real.rpow_nonneg hy β₁) ((Real.rpow_nonneg hx0.le α₁).trans h₁)) hγ₁
  have t2 : γ₂ * s α₂ β₂ x ≤ γ₂ * U₂ * V₂ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul h₃ h₄
      (Real.rpow_nonneg hy β₂) ((Real.rpow_nonneg hx0.le α₂).trans h₃)) hγ₂
  simp only [f]; linarith

/-- Lower bounds for the coefficients and the four powers give `f > 0`. -/
theorem f_pos_of_bounds {α₁ β₁ α₂ β₂ γ₁ γ₂ x G₁ G₂ L₁ M₁ L₂ M₂ : ℝ}
    (hG₁ : G₁ ≤ γ₁) (hG₂ : G₂ ≤ γ₂) (pG₁ : 0 ≤ G₁) (pG₂ : 0 ≤ G₂)
    (h₁ : L₁ ≤ x ^ α₁) (h₂ : M₁ ≤ (1 - x) ^ β₁) (h₃ : L₂ ≤ x ^ α₂) (h₄ : M₂ ≤ (1 - x) ^ β₂)
    (p₁ : 0 ≤ L₁) (p₂ : 0 ≤ M₁) (p₃ : 0 ≤ L₂) (p₄ : 0 ≤ M₂)
    (h : 1 < G₁ * L₁ * M₁ + G₂ * L₂ * M₂) : 0 < f α₁ β₁ α₂ β₂ γ₁ γ₂ x := by
  have t1 : G₁ * L₁ * M₁ ≤ γ₁ * s α₁ β₁ x := by
    rw [mul_assoc]
    exact mul_le_mul hG₁ (mul_le_mul h₁ h₂ p₂ (p₁.trans h₁)) (mul_nonneg p₁ p₂) (pG₁.trans hG₁)
  have t2 : G₂ * L₂ * M₂ ≤ γ₂ * s α₂ β₂ x := by
    rw [mul_assoc]
    exact mul_le_mul hG₂ (mul_le_mul h₃ h₄ p₄ (p₃.trans h₃)) (mul_nonneg p₃ p₄) (pG₂.trans hG₂)
  simp only [f]; linarith

/-- Upper bounds for the coefficients and the four powers give `f < 0`. -/
theorem f_neg_of_bounds {α₁ β₁ α₂ β₂ γ₁ γ₂ x H₁ H₂ U₁ V₁ U₂ V₂ : ℝ}
    (hH₁ : γ₁ ≤ H₁) (hH₂ : γ₂ ≤ H₂) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hx0 : 0 < x) (hx1 : x < 1)
    (h₁ : x ^ α₁ ≤ U₁) (h₂ : (1 - x) ^ β₁ ≤ V₁) (h₃ : x ^ α₂ ≤ U₂) (h₄ : (1 - x) ^ β₂ ≤ V₂)
    (h : H₁ * U₁ * V₁ + H₂ * U₂ * V₂ < 1) : f α₁ β₁ α₂ β₂ γ₁ γ₂ x < 0 := by
  have hy : 0 ≤ 1 - x := by linarith
  have a₁ := Real.rpow_nonneg hx0.le α₁
  have b₁ := Real.rpow_nonneg hy β₁
  have a₂ := Real.rpow_nonneg hx0.le α₂
  have b₂ := Real.rpow_nonneg hy β₂
  have t1 : γ₁ * s α₁ β₁ x ≤ H₁ * U₁ * V₁ := by
    rw [mul_assoc]
    exact mul_le_mul hH₁ (mul_le_mul h₁ h₂ b₁ (a₁.trans h₁)) (mul_nonneg a₁ b₁) (hγ₁.trans hH₁)
  have t2 : γ₂ * s α₂ β₂ x ≤ H₂ * U₂ * V₂ := by
    rw [mul_assoc]
    exact mul_le_mul hH₂ (mul_le_mul h₃ h₄ b₂ (a₂.trans h₃)) (mul_nonneg a₂ b₂) (hγ₂.trans hH₂)
  simp only [f]; linarith

/-! ## The examples -/

set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.unusedTactic false

/-- Replacing `x` by `1 - x` exchanges `α` and `β` and keeps the number of zeros. -/
theorem ZerosGE.reflect {α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ} {n : ℕ} (h : ZerosGE (f β₁ α₁ β₂ α₂ γ₁ γ₂) n) :
    ZerosGE (f α₁ β₁ α₂ β₂ γ₁ γ₂) n := by
  obtain ⟨t, ht, hz⟩ := h
  have hinj : Function.Injective (fun x : ℝ => 1 - x) := fun x y (hxy : 1 - x = 1 - y) => by
    linarith
  refine ⟨t.image (fun x => 1 - x), by rw [Finset.card_image_of_injective _ hinj, ht], ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨p, q, r⟩ := hz y hy
  refine ⟨by linarith, by linarith, ?_⟩
  rw [f_reflect]
  exact r

/-- Row (a): `λ/(1-λ) + λ²/(1-λ) - 1`, two increasing terms; one zero, `√2 - 1`. -/
theorem example_a : ZerosGE (f (1 : ℝ) (-1 : ℝ) (2 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ)) 1 := by
  refine zerosGE_of_signs ![(1/4 : ℝ), (1/2 : ℝ)] ?_ ?_ ?_ (continuousOn_f _ _ _ _ _ _) ?_
  · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num)
  · norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num [f, s, Real.rpow_neg]

/-- Row (b): `1/(8u) + 3/(256u²) - 1` with `u = λ(1-λ)`, two valleys; zeros `1/4`, `3/4`. -/
theorem example_b : ZerosGE (f (-1 : ℝ) (-1 : ℝ) (-2 : ℝ) (-2 : ℝ) (1/8 : ℝ) (3/256 : ℝ)) 2 := by
  refine zerosGE_of_signs ![(1/10 : ℝ), (1/2 : ℝ), (9/10 : ℝ)] ?_ ?_ ?_ (continuousOn_f _ _ _ _ _ _) ?_
  · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num)
  · norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num [f, s, Real.rpow_neg]

/-- Row (c): `1/(6λ(1-λ)) + λ/(3(1-λ)) - 1`, a valley and an increasing term; zeros `1/4`, `1/2`. -/
theorem example_c : ZerosGE (f (-1 : ℝ) (-1 : ℝ) (1 : ℝ) (-1 : ℝ) (1/6 : ℝ) (1/3 : ℝ)) 2 := by
  refine zerosGE_of_signs ![(1/10 : ℝ), (1/3 : ℝ), (3/4 : ℝ)] ?_ ?_ ?_ (continuousOn_f _ _ _ _ _ _) ?_
  · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num)
  · norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num [f, s, Real.rpow_neg]

/-- Row (d), `δ = 0`: `(2/5)((1-λ)/λ + λ/(1-λ)) - 1`; zeros `1/3`, `2/3`. -/
theorem example_d0 : ZerosGE (f (-1 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (2/5 : ℝ) (2/5 : ℝ)) 2 := by
  refine zerosGE_of_signs ![(1/10 : ℝ), (1/2 : ℝ), (9/10 : ℝ)] ?_ ?_ ?_ (continuousOn_f _ _ _ _ _ _) ?_
  · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num)
  · norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num [f, s, Real.rpow_neg]

/-- Row (e): `(27/2)(λ⁴(1-λ) + λ(1-λ)⁴) - 1`, two humps; zeros `1/3`, `2/3`, `(3 ± √5)/6`. -/
theorem example_e : ZerosGE (f (4 : ℝ) (1 : ℝ) (1 : ℝ) (4 : ℝ) (27/2 : ℝ) (27/2 : ℝ)) 4 := by
  refine zerosGE_of_signs ![(1/20 : ℝ), (1/5 : ℝ), (1/2 : ℝ), (4/5 : ℝ), (19/20 : ℝ)] ?_ ?_ ?_ (continuousOn_f _ _ _ _ _ _) ?_
  · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num)
  · norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num [f, s, Real.rpow_neg]

/-- Row (f): `4u + 3/(64u) - 1` with `u = λ(1-λ)`, a hump and a valley; zeros `1/4`, `3/4`,
`(2 ± √3)/4`. -/
theorem example_f : ZerosGE (f (1 : ℝ) (1 : ℝ) (-1 : ℝ) (-1 : ℝ) (4 : ℝ) (3/64 : ℝ)) 4 := by
  refine zerosGE_of_signs ![(1/50 : ℝ), (1/10 : ℝ), (1/2 : ℝ), (9/10 : ℝ), (49/50 : ℝ)] ?_ ?_ ?_ (continuousOn_f _ _ _ _ _ _) ?_
  · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num)
  · norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num [f, s, Real.rpow_neg]

/-- Row (g) under the condition `σ₂ ≤ σ₁`: `(18/5)λ(1-λ) + λ/(10(1-λ)) - 1`; zeros `1/2`, `2/3`,
`5/6`. -/
theorem example_g3 : ZerosGE (f (1 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (18/5 : ℝ) (1/10 : ℝ)) 3 := by
  refine zerosGE_of_signs ![(1/4 : ℝ), (3/5 : ℝ), (3/4 : ℝ), (9/10 : ℝ)] ?_ ?_ ?_ (continuousOn_f _ _ _ _ _ _) ?_
  · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num)
  · norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num [f, s, Real.rpow_neg]

/-- **Row (g), five zeros: the system of the fewnomials paper.** For `a = b = 1.392`, the system
`x⁵/y + a y = 1`, `y⁵/x + b x = 1` gives (with `x⁵/y = λ`, `a y = 1 - λ`)
`f = a^(4/5) s_(1/5,1/5) + a^(-24/5) s_(-1/5,24/5) - 1`, a hump plus a decreasing term. -/
theorem example_paper_five : ZerosGE (f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((174/125 : ℝ) ^ (4/5 : ℝ)) ((174/125 : ℝ) ^ (-24/5 : ℝ))) 5 := by
  have s0 : 0 < f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((174/125 : ℝ) ^ (4/5 : ℝ)) ((174/125 : ℝ) ^ (-24/5 : ℝ)) (1/100 : ℝ) := f_pos_of_bounds
    (rpow_ge_of_pow (4) 5 (x := (174/125 : ℝ)) (e := (4/5 : ℝ)) (L := (120150169208173/92217426561359 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-24) 5 (x := (174/125 : ℝ)) (e := (-24/5 : ℝ)) (L := (18559984684916/90791657113075 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    (rpow_ge_of_pow (1) 5 (x := (1/100 : ℝ)) (e := (1/5 : ℝ)) (L := (37866781386080/95117054368729 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (1) 5 (x := (1 - (1/100 : ℝ))) (e := (1/5 : ℝ)) (L := (78640369910395/78798601310918 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-1) 5 (x := (1/100 : ℝ)) (e := (-1/5 : ℝ)) (L := (196044314352919/78046647290219 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (24) 5 (x := (1 - (1/100 : ℝ))) (e := (24/5 : ℝ)) (L := (88341873122912/92708097609139 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1 : f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((174/125 : ℝ) ^ (4/5 : ℝ)) ((174/125 : ℝ) ^ (-24/5 : ℝ)) (1/25 : ℝ) < 0 := f_neg_of_bounds
    (rpow_le_of_pow (4) 5 (x := (174/125 : ℝ)) (e := (4/5 : ℝ)) (U := (123106716143486/94486629773111 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-24) 5 (x := (174/125 : ℝ)) (e := (-24/5 : ℝ)) (U := (16172687902895/79113488486164 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num)
    (rpow_le_of_pow (1) 5 (x := (1/25 : ℝ)) (e := (1/5 : ℝ)) (U := (22091743283726/42055034115123 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (1) 5 (x := (1 - (1/25 : ℝ))) (e := (1/5 : ℝ)) (U := (57366959411505/57837243332437 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-1) 5 (x := (1/25 : ℝ)) (e := (-1/5 : ℝ)) (U := (165676213357228/87030636182131 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (24) 5 (x := (1 - (1/25 : ℝ))) (e := (24/5 : ℝ)) (U := (48939669254537/59533184126966 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
  have s2 : 0 < f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((174/125 : ℝ) ^ (4/5 : ℝ)) ((174/125 : ℝ) ^ (-24/5 : ℝ)) (1/10 : ℝ) := f_pos_of_bounds
    (rpow_ge_of_pow (4) 5 (x := (174/125 : ℝ)) (e := (4/5 : ℝ)) (L := (120150169208173/92217426561359 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-24) 5 (x := (174/125 : ℝ)) (e := (-24/5 : ℝ)) (L := (18559984684916/90791657113075 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    (rpow_ge_of_pow (1) 5 (x := (1/10 : ℝ)) (e := (1/5 : ℝ)) (L := (55772227068188/88393023008855 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (1) 5 (x := (1 - (1/10 : ℝ))) (e := (1/5 : ℝ)) (L := (42807425758091/43719039324045 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-1) 5 (x := (1/10 : ℝ)) (e := (-1/5 : ℝ)) (L := (94726905782008/59768636923101 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (24) 5 (x := (1 - (1/10 : ℝ))) (e := (24/5 : ℝ)) (L := (53250029783577/88299004992997 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s3 : f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((174/125 : ℝ) ^ (4/5 : ℝ)) ((174/125 : ℝ) ^ (-24/5 : ℝ)) (1/5 : ℝ) < 0 := f_neg_of_bounds
    (rpow_le_of_pow (4) 5 (x := (174/125 : ℝ)) (e := (4/5 : ℝ)) (U := (123106716143486/94486629773111 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-24) 5 (x := (174/125 : ℝ)) (e := (-24/5 : ℝ)) (U := (16172687902895/79113488486164 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num)
    (rpow_le_of_pow (1) 5 (x := (1/5 : ℝ)) (e := (1/5 : ℝ)) (U := (58407609044233/80586710653278 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (1) 5 (x := (1 - (1/5 : ℝ))) (e := (1/5 : ℝ)) (U := (68670499329283/71804590194819 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-1) 5 (x := (1/5 : ℝ)) (e := (-1/5 : ℝ)) (U := (40332548349372/29232210827893 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (24) 5 (x := (1 - (1/5 : ℝ))) (e := (24/5 : ℝ)) (U := (25275257643507/73767260223941 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
  have s4 : 0 < f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((174/125 : ℝ) ^ (4/5 : ℝ)) ((174/125 : ℝ) ^ (-24/5 : ℝ)) (1/3 : ℝ) := f_pos_of_bounds
    (rpow_ge_of_pow (4) 5 (x := (174/125 : ℝ)) (e := (4/5 : ℝ)) (L := (120150169208173/92217426561359 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-24) 5 (x := (174/125 : ℝ)) (e := (-24/5 : ℝ)) (L := (18559984684916/90791657113075 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    (rpow_ge_of_pow (1) 5 (x := (1/3 : ℝ)) (e := (1/5 : ℝ)) (L := (59292393666923/73862369274823 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (1) 5 (x := (1 - (1/3 : ℝ))) (e := (1/5 : ℝ)) (L := (29363056366536/31843405745627 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-1) 5 (x := (1/3 : ℝ)) (e := (-1/5 : ℝ)) (L := (117800427594913/94563299223658 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (24) 5 (x := (1 - (1/3 : ℝ))) (e := (24/5 : ℝ)) (L := (391063869232/2738329697327 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s5 : f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((174/125 : ℝ) ^ (4/5 : ℝ)) ((174/125 : ℝ) ^ (-24/5 : ℝ)) (1/2 : ℝ) < 0 := f_neg_of_bounds
    (rpow_le_of_pow (4) 5 (x := (174/125 : ℝ)) (e := (4/5 : ℝ)) (U := (123106716143486/94486629773111 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-24) 5 (x := (174/125 : ℝ)) (e := (-24/5 : ℝ)) (U := (16172687902895/79113488486164 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num)
    (rpow_le_of_pow (1) 5 (x := (1/2 : ℝ)) (e := (1/5 : ℝ)) (U := (63388519640293/72814288236429 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (1) 5 (x := (1 - (1/2 : ℝ))) (e := (1/5 : ℝ)) (U := (63388519640293/72814288236429 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-1) 5 (x := (1/2 : ℝ)) (e := (-1/5 : ℝ)) (U := (105417576326183/91771330451979 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (24) 5 (x := (1 - (1/2 : ℝ))) (e := (24/5 : ℝ)) (U := (293719325249/8182320769479 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
  refine zerosGE_of_signs ![(1/100 : ℝ), (1/25 : ℝ), (1/10 : ℝ), (1/5 : ℝ), (1/3 : ℝ), (1/2 : ℝ)] ?_ ?_ ?_ (continuousOn_f _ _ _ _ _ _) ?_
  · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num)
  · norm_num
  · norm_num
  intro i; fin_cases i
  exacts [mul_neg_of_pos_of_neg s0 s1, mul_neg_of_neg_of_pos s1 s2, mul_neg_of_pos_of_neg s2 s3, mul_neg_of_neg_of_pos s3 s4, mul_neg_of_pos_of_neg s4 s5]

/-- **Row (g), five zeros: a polynomial system of degree five.** For positive `x`, `y` the system
`10 x⁵ + 7 y² - 4 y = 0`, `10 y⁵ + 7 x² - 4 x = 0` is `c x⁵/y + a y = 1`, `c y⁵/x + a x = 1` with
`c = 5/2`, `a = 7/4`; with `λ = c x⁵/y` it gives
`f = a^(4/5) c^(-1/5) s_(1/5,1/5) + c^(6/5) a^(-24/5) s_(-1/5,24/5) - 1`, a hump plus a
decreasing term (`polynomial_fSys`).  The coefficients are products of two powers; their
bounds are products of the bounds of the factors. -/
theorem example_polynomial_five : ZerosGE (f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ)) ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ))) 5 := by
  have hγ₁ : 0 ≤ ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ)) := by positivity
  have hγ₂ : 0 ≤ ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ)) := by positivity
  have G₁ : (1564697681151/1000000000000 : ℝ) * (832553207401/1000000000000 : ℝ) ≤ ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ)) := mul_le_mul
    (rpow_ge_of_pow (4) 5 (x := (7/4 : ℝ)) (e := (4/5 : ℝ)) (L := (1564697681151/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-1) 5 (x := (5/2 : ℝ)) (e := (-1/5 : ℝ)) (L := (832553207401/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by positivity)
  have G₂ : (3002811084953/1000000000000 : ℝ) * (6814239071/100000000000 : ℝ) ≤ ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ)) := mul_le_mul
    (rpow_ge_of_pow (6) 5 (x := (5/2 : ℝ)) (e := (6/5 : ℝ)) (L := (3002811084953/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-24) 5 (x := (7/4 : ℝ)) (e := (-24/5 : ℝ)) (L := (6814239071/100000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by positivity)
  have H₁ : ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ)) ≤ (6112100317/3906250000 : ℝ) * (416276603701/500000000000 : ℝ) := mul_le_mul
    (rpow_le_of_pow (4) 5 (x := (7/4 : ℝ)) (e := (4/5 : ℝ)) (U := (6112100317/3906250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-1) 5 (x := (5/2 : ℝ)) (e := (-1/5 : ℝ)) (U := (416276603701/500000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by positivity) (by norm_num)
  have H₂ : ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ)) ≤ (1501405542477/500000000000 : ℝ) * (68142390711/1000000000000 : ℝ) := mul_le_mul
    (rpow_le_of_pow (6) 5 (x := (5/2 : ℝ)) (e := (6/5 : ℝ)) (U := (1501405542477/500000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-24) 5 (x := (7/4 : ℝ)) (e := (-24/5 : ℝ)) (U := (68142390711/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by positivity) (by norm_num)
  have s0 : 0 < f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ)) ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ)) (1/100 : ℝ) := f_pos_of_bounds G₁ G₂ (by norm_num) (by norm_num)
    (rpow_ge_of_pow (1) 5 (x := (1/100 : ℝ)) (e := (1/5 : ℝ)) (L := (398107170553/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (1) 5 (x := (1 - (1/100 : ℝ))) (e := (1/5 : ℝ)) (L := (997991951661/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-1) 5 (x := (1/100 : ℝ)) (e := (-1/5 : ℝ)) (L := (2511886431509/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (24) 5 (x := (1 - (1/100 : ℝ))) (e := (24/5 : ℝ)) (L := (476451763121/500000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1 : f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ)) ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ)) (1/25 : ℝ) < 0 := f_neg_of_bounds H₁ H₂ hγ₁ hγ₂ (by norm_num) (by norm_num)
    (rpow_le_of_pow (1) 5 (x := (1/25 : ℝ)) (e := (1/5 : ℝ)) (U := (525305560881/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (1) 5 (x := (1 - (1/25 : ℝ))) (e := (1/5 : ℝ)) (U := (991868839283/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-1) 5 (x := (1/25 : ℝ)) (e := (-1/5 : ℝ)) (U := (475913484679/250000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (24) 5 (x := (1 - (1/25 : ℝ))) (e := (24/5 : ℝ)) (U := (822056974983/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
  have s2 : 0 < f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ)) ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ)) (1/10 : ℝ) := f_pos_of_bounds G₁ G₂ (by norm_num) (by norm_num)
    (rpow_ge_of_pow (1) 5 (x := (1/10 : ℝ)) (e := (1/5 : ℝ)) (L := (3943483403/6250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (1) 5 (x := (1 - (1/10 : ℝ))) (e := (1/5 : ℝ)) (L := (24478709059/25000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-1) 5 (x := (1/10 : ℝ)) (e := (-1/5 : ℝ)) (L := (1584893192461/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (24) 5 (x := (1 - (1/10 : ℝ))) (e := (24/5 : ℝ)) (L := (603064890571/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s3 : f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ)) ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ)) (1/5 : ℝ) < 0 := f_neg_of_bounds H₁ H₂ hγ₁ hγ₂ (by norm_num) (by norm_num)
    (rpow_le_of_pow (1) 5 (x := (1/5 : ℝ)) (e := (1/5 : ℝ)) (U := (362389831839/500000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (1) 5 (x := (1 - (1/5 : ℝ))) (e := (1/5 : ℝ)) (U := (956352499791/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-1) 5 (x := (1/5 : ℝ)) (e := (-1/5 : ℝ)) (U := (689864830731/500000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (24) 5 (x := (1 - (1/5 : ℝ))) (e := (24/5 : ℝ)) (U := (171317584297/500000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
  have s4 : 0 < f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ)) ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ)) (1/3 : ℝ) := f_pos_of_bounds G₁ G₂ (by norm_num) (by norm_num)
    (rpow_ge_of_pow (1) 5 (x := (1/3 : ℝ)) (e := (1/5 : ℝ)) (L := (5017134761/6250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (1) 5 (x := (1 - (1/3 : ℝ))) (e := (1/5 : ℝ)) (L := (922107911481/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-1) 5 (x := (1/3 : ℝ)) (e := (-1/5 : ℝ)) (L := (249146187923/200000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (24) 5 (x := (1 - (1/3 : ℝ))) (e := (24/5 : ℝ)) (L := (142811097441/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s5 : f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ)) ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ)) (1/2 : ℝ) < 0 := f_neg_of_bounds H₁ H₂ hγ₁ hγ₂ (by norm_num) (by norm_num)
    (rpow_le_of_pow (1) 5 (x := (1/2 : ℝ)) (e := (1/5 : ℝ)) (U := (870550563297/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (1) 5 (x := (1 - (1/2 : ℝ))) (e := (1/5 : ℝ)) (U := (870550563297/1000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-1) 5 (x := (1/2 : ℝ)) (e := (-1/5 : ℝ)) (U := (574349177499/500000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (24) 5 (x := (1 - (1/2 : ℝ))) (e := (24/5 : ℝ)) (U := (17948411797/500000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
  refine zerosGE_of_signs ![(1/100 : ℝ), (1/25 : ℝ), (1/10 : ℝ), (1/5 : ℝ), (1/3 : ℝ), (1/2 : ℝ)] ?_ ?_ ?_ (continuousOn_f _ _ _ _ _ _) ?_
  · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num)
  · norm_num
  · norm_num
  intro i; fin_cases i
  exacts [mul_neg_of_pos_of_neg s0 s1, mul_neg_of_neg_of_pos s1 s2, mul_neg_of_pos_of_neg s2 s3, mul_neg_of_neg_of_pos s3 s4, mul_neg_of_pos_of_neg s4 s5]

/-- **Row (d), four zeros** (`δ = -1/15 < 0`): `(3/5) (s_(-1/15,4/15) + s_(4/15,-1/15)) - 1`. It comes
from the two humps `(5/3)⁵ (x⁴(1-x) + x(1-x)⁴) - 1` by solving the other trinomial first. -/
theorem example_d_four : ZerosGE (f (-1/15 : ℝ) (4/15 : ℝ) (4/15 : ℝ) (-1/15 : ℝ) (3/5 : ℝ) (3/5 : ℝ)) 4 := by
  have s0 : 0 < f (-1/15 : ℝ) (4/15 : ℝ) (4/15 : ℝ) (-1/15 : ℝ) (3/5 : ℝ) (3/5 : ℝ) (1/100000 : ℝ) := f_pos_of_bounds
    le_rfl
    le_rfl (by norm_num) (by norm_num)
    (rpow_ge_of_pow (-1) 15 (x := (1/100000 : ℝ)) (e := (-1/15 : ℝ)) (L := (205091649332142/95195110940825 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (4) 15 (x := (1 - (1/100000 : ℝ))) (e := (4/15 : ℝ)) (L := (75101900437749/75102100710827 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (4) 15 (x := (1/100000 : ℝ)) (e := (4/15 : ℝ)) (L := (4417609271050/95174506605661 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-1) 15 (x := (1 - (1/100000 : ℝ))) (e := (-1/15 : ℝ)) (L := (77352817047009/77352765478301 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1 : f (-1/15 : ℝ) (4/15 : ℝ) (4/15 : ℝ) (-1/15 : ℝ) (3/5 : ℝ) (3/5 : ℝ) (1/100 : ℝ) < 0 := f_neg_of_bounds
    le_rfl
    le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rpow_le_of_pow (-1) 15 (x := (1/100 : ℝ)) (e := (-1/15 : ℝ)) (U := (23157600747353/17035709621642 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (4) 15 (x := (1 - (1/100 : ℝ))) (e := (4/15 : ℝ)) (U := (39842551363861/39949476189865 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (4) 15 (x := (1/100 : ℝ)) (e := (4/15 : ℝ)) (U := (4907957451445/16758460588638 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-1) 15 (x := (1 - (1/100 : ℝ))) (e := (-1/15 : ℝ)) (U := (84921006691525/84864126773093 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
  have s2 : 0 < f (-1/15 : ℝ) (4/15 : ℝ) (4/15 : ℝ) (-1/15 : ℝ) (3/5 : ℝ) (3/5 : ℝ) (1/2 : ℝ) := f_pos_of_bounds
    le_rfl
    le_rfl (by norm_num) (by norm_num)
    (rpow_ge_of_pow (-1) 15 (x := (1/2 : ℝ)) (e := (-1/15 : ℝ)) (L := (64318803357686/61414269359713 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (4) 15 (x := (1 - (1/2 : ℝ))) (e := (4/15 : ℝ)) (L := (81889917439911/98515620883009 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (4) 15 (x := (1/2 : ℝ)) (e := (4/15 : ℝ)) (L := (81889917439911/98515620883009 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-1) 15 (x := (1 - (1/2 : ℝ))) (e := (-1/15 : ℝ)) (L := (64318803357686/61414269359713 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s3 : f (-1/15 : ℝ) (4/15 : ℝ) (4/15 : ℝ) (-1/15 : ℝ) (3/5 : ℝ) (3/5 : ℝ) (99/100 : ℝ) < 0 := f_neg_of_bounds
    le_rfl
    le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rpow_le_of_pow (-1) 15 (x := (99/100 : ℝ)) (e := (-1/15 : ℝ)) (U := (84921006691525/84864126773093 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (4) 15 (x := (1 - (99/100 : ℝ))) (e := (4/15 : ℝ)) (U := (4907957451445/16758460588638 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (4) 15 (x := (99/100 : ℝ)) (e := (4/15 : ℝ)) (U := (39842551363861/39949476189865 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (-1) 15 (x := (1 - (99/100 : ℝ))) (e := (-1/15 : ℝ)) (U := (23157600747353/17035709621642 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
  have s4 : 0 < f (-1/15 : ℝ) (4/15 : ℝ) (4/15 : ℝ) (-1/15 : ℝ) (3/5 : ℝ) (3/5 : ℝ) (99999/100000 : ℝ) := f_pos_of_bounds
    le_rfl
    le_rfl (by norm_num) (by norm_num)
    (rpow_ge_of_pow (-1) 15 (x := (99999/100000 : ℝ)) (e := (-1/15 : ℝ)) (L := (77352817047009/77352765478301 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (4) 15 (x := (1 - (99999/100000 : ℝ))) (e := (4/15 : ℝ)) (L := (4417609271050/95174506605661 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (4) 15 (x := (99999/100000 : ℝ)) (e := (4/15 : ℝ)) (L := (75101900437749/75102100710827 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (-1) 15 (x := (1 - (99999/100000 : ℝ))) (e := (-1/15 : ℝ)) (L := (205091649332142/95195110940825 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine zerosGE_of_signs ![(1/100000 : ℝ), (1/100 : ℝ), (1/2 : ℝ), (99/100 : ℝ), (99999/100000 : ℝ)] ?_ ?_ ?_ (continuousOn_f _ _ _ _ _ _) ?_
  · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num)
  · norm_num
  · norm_num
  intro i; fin_cases i
  exacts [mul_neg_of_pos_of_neg s0 s1, mul_neg_of_neg_of_pos s1 s2, mul_neg_of_pos_of_neg s2 s3, mul_neg_of_neg_of_pos s3 s4]

/-- **Row (g) with a zero exponent, four zeros**: the hump `s_(1/3,1/3)` plus `x^22`,
`f = (7/4) (x (1-x))^(1/3) + (7/8) x^22 - 1`; zeros near `0.248`, `0.754`, `0.973`, `0.9996`. -/
theorem example_g4_zero : ZerosGE (f (1/3 : ℝ) (1/3 : ℝ) (22 : ℝ) (0 : ℝ) (7/4 : ℝ) (7/8 : ℝ)) 4 := by
  have s0 : f (1/3 : ℝ) (1/3 : ℝ) (22 : ℝ) (0 : ℝ) (7/4 : ℝ) (7/8 : ℝ) (1/100 : ℝ) < 0 := f_neg_of_bounds
    le_rfl
    le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rpow_le_of_pow (1) 3 (x := (1/100 : ℝ)) (e := (1/3 : ℝ)) (U := (992871409902414/4608500849416375 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (1) 3 (x := (1 - (1/100 : ℝ))) (e := (1/3 : ℝ)) (U := (9264633652353465/9295723260031228 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (22) 1 (x := (1/100 : ℝ)) (e := (22 : ℝ)) (U := (1/99999999999999999999999999999999999999999900 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (0) 1 (x := (1 - (1/100 : ℝ))) (e := (0 : ℝ)) (U := (1/1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
  have s1 : 0 < f (1/3 : ℝ) (1/3 : ℝ) (22 : ℝ) (0 : ℝ) (7/4 : ℝ) (7/8 : ℝ) (1/2 : ℝ) := f_pos_of_bounds
    le_rfl
    le_rfl (by norm_num) (by norm_num)
    (rpow_ge_of_pow (1) 3 (x := (1/2 : ℝ)) (e := (1/3 : ℝ)) (L := (6174317411072861/7779152474943192 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (1) 3 (x := (1 - (1/2 : ℝ))) (e := (1/3 : ℝ)) (L := (6174317411072861/7779152474943192 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (22) 1 (x := (1/2 : ℝ)) (e := (22 : ℝ)) (L := (2121925354/8899999999983705 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (0) 1 (x := (1 - (1/2 : ℝ))) (e := (0 : ℝ)) (L := (1/1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s2 : f (1/3 : ℝ) (1/3 : ℝ) (22 : ℝ) (0 : ℝ) (7/4 : ℝ) (7/8 : ℝ) (9/10 : ℝ) < 0 := f_neg_of_bounds
    le_rfl
    le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rpow_le_of_pow (1) 3 (x := (9/10 : ℝ)) (e := (1/3 : ℝ)) (U := (8261535917131978/8556837650272517 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (1) 3 (x := (1 - (9/10 : ℝ))) (e := (1/3 : ℝ)) (U := (3180460239709599/6852093870697412 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (22) 1 (x := (9/10 : ℝ)) (e := (22 : ℝ)) (U := (266713100654399/2708377147039906 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (0) 1 (x := (1 - (9/10 : ℝ))) (e := (0 : ℝ)) (U := (1/1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
  have s3 : 0 < f (1/3 : ℝ) (1/3 : ℝ) (22 : ℝ) (0 : ℝ) (7/4 : ℝ) (7/8 : ℝ) (99/100 : ℝ) := f_pos_of_bounds
    le_rfl
    le_rfl (by norm_num) (by norm_num)
    (rpow_ge_of_pow (1) 3 (x := (99/100 : ℝ)) (e := (1/3 : ℝ)) (L := (9949684567218397/9983073020698755 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (1) 3 (x := (1 - (99/100 : ℝ))) (e := (1/3 : ℝ)) (L := (1968133111912768/9135264675317965 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (22) 1 (x := (99/100 : ℝ)) (e := (22 : ℝ)) (L := (5380272195458097/6711660290498542 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_ge_of_pow (0) 1 (x := (1 - (99/100 : ℝ))) (e := (0 : ℝ)) (L := (1/1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s4 : f (1/3 : ℝ) (1/3 : ℝ) (22 : ℝ) (0 : ℝ) (7/4 : ℝ) (7/8 : ℝ) (999999/1000000 : ℝ) < 0 := f_neg_of_bounds
    le_rfl
    le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rpow_le_of_pow (1) 3 (x := (999999/1000000 : ℝ)) (e := (1/3 : ℝ)) (U := (394963173539912/394963305194387 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (1) 3 (x := (1 - (999999/1000000 : ℝ))) (e := (1/3 : ℝ)) (U := (100000000000001/10000000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (22) 1 (x := (999999/1000000 : ℝ)) (e := (22 : ℝ)) (U := (3561926062050771/3562004425325275 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow (0) 1 (x := (1 - (999999/1000000 : ℝ))) (e := (0 : ℝ)) (U := (1/1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
  refine zerosGE_of_signs ![(1/100 : ℝ), (1/2 : ℝ), (9/10 : ℝ), (99/100 : ℝ), (999999/1000000 : ℝ)] ?_ ?_ ?_ (continuousOn_f _ _ _ _ _ _) ?_
  · exact Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num)
  · norm_num
  · norm_num
  intro i; fin_cases i
  exacts [mul_neg_of_neg_of_pos s0 s1, mul_neg_of_pos_of_neg s1 s2, mul_neg_of_neg_of_pos s2 s3, mul_neg_of_pos_of_neg s3 s4]


/-- **The bounds of the table are attained** (Theorem 2 of the paper): for every row there are
exponents of that row and positive coefficients such that `f` has as many zeros in `(0,1)` as the
bound allows.  The rows with a decreasing term follow by `ZerosGE.reflect` (`x ↦ 1 - x`). -/
theorem table_attained :
    -- (a) 1
    (∃ a b c d g h : ℝ, Increasing a b ∧ Increasing c d ∧ 0 < g ∧ 0 < h ∧ ZerosGE (f a b c d g h) 1) ∧
    -- (b) 2
    (∃ a b c d g h : ℝ, Valley a b ∧ Valley c d ∧ 0 < g ∧ 0 < h ∧ ZerosGE (f a b c d g h) 2) ∧
    -- (c) 2
    (∃ a b c d g h : ℝ, Valley a b ∧ Increasing c d ∧ 0 < g ∧ 0 < h ∧ ZerosGE (f a b c d g h) 2) ∧
    -- (d) 2 with `δ ≥ 0`, 4 with `δ < 0`
    (∃ a b c d g h : ℝ, Decreasing a b ∧ Increasing c d ∧ 0 ≤ a * d - c * b ∧ 0 < g ∧ 0 < h ∧
      ZerosGE (f a b c d g h) 2) ∧
    (∃ a b c d g h : ℝ, Decreasing a b ∧ Increasing c d ∧ a * d - c * b < 0 ∧ 0 < g ∧ 0 < h ∧
      ZerosGE (f a b c d g h) 4) ∧
    -- (e) 4
    (∃ a b c d g h : ℝ, Hump a b ∧ Hump c d ∧ 0 < g ∧ 0 < h ∧ ZerosGE (f a b c d g h) 4) ∧
    -- (f) 4
    (∃ a b c d g h : ℝ, Hump a b ∧ Valley c d ∧ 0 < g ∧ 0 < h ∧ ZerosGE (f a b c d g h) 4) ∧
    -- (g) 3 if `σ₂ ≤ σ₁`, 5 otherwise
    (∃ a b c d g h : ℝ, Hump a b ∧ Increasing c d ∧ c + d ≤ a + b ∧
      0 < g ∧ 0 < h ∧ ZerosGE (f a b c d g h) 3) ∧
    (∃ a b c d g h : ℝ, Hump a b ∧ Increasing c d ∧ a + b < c + d ∧
      0 < g ∧ 0 < h ∧ ZerosGE (f a b c d g h) 5) :=
  ⟨⟨_, _, _, _, _, _, by norm_num [Increasing], by norm_num [Increasing], by norm_num, by norm_num,
      example_a⟩,
   ⟨_, _, _, _, _, _, by norm_num [Valley], by norm_num [Valley], by norm_num, by norm_num,
      example_b⟩,
   ⟨_, _, _, _, _, _, by norm_num [Valley], by norm_num [Increasing], by norm_num, by norm_num,
      example_c⟩,
   ⟨_, _, _, _, _, _, by norm_num [Decreasing], by norm_num [Increasing], by norm_num, by norm_num,
      by norm_num, example_d0⟩,
   ⟨_, _, _, _, _, _, by norm_num [Decreasing], by norm_num [Increasing], by norm_num, by norm_num,
      by norm_num, example_d_four⟩,
   ⟨_, _, _, _, _, _, by norm_num [Hump], by norm_num [Hump], by norm_num, by norm_num, example_e⟩,
   ⟨_, _, _, _, _, _, by norm_num [Hump], by norm_num [Valley], by norm_num, by norm_num,
      example_f⟩,
   ⟨_, _, _, _, _, _, by norm_num [Hump], by norm_num [Increasing], by norm_num, by norm_num,
      by norm_num, example_g3⟩,
   ⟨_, _, _, _, _, _, by norm_num [Hump], by norm_num [Increasing], by norm_num,
      Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_pos_of_pos (by norm_num) _,
      example_paper_five.reflect⟩⟩

end SignChar

