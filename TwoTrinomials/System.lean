module

public import TwoTrinomials.Examples

@[expose] public section

/-!
# From two trinomials to one function

Section 2 of the paper.  A system of two trinomial equations, each written as
`c₁ x^{a₁} y^{b₁} + c₂ x^{a₂} y^{b₂} = 1` with positive coefficients and real exponents.

* `reduction`: if the exponent vectors of the first equation are linearly independent, then
  `λ = c₁ x^{a₁} y^{b₁}` is a bijection from the positive solutions onto the zeros of `f` in
  `(0,1)`, so every bound of the table is a bound for the system (`encard_sol_le`).
* `sol_le_four_dep`: if the exponent vectors of both equations are dependent, there are at
  most four positive solutions, or infinitely many (Section 7 of the paper).
* `two_trinomials`: at most five positive solutions, if finitely many (Theorem 4).
* `Trinomial.normal`, `two_trinomials_general`: the same for two trinomial equations
  `∑ kᵢ x^{aᵢ} y^{bᵢ} = 0` with arbitrary nonzero real coefficients.
* `polynomial_system_exactly_five`: the polynomial system `10 x⁵ + 7 y² - 4 y = 0`,
  `10 y⁵ + 7 x² - 4 x = 0` has exactly five positive solutions.
* `paper_system_five`, `paper_system_exactly_five`, `paper_system_five_solutions`: so has the
  earlier system `x⁵/y + a y = 1`, `y⁵/x + b x = 1`, `a = b = 1.392`, of the fewnomials paper.
-/

open Real Set

namespace SignChar

variable {α₁ β₁ α₂ β₂ γ₁ γ₂ : ℝ}

/-! ## At most five zeros for all exponents -/

/-- Fewer zeros: if every zero of `g` in `(0,1)` is a zero of `h`, then `Z(g) ≤ Z(h)`. -/
theorem ZerosLE.of_imp {g h : ℝ → ℝ} {n : ℕ} (hh : ZerosLE h n)
    (himp : ∀ x, 0 < x → x < 1 → g x = 0 → h x = 0) : ZerosLE g n :=
  fun t ht => hh t (fun x hx => ⟨(ht x hx).1, (ht x hx).2.1,
    himp x (ht x hx).1 (ht x hx).2.1 (ht x hx).2.2⟩)

/-- Both exponent pairs nonzero: `Z(f) ≤ 5` unless `f` vanishes identically. -/
theorem zerosLE_five_of_ne (h₁ : α₁ ≠ 0 ∨ β₁ ≠ 0) (h₂ : α₂ ≠ 0 ∨ β₂ ≠ 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hf : ∃ x, 0 < x ∧ x < 1 ∧ f α₁ β₁ α₂ β₂ γ₁ γ₂ x ≠ 0) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5 := by
  obtain ⟨ia, ia', ib, ic, ic', -, id4, ie, iff, -, ig, -, ig'⟩ :=
    table_all (α₁ := α₁) (β₁ := β₁) (α₂ := α₂) (β₂ := β₂) hγ₁ hγ₂
  obtain ⟨-, -, -, jc, jc', -, jd4, -, jf, -, jg, -, jg'⟩ :=
    table_all (α₁ := α₂) (β₁ := β₂) (α₂ := α₁) (β₂ := β₁) hγ₂ hγ₁
  have hf' : ∃ x, 0 < x ∧ x < 1 ∧ f α₂ β₂ α₁ β₁ γ₂ γ₁ x ≠ 0 := by rwa [← f_swap]
  rcases shape_cases h₁ with s₁ | s₁ | s₁ | s₁ <;> rcases shape_cases h₂ with s₂ | s₂ | s₂ | s₂
  · exact (ie s₁ s₂).mono (by norm_num)
  · exact (iff s₁ s₂).mono (by norm_num)
  · exact ig s₁ s₂
  · exact ig' s₁ s₂
  · exact (jf s₂ s₁).swap.mono (by norm_num)
  · exact (ib s₁ s₂).mono (by norm_num)
  · exact (ic s₁ s₂).mono (by norm_num)
  · exact (ic' s₁ s₂).mono (by norm_num)
  · exact (jg s₂ s₁).swap
  · exact (jc s₂ s₁).swap.mono (by norm_num)
  · exact (ia s₁ s₂).mono (by norm_num)
  · exact (jd4 s₂ s₁ hf').swap.mono (by norm_num)
  · exact (jg' s₂ s₁).swap
  · exact (jc' s₂ s₁).swap.mono (by norm_num)
  · exact (id4 s₁ s₂ hf).mono (by norm_num)
  · exact (ia' s₁ s₂).mono (by norm_num)

theorem s_zero_zero (x : ℝ) : s 0 0 x = 1 := by simp [s]

/-- No zeros at all. -/
theorem zerosLE_of_ne_zero {g : ℝ → ℝ} {n : ℕ} (h : ∀ x, 0 < x → x < 1 → g x ≠ 0) :
    ZerosLE g n := by
  intro t ht
  have : t = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
    h x (ht x hx).1 (ht x hx).2.1 (ht x hx).2.2
  simp [this]

/-- Two equal terms, i.e. one term: `Z(2k s_{α,β} - 1) ≤ 4`, and `≤ 1` for a monotone term. -/
theorem zerosLE_same {α β k : ℝ} (h : α ≠ 0 ∨ β ≠ 0) (hk : 0 < k) :
    ZerosLE (f α β α β k k) 4 := by
  obtain ⟨ia, ia', ib, -, -, -, -, ie, -⟩ := table_all (α₁ := α) (β₁ := β) (α₂ := α) (β₂ := β) hk hk
  rcases shape_cases h with s | s | s | s
  · exact ie s s
  · exact (ib s s).mono (by norm_num)
  · exact (ia s s).mono (by norm_num)
  · exact (ia' s s).mono (by norm_num)

/-- One constant term: `f = γ₁ s_{α₁,β₁} + γ₂ - 1` has at most as many zeros as
`2k s_{α₁,β₁} - 1` for some `k > 0`. -/
theorem zerosLE_const_of {n : ℕ} (hn : ∀ k, 0 < k → ZerosLE (f α₁ β₁ α₁ β₁ k k) n)
    (hγ₁ : 0 < γ₁) : ZerosLE (f α₁ β₁ 0 0 γ₁ γ₂) n := by
  have hfx : ∀ x, f α₁ β₁ 0 0 γ₁ γ₂ x = γ₁ * s α₁ β₁ x + γ₂ - 1 := fun x => by
    simp only [f, s_zero_zero]; ring
  rcases le_or_gt 1 γ₂ with hg | hg
  · refine zerosLE_of_ne_zero fun x h0 h1 => ?_
    rw [hfx]; nlinarith [s_pos α₁ β₁ h0 h1]
  have hc0 : 0 < γ₁ / (1 - γ₂) / 2 := by have : 0 < 1 - γ₂ := by linarith
                                         positivity
  refine ZerosLE.of_imp (hn _ hc0) fun x _ _ hx => ?_
  rw [hfx] at hx
  have : 1 - γ₂ ≠ 0 := by linarith
  simp only [f]; field_simp; linarith

theorem zerosLE_five_const (h₁ : α₁ ≠ 0 ∨ β₁ ≠ 0) (hγ₁ : 0 < γ₁) :
    ZerosLE (f α₁ β₁ 0 0 γ₁ γ₂) 5 :=
  zerosLE_const_of (fun _ hk => (zerosLE_same h₁ hk).mono (by norm_num)) hγ₁

/-- **At most five zeros**, for all exponents: `Z(f) ≤ 5` unless `f` vanishes identically on
`(0,1)`. -/
theorem zerosLE_five (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hf : ∃ x, 0 < x ∧ x < 1 ∧ f α₁ β₁ α₂ β₂ γ₁ γ₂ x ≠ 0) :
    ZerosLE (f α₁ β₁ α₂ β₂ γ₁ γ₂) 5 := by
  by_cases h₁ : α₁ ≠ 0 ∨ β₁ ≠ 0 <;> by_cases h₂ : α₂ ≠ 0 ∨ β₂ ≠ 0
  · exact zerosLE_five_of_ne h₁ h₂ hγ₁ hγ₂ hf
  · obtain ⟨rfl, rfl⟩ : α₂ = 0 ∧ β₂ = 0 := by tauto
    exact zerosLE_five_const h₁ hγ₁
  · obtain ⟨rfl, rfl⟩ : α₁ = 0 ∧ β₁ = 0 := by tauto
    rw [f_swap]
    exact zerosLE_five_const h₂ hγ₂
  · obtain ⟨rfl, rfl⟩ : α₁ = 0 ∧ β₁ = 0 := by tauto
    obtain ⟨rfl, rfl⟩ : α₂ = 0 ∧ β₂ = 0 := by tauto
    obtain ⟨y, -, -, hy⟩ := hf
    refine zerosLE_of_ne_zero fun x _ _ => ?_
    simpa [f, s_zero_zero] using hy

/-! ## The reduction -/

/-- The monomial `x^a y^b` with real exponents. -/
noncomputable def mon (a b x y : ℝ) : ℝ := x ^ a * y ^ b

theorem mon_pos (a b : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < mon a b x y := by
  unfold mon; positivity

/-- `(x^a y^b)^u (x^c y^d)^v = x^(au+cv) y^(bu+dv)`. -/
theorem mon_mon {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b c d u v : ℝ) :
    mon a b x y ^ u * mon c d x y ^ v = mon (a * u + c * v) (b * u + d * v) x y := by
  simp only [mon]
  rw [mul_rpow (rpow_nonneg hx.le _) (rpow_nonneg hy.le _),
    mul_rpow (rpow_nonneg hx.le _) (rpow_nonneg hy.le _), ← rpow_mul hx.le, ← rpow_mul hy.le,
    ← rpow_mul hx.le, ← rpow_mul hy.le, rpow_add hx, rpow_add hy]
  ring

variable (a₁ b₁ a₂ b₂ c₁ c₂ : ℝ)

/-- The exponents `(α, β)` of the monomial `x^p y^q` in terms of `λ`. -/
noncomputable def expα (p q : ℝ) : ℝ := (p * b₂ - q * a₂) / (a₁ * b₂ - a₂ * b₁)
noncomputable def expβ (p q : ℝ) : ℝ := (q * a₁ - p * b₁) / (a₁ * b₂ - a₂ * b₁)

/-- The coefficient `γ = d c₁^(-α) c₂^(-β)` of the term coming from `d x^p y^q`. -/
noncomputable def coef (d p q : ℝ) : ℝ :=
  d * c₁ ^ (-expα a₁ b₁ a₂ b₂ p q) * c₂ ^ (-expβ a₁ b₁ a₂ b₂ p q)

/-- The positive solution `(x, y)` of `c₁ x^{a₁} y^{b₁} = λ`, `c₂ x^{a₂} y^{b₂} = 1 - λ`. -/
noncomputable def solX (l : ℝ) : ℝ :=
  mon (b₂ / (a₁ * b₂ - a₂ * b₁)) (-b₁ / (a₁ * b₂ - a₂ * b₁)) (l / c₁) ((1 - l) / c₂)
noncomputable def solY (l : ℝ) : ℝ :=
  mon (-a₂ / (a₁ * b₂ - a₂ * b₁)) (a₁ / (a₁ * b₂ - a₂ * b₁)) (l / c₁) ((1 - l) / c₂)

variable {a₁ b₁ a₂ b₂ c₁ c₂}

theorem sol_pos (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {l : ℝ} (h0 : 0 < l) (h1 : l < 1) :
    0 < solX a₁ b₁ a₂ b₂ c₁ c₂ l ∧ 0 < solY a₁ b₁ a₂ b₂ c₁ c₂ l :=
  ⟨mon_pos _ _ (div_pos h0 hc₁) (div_pos (by linarith) hc₂),
   mon_pos _ _ (div_pos h0 hc₁) (div_pos (by linarith) hc₂)⟩

/-- Each monomial at the solution: `x^p y^q = (λ/c₁)^α ((1-λ)/c₂)^β`. -/
theorem mon_sol (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (p q : ℝ) :
    mon p q (solX a₁ b₁ a₂ b₂ c₁ c₂ l) (solY a₁ b₁ a₂ b₂ c₁ c₂ l) =
      mon (expα a₁ b₁ a₂ b₂ p q) (expβ a₁ b₁ a₂ b₂ p q) (l / c₁) ((1 - l) / c₂) := by
  rw [mon, solX, solY, mon_mon (div_pos h0 hc₁) (div_pos (by linarith) hc₂), expα, expβ]
  congr 1 <;> ring

theorem coef_pos (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {d : ℝ} (hd : 0 < d) (p q : ℝ) :
    0 < coef a₁ b₁ a₂ b₂ c₁ c₂ d p q := by
  unfold coef; positivity

/-- `d x^p y^q = γ s_{α,β}(λ)` at the solution. -/
theorem term_sol (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (d p q : ℝ) :
    d * mon p q (solX a₁ b₁ a₂ b₂ c₁ c₂ l) (solY a₁ b₁ a₂ b₂ c₁ c₂ l) =
      coef a₁ b₁ a₂ b₂ c₁ c₂ d p q * s (expα a₁ b₁ a₂ b₂ p q) (expβ a₁ b₁ a₂ b₂ p q) l := by
  rw [mon_sol hc₁ hc₂ h0 h1, mon, coef, s, div_rpow h0.le hc₁.le,
    div_rpow (by linarith : (0:ℝ) ≤ 1 - l) hc₂.le, rpow_neg hc₁.le, rpow_neg hc₂.le]
  field_simp

/-- The two monomials of the first equation at the solution are `λ` and `1 - λ`. -/
theorem first_sol (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {l : ℝ}
    (h0 : 0 < l) (h1 : l < 1) :
    c₁ * mon a₁ b₁ (solX a₁ b₁ a₂ b₂ c₁ c₂ l) (solY a₁ b₁ a₂ b₂ c₁ c₂ l) = l ∧
    c₂ * mon a₂ b₂ (solX a₁ b₁ a₂ b₂ c₁ c₂ l) (solY a₁ b₁ a₂ b₂ c₁ c₂ l) = 1 - l := by
  rw [mon_sol hc₁ hc₂ h0 h1, mon_sol hc₁ hc₂ h0 h1]
  have e1 : expα a₁ b₁ a₂ b₂ a₁ b₁ = 1 := by rw [expα, div_eq_one_iff_eq hD]; ring
  have e2 : expβ a₁ b₁ a₂ b₂ a₁ b₁ = 0 := by rw [expβ]; ring
  have e3 : expα a₁ b₁ a₂ b₂ a₂ b₂ = 0 := by rw [expα]; ring
  have e4 : expβ a₁ b₁ a₂ b₂ a₂ b₂ = 1 := by rw [expβ, div_eq_one_iff_eq hD]; ring
  rw [e1, e2, e3, e4]
  simp only [mon, rpow_one, rpow_zero]
  constructor <;> field_simp

/-- Inverting two monomials with independent exponent vectors `(a₁, b₁)`, `(a₂, b₂)`. -/
theorem mon_inv (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mon (b₂ / (a₁ * b₂ - a₂ * b₁)) (-b₁ / (a₁ * b₂ - a₂ * b₁)) (mon a₁ b₁ x y) (mon a₂ b₂ x y)
      = x ∧
    mon (-a₂ / (a₁ * b₂ - a₂ * b₁)) (a₁ / (a₁ * b₂ - a₂ * b₁)) (mon a₁ b₁ x y) (mon a₂ b₂ x y)
      = y := by
  constructor
  · change mon a₁ b₁ x y ^ _ * mon a₂ b₂ x y ^ _ = x
    rw [mon_mon hx hy,
      show a₁ * (b₂ / (a₁ * b₂ - a₂ * b₁)) + a₂ * (-b₁ / (a₁ * b₂ - a₂ * b₁)) = 1 by
        rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hD]; ring,
      show b₁ * (b₂ / (a₁ * b₂ - a₂ * b₁)) + b₂ * (-b₁ / (a₁ * b₂ - a₂ * b₁)) = 0 by ring]
    simp [mon]
  · change mon a₁ b₁ x y ^ _ * mon a₂ b₂ x y ^ _ = y
    rw [mon_mon hx hy,
      show a₁ * (-a₂ / (a₁ * b₂ - a₂ * b₁)) + a₂ * (a₁ / (a₁ * b₂ - a₂ * b₁)) = 0 by ring,
      show b₁ * (-a₂ / (a₁ * b₂ - a₂ * b₁)) + b₂ * (a₁ / (a₁ * b₂ - a₂ * b₁)) = 1 by
        rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hD]; ring]
    simp [mon]

/-- Conversely, every positive solution of the first equation is the solution for
`λ = c₁ x^{a₁} y^{b₁}`. -/
theorem eq_sol (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : c₁ * mon a₁ b₁ x y + c₂ * mon a₂ b₂ x y = 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    solX a₁ b₁ a₂ b₂ c₁ c₂ (c₁ * mon a₁ b₁ x y) = x ∧
    solY a₁ b₁ a₂ b₂ c₁ c₂ (c₁ * mon a₁ b₁ x y) = y := by
  have hA : c₁ * mon a₁ b₁ x y / c₁ = mon a₁ b₁ x y := by field_simp
  have hB : (1 - c₁ * mon a₁ b₁ x y) / c₂ = mon a₂ b₂ x y := by
    rw [show 1 - c₁ * mon a₁ b₁ x y = c₂ * mon a₂ b₂ x y by linarith]; field_simp
  simp only [solX, solY, hA, hB]
  exact mon_inv hD hx hy

variable (a₁ b₁ a₂ b₂ c₁ c₂) in
/-- The positive solutions of the system
`c₁ x^{a₁} y^{b₁} + c₂ x^{a₂} y^{b₂} = 1`, `d₁ x^{p₁} y^{q₁} + d₂ x^{p₂} y^{q₂} = 1`. -/
def Sol (d₁ p₁ q₁ d₂ p₂ q₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ c₁ * mon a₁ b₁ z.1 z.2 + c₂ * mon a₂ b₂ z.1 z.2 = 1 ∧
    d₁ * mon p₁ q₁ z.1 z.2 + d₂ * mon p₂ q₂ z.1 z.2 = 1}

variable (a₁ b₁ a₂ b₂ c₁ c₂) in
/-- The reduced function `f` of the system. -/
noncomputable def fSys (d₁ p₁ q₁ d₂ p₂ q₂ : ℝ) : ℝ → ℝ :=
  f (expα a₁ b₁ a₂ b₂ p₁ q₁) (expβ a₁ b₁ a₂ b₂ p₁ q₁) (expα a₁ b₁ a₂ b₂ p₂ q₂)
    (expβ a₁ b₁ a₂ b₂ p₂ q₂) (coef a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁) (coef a₁ b₁ a₂ b₂ c₁ c₂ d₂ p₂ q₂)

/-- **The reduction** (Section 2 of the paper).  If the exponent vectors of the first equation
are linearly independent, then `(x, y) ↦ λ = c₁ x^{a₁} y^{b₁}` is a bijection from the positive
solutions of the system onto the zeros of `f` in `(0,1)`. -/
theorem reduction (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (d₁ p₁ q₁ d₂ p₂ q₂ : ℝ) :
    BijOn (fun z : ℝ × ℝ => c₁ * mon a₁ b₁ z.1 z.2) (Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂)
      {l | 0 < l ∧ l < 1 ∧ fSys a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂ l = 0} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hy, h1, h2⟩
    have hm₁ := mon_pos a₁ b₁ hx hy
    have hm₂ := mon_pos a₂ b₂ hx hy
    have hl0 : 0 < c₁ * mon a₁ b₁ x y := mul_pos hc₁ hm₁
    have hl1 : c₁ * mon a₁ b₁ x y < 1 := by nlinarith
    obtain ⟨ex, ey⟩ := eq_sol hD hx hy h1 hc₁ hc₂
    refine ⟨hl0, hl1, ?_⟩
    simp only [fSys, f]
    rw [← term_sol hc₁ hc₂ hl0 hl1, ← term_sol hc₁ hc₂ hl0 hl1, ex, ey]
    linarith
  · rintro ⟨x, y⟩ ⟨hx, hy, h1, -⟩ ⟨x', y'⟩ ⟨hx', hy', h1', -⟩ he
    obtain ⟨ex, ey⟩ := eq_sol hD hx hy h1 hc₁ hc₂
    obtain ⟨ex', ey'⟩ := eq_sol hD hx' hy' h1' hc₁ hc₂
    simp only at ex ey ex' ey' he
    rw [he] at ex ey
    exact Prod.ext (ex.symm.trans ex') (ey.symm.trans ey')
  · rintro l ⟨h0, h1, hf⟩
    obtain ⟨hx, hy⟩ := sol_pos (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) hc₁ hc₂ h0 h1
    obtain ⟨e1, e2⟩ := first_sol hD hc₁ hc₂ h0 h1
    refine ⟨(solX a₁ b₁ a₂ b₂ c₁ c₂ l, solY a₁ b₁ a₂ b₂ c₁ c₂ l), ⟨hx, hy, by linarith, ?_⟩, e1⟩
    simp only [fSys, f] at hf
    rw [term_sol hc₁ hc₂ h0 h1, term_sol hc₁ hc₂ h0 h1]
    linarith

/-- The number of positive solutions equals the number of zeros of `f` in `(0,1)`. -/
theorem encard_sol (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (d₁ p₁ q₁ d₂ p₂ q₂ : ℝ) :
    (Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂).encard =
      {l | 0 < l ∧ l < 1 ∧ fSys a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂ l = 0}.encard := by
  have h := reduction hD hc₁ hc₂ d₁ p₁ q₁ d₂ p₂ q₂
  rw [← h.image_eq, h.injOn.encard_image]

/-- Every bound for `f` is a bound for the system. -/
theorem encard_sol_le (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {d₁ p₁ q₁ d₂ p₂ q₂ : ℝ} {n : ℕ} (h : ZerosLE (fSys a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂) n) :
    (Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂).encard ≤ n := by
  rw [encard_sol hD hc₁ hc₂]; exact h.encard_le

/-- **Two trinomials, independent case**: if the exponent vectors of the first equation are
linearly independent and the system has finitely many positive solutions, then it has at most
five. -/
theorem sol_le_five (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {d₁ p₁ q₁ d₂ p₂ q₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hfin : (Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂).Finite) :
    (Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂).encard ≤ 5 := by
  by_cases hf : ∃ x, 0 < x ∧ x < 1 ∧ fSys a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂ x ≠ 0
  · exact encard_sol_le hD hc₁ hc₂
      (zerosLE_five (coef_pos hc₁ hc₂ hd₁ _ _) (coef_pos hc₁ hc₂ hd₂ _ _) hf)
  · -- `f` vanishes on `(0,1)`, so there are infinitely many solutions
    push Not at hf
    exfalso
    have hZ : {l | 0 < l ∧ l < 1 ∧ fSys a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂ l = 0} = Ioo 0 1 := by
      ext l; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hf l h.1 h.2⟩⟩
    have h := encard_sol hD hc₁ hc₂ d₁ p₁ q₁ d₂ p₂ q₂
    rw [hZ, (Ioo_infinite (by norm_num : (0:ℝ) < 1)).encard_eq] at h
    exact hfin.encard_lt_top.ne h

/-! ## Dependent exponent vectors -/

/-- `X^r = s_{r,-r}(λ)` for `λ = X/(1+X)`. -/
theorem s_balanced {X : ℝ} (hX : 0 < X) (r : ℝ) : s r (-r) (X / (1 + X)) = X ^ r := by
  set l := X / (1 + X) with hldef
  have h1 : 1 - l = 1 / (1 + X) := by rw [hldef]; field_simp; ring
  have hl0 : 0 < 1 - l := by rw [h1]; positivity
  have hlX : X * (1 - l) = l := by rw [h1, hldef]; field_simp
  calc s r (-r) l = (X * (1 - l)) ^ r * (1 - l) ^ (-r) := by rw [hlX]; rfl
    _ = X ^ r * (1 - l) ^ (r + -r) := by rw [mul_rpow hX.le hl0.le, rpow_add hl0]; ring
    _ = X ^ r := by simp

theorem increasingW_or_decreasingW {r : ℝ} (hr : r ≠ 0) :
    IncreasingW r (-r) ∨ DecreasingW r (-r) := by
  rcases lt_or_gt_of_ne hr with h | h
  · exact Or.inr ⟨h.le, by linarith, by linarith⟩
  · exact Or.inl ⟨h.le, by linarith, by linarith⟩

theorem zerosLE_same_balanced {r k : ℝ} (hr : r ≠ 0) (hk : 0 < k) :
    ZerosLE (f r (-r) r (-r) k k) 1 := by
  obtain ⟨ia, ia', -⟩ := table_all (α₁ := r) (β₁ := -r) (α₂ := r) (β₂ := -r) hk hk
  rcases increasingW_or_decreasingW hr with h | h
  · exact ia h h
  · exact ia' h h

/-- `Z(c₁ s_{r₁,-r₁} + c₂ s_{r₂,-r₂} - 1) ≤ 2` unless `r₁ = r₂ = 0`. -/
theorem zerosLE_balanced {r₁ r₂ c₁ c₂ : ℝ} (hr : r₁ ≠ 0 ∨ r₂ ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ZerosLE (f r₁ (-r₁) r₂ (-r₂) c₁ c₂) 2 := by
  by_cases h₁ : r₁ = 0 <;> by_cases h₂ : r₂ = 0
  · exact absurd hr (by simp [h₁, h₂])
  · subst h₁; rw [neg_zero, f_swap]
    exact zerosLE_const_of (fun _ hk => (zerosLE_same_balanced h₂ hk).mono (by norm_num)) hc₂
  · subst h₂; rw [neg_zero]
    exact zerosLE_const_of (fun _ hk => (zerosLE_same_balanced h₁ hk).mono (by norm_num)) hc₁
  · obtain ⟨ia, ia', -, -, -, id, -⟩ :=
      table_all (α₁ := r₁) (β₁ := -r₁) (α₂ := r₂) (β₂ := -r₂) hc₁ hc₂
    obtain ⟨-, -, -, -, -, jd, -⟩ :=
      table_all (α₁ := r₂) (β₁ := -r₂) (α₂ := r₁) (β₂ := -r₁) hc₂ hc₁
    rcases increasingW_or_decreasingW h₁ with s₁ | s₁ <;>
      rcases increasingW_or_decreasingW h₂ with s₂ | s₂
    · exact (ia s₁ s₂).mono (by norm_num)
    · exact (jd s₂ s₁ (by nlinarith)).swap
    · exact id s₁ s₂ (by nlinarith)
    · exact (ia' s₁ s₂).mono (by norm_num)

/-- A trinomial in one variable: `c₁ X^{r₁} + c₂ X^{r₂} = 1` has at most two positive solutions
unless `r₁ = r₂ = 0`. -/
theorem encard_one_var {r₁ r₂ c₁ c₂ : ℝ} (hr : r₁ ≠ 0 ∨ r₂ ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    {X : ℝ | 0 < X ∧ c₁ * X ^ r₁ + c₂ * X ^ r₂ = 1}.encard ≤ 2 := by
  have hsub : {X : ℝ | 0 < X ∧ c₁ * X ^ r₁ + c₂ * X ^ r₂ = 1} ⊆
      (fun l => l / (1 - l)) '' {l | 0 < l ∧ l < 1 ∧ f r₁ (-r₁) r₂ (-r₂) c₁ c₂ l = 0} := by
    rintro X ⟨hX, hE⟩
    refine ⟨X / (1 + X), ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_⟩, ?_⟩
    · simp only [f, s_balanced hX]; linarith
    · have : (1 + X) ≠ 0 := by positivity
      simp only; field_simp; ring
  exact (encard_le_encard hsub).trans ((encard_image_le _ _).trans
    (zerosLE_balanced hr hc₁ hc₂).encard_le)

theorem mon_smul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r e₁ e₂ : ℝ) :
    mon (r * e₁) (r * e₂) x y = mon e₁ e₂ x y ^ r := by
  simp only [mon]
  rw [mul_rpow (rpow_nonneg hx.le _) (rpow_nonneg hy.le _), ← rpow_mul hx.le, ← rpow_mul hy.le,
    mul_comm r, mul_comm r]

/-- Two dependent vectors, not both zero, are multiples of one nonzero vector. -/
theorem dep_vec {a₁ b₁ a₂ b₂ : ℝ} (hD : a₁ * b₂ - a₂ * b₁ = 0)
    (hne : ¬ (a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0)) :
    ∃ e₁ e₂ r₁ r₂ : ℝ, (e₁ ≠ 0 ∨ e₂ ≠ 0) ∧ (r₁ ≠ 0 ∨ r₂ ≠ 0) ∧
      a₁ = r₁ * e₁ ∧ b₁ = r₁ * e₂ ∧ a₂ = r₂ * e₁ ∧ b₂ = r₂ * e₂ := by
  by_cases ha : a₁ ≠ 0
  · refine ⟨a₁, b₁, 1, a₂ / a₁, Or.inl ha, Or.inl one_ne_zero, by ring, by ring, by field_simp, ?_⟩
    field_simp; linarith
  by_cases hb : b₁ ≠ 0
  · push Not at ha
    refine ⟨a₁, b₁, 1, b₂ / b₁, Or.inr hb, Or.inl one_ne_zero, by ring, by ring, ?_, by field_simp⟩
    subst ha
    have : a₂ = 0 := by
      rcases mul_eq_zero.mp (show a₂ * b₁ = 0 by linarith) with h | h
      · exact h
      · exact absurd h hb
    simp [this]
  push Not at ha hb
  refine ⟨a₂, b₂, 0, 1, ?_, Or.inr one_ne_zero, by simp [ha], by simp [hb], by ring, by ring⟩
  by_contra h; push Not at h; exact hne ⟨ha, hb, h.1, h.2⟩

/-- Two dependent vectors have a common nonzero normal vector. -/
theorem exists_perp {a₁ b₁ a₂ b₂ : ℝ} (hD : a₁ * b₂ - a₂ * b₁ = 0) :
    ∃ w₁ w₂ : ℝ, (w₁ ≠ 0 ∨ w₂ ≠ 0) ∧ a₁ * w₁ + b₁ * w₂ = 0 ∧ a₂ * w₁ + b₂ * w₂ = 0 := by
  by_cases h : a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h.1], by simp [h.2.2.1]⟩
  obtain ⟨e₁, e₂, r₁, r₂, he, -, rfl, rfl, rfl, rfl⟩ := dep_vec hD h
  exact ⟨-e₂, e₁, he.symm.imp neg_ne_zero.mpr id, by ring, by ring⟩

/-- Moving along `(x e^{τ w₁}, y e^{τ w₂})`. -/
theorem mon_flow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b w₁ w₂ τ : ℝ) :
    mon a b (x * exp (τ * w₁)) (y * exp (τ * w₂)) = mon a b x y * exp (τ * (a * w₁ + b * w₂)) := by
  simp only [mon]
  rw [mul_rpow hx.le (exp_pos _).le, mul_rpow hy.le (exp_pos _).le, ← exp_mul, ← exp_mul,
    show τ * (a * w₁ + b * w₂) = τ * w₁ * a + τ * w₂ * b by ring, exp_add]
  ring

/-- If all four exponent vectors have a common nonzero normal vector, a finite set of positive
solutions is empty. -/
theorem sol_empty_of_perp {d₁ p₁ q₁ d₂ p₂ q₂ w₁ w₂ : ℝ} (hw : w₁ ≠ 0 ∨ w₂ ≠ 0)
    (h₁ : a₁ * w₁ + b₁ * w₂ = 0) (h₂ : a₂ * w₁ + b₂ * w₂ = 0)
    (h₃ : p₁ * w₁ + q₁ * w₂ = 0) (h₄ : p₂ * w₁ + q₂ * w₂ = 0)
    (hfin : (Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂).Finite) :
    Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂ = ∅ := by
  by_contra hne
  obtain ⟨⟨x, y⟩, hx, hy, e1, e2⟩ := Set.nonempty_iff_ne_empty.mpr hne
  simp only at hx hy e1 e2
  let g : ℝ → ℝ × ℝ := fun τ => (x * exp (τ * w₁), y * exp (τ * w₂))
  have hg : Function.Injective g := by
    intro τ τ' he
    simp only [g, Prod.mk.injEq] at he
    have e₁ := exp_injective (mul_left_cancel₀ hx.ne' he.1)
    have e₂ := exp_injective (mul_left_cancel₀ hy.ne' he.2)
    rcases hw with hw | hw
    · exact mul_right_cancel₀ hw e₁
    · exact mul_right_cancel₀ hw e₂
  refine Set.infinite_of_injective_forall_mem hg (fun τ => ?_) hfin
  refine ⟨by positivity, by positivity, ?_, ?_⟩ <;>
    simp only [g, mon_flow hx hy, h₁, h₂, h₃, h₄, mul_zero, exp_zero, mul_one] <;> assumption

/-- **Dependent case**: if the exponent vectors of both equations are linearly dependent and
there are finitely many positive solutions, then there are at most four. -/
theorem sol_le_four_dep {d₁ p₁ q₁ d₂ p₂ q₂ : ℝ} (hD : a₁ * b₂ - a₂ * b₁ = 0)
    (hD' : p₁ * q₂ - p₂ * q₁ = 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hfin : (Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂).Finite) :
    (Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂).encard ≤ 4 := by
  -- the first equation has no exponents
  by_cases hu : a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0
  · obtain ⟨w₁, w₂, hw, h₃, h₄⟩ := exists_perp hD'
    rw [sol_empty_of_perp hw (by simp [hu.1, hu.2.1]) (by simp [hu.2.2.1, hu.2.2.2]) h₃ h₄ hfin]
    simp
  -- the second equation has no exponents
  by_cases hp : p₁ = 0 ∧ q₁ = 0 ∧ p₂ = 0 ∧ q₂ = 0
  · obtain ⟨w₁, w₂, hw, h₁, h₂⟩ := exists_perp hD
    rw [sol_empty_of_perp hw h₁ h₂ (by simp [hp.1, hp.2.1]) (by simp [hp.2.2.1, hp.2.2.2]) hfin]
    simp
  obtain ⟨e₁, e₂, r₁, r₂, he, hr, rfl, rfl, rfl, rfl⟩ := dep_vec hD hu
  obtain ⟨e₁', e₂', t₁, t₂, he', ht, rfl, rfl, rfl, rfl⟩ := dep_vec hD' hp
  by_cases hE : e₁ * e₂' - e₁' * e₂ = 0
  · -- all exponent vectors are parallel
    rw [sol_empty_of_perp (w₁ := -e₂) (w₂ := e₁) (he.symm.imp neg_ne_zero.mpr id)
      (by ring) (by ring) (by linear_combination t₁ * hE) (by linear_combination t₂ * hE) hfin]
    simp
  -- otherwise `(X, Y) = (x^{e₁} y^{e₂}, x^{e₁'} y^{e₂'})` are new coordinates
  let T₁ := {X : ℝ | 0 < X ∧ c₁ * X ^ r₁ + c₂ * X ^ r₂ = 1}
  let T₂ := {Y : ℝ | 0 < Y ∧ d₁ * Y ^ t₁ + d₂ * Y ^ t₂ = 1}
  let g : ℝ × ℝ → ℝ × ℝ := fun z => (mon e₁ e₂ z.1 z.2, mon e₁' e₂' z.1 z.2)
  have hmaps : g '' Sol (r₁ * e₁) (r₁ * e₂) (r₂ * e₁) (r₂ * e₂) c₁ c₂ d₁ (t₁ * e₁') (t₁ * e₂') d₂
      (t₂ * e₁') (t₂ * e₂') ⊆ T₁ ×ˢ T₂ := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy, h1, h2⟩, rfl⟩
    simp only [mon_smul hx hy] at h1 h2
    exact ⟨⟨mon_pos _ _ hx hy, h1⟩, ⟨mon_pos _ _ hx hy, h2⟩⟩
  have hinj : InjOn g (Sol (r₁ * e₁) (r₁ * e₂) (r₂ * e₁) (r₂ * e₂) c₁ c₂ d₁ (t₁ * e₁')
      (t₁ * e₂') d₂ (t₂ * e₁') (t₂ * e₂')) := by
    rintro ⟨x, y⟩ ⟨hx, hy, -⟩ ⟨x', y'⟩ ⟨hx', hy', -⟩ hxy
    simp only [g, Prod.mk.injEq] at hxy hx hy hx' hy'
    have hE' : e₁ * e₂' - e₁' * e₂ ≠ 0 := hE
    obtain ⟨ix, iy⟩ := mon_inv hE' hx hy
    obtain ⟨ix', iy'⟩ := mon_inv hE' hx' hy'
    rw [hxy.1, hxy.2] at ix iy
    exact Prod.ext (ix.symm.trans ix') (iy.symm.trans iy')
  calc _ = (g '' _).encard := hinj.encard_image.symm
    _ ≤ (T₁ ×ˢ T₂).encard := encard_le_encard hmaps
    _ = T₁.encard * T₂.encard := encard_prod
    _ ≤ 2 * 2 := mul_le_mul' (encard_one_var hr hc₁ hc₂) (encard_one_var ht hd₁ hd₂)
    _ = 4 := by norm_num

theorem sol_swap (d₁ p₁ q₁ d₂ p₂ q₂ : ℝ) :
    Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂ = Sol p₁ q₁ p₂ q₂ d₁ d₂ c₁ a₁ b₁ c₂ a₂ b₂ := by
  ext z; simp only [Sol, mem_ofPred_eq]; tauto

/-- **Two trinomials** (Theorem of Li, Rojas and Wang): a system
`c₁ x^{a₁} y^{b₁} + c₂ x^{a₂} y^{b₂} = 1`, `d₁ x^{p₁} y^{q₁} + d₂ x^{p₂} y^{q₂} = 1` with positive
coefficients and real exponents has at most five positive solutions, if it has finitely many. -/
theorem two_trinomials {d₁ p₁ q₁ d₂ p₂ q₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hfin : (Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂).Finite) :
    (Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂).encard ≤ 5 := by
  by_cases hD : a₁ * b₂ - a₂ * b₁ = 0
  · by_cases hD' : p₁ * q₂ - p₂ * q₁ = 0
    · exact (sol_le_four_dep hD hD' hc₁ hc₂ hd₁ hd₂ hfin).trans (by norm_num)
    · rw [sol_swap] at hfin ⊢
      exact sol_le_five hD' hd₁ hd₂ hc₁ hc₂ hfin
  · exact sol_le_five hD hc₁ hc₂ hd₁ hd₂ hfin

/-! ## Trinomial equations with arbitrary real coefficients -/

/-- A trinomial `∑ kᵢ x^{aᵢ} y^{bᵢ}` with real coefficients and real exponents. -/
structure Trinomial where
  /-- the coefficients -/
  k : Fin 3 → ℝ
  /-- the exponents of `x` -/
  a : Fin 3 → ℝ
  /-- the exponents of `y` -/
  b : Fin 3 → ℝ

/-- The value of a trinomial at `(x, y)`. -/
noncomputable def Trinomial.eval (P : Trinomial) (x y : ℝ) : ℝ :=
  ∑ i, P.k i * mon (P.a i) (P.b i) x y

theorem mon_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b c d : ℝ) :
    mon (a - c) (b - d) x y = mon a b x y / mon c d x y := by
  simp only [mon, rpow_sub hx, rpow_sub hy]; field_simp

theorem neg_div_pos {k k' : ℝ} (h : k * k' < 0) : 0 < -k / k' := by
  have hk' : k' ≠ 0 := by rintro rfl; simp at h
  rw [show -k / k' = -(k * k') / (k' * k') by field_simp]
  exact div_pos (by linarith) (mul_self_pos.mpr hk')

/-- Dividing by the term of the other sign. -/
theorem normal_form {k₁ k₂ k₃ : ℝ} (h₁ : k₁ * k₃ < 0) (h₂ : k₂ * k₃ < 0) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    k₁ * mon a₁ b₁ x y + k₂ * mon a₂ b₂ x y + k₃ * mon a₃ b₃ x y = 0 ↔
      -k₁ / k₃ * mon (a₁ - a₃) (b₁ - b₃) x y + -k₂ / k₃ * mon (a₂ - a₃) (b₂ - b₃) x y = 1 := by
  have hk₃ : k₃ ≠ 0 := by rintro rfl; simp at h₁
  have hm := mon_pos a₃ b₃ hx hy
  rw [mon_sub hx hy, mon_sub hx hy]
  constructor <;> intro h
  · field_simp; linarith
  · field_simp at h; linarith

/-- A trinomial equation with nonzero coefficients either has no positive solution or can be
written as `c₁ x^{a₁} y^{b₁} + c₂ x^{a₂} y^{b₂} = 1` with `c₁, c₂ > 0`. -/
theorem Trinomial.normal (P : Trinomial) (hP : ∀ i, P.k i ≠ 0) :
    (∀ x y, 0 < x → 0 < y → P.eval x y ≠ 0) ∨
    ∃ c₁ a₁ b₁ c₂ a₂ b₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x y, 0 < x → 0 < y →
      (P.eval x y = 0 ↔ c₁ * mon a₁ b₁ x y + c₂ * mon a₂ b₂ x y = 1) := by
  have e : ∀ x y, P.eval x y = P.k 0 * mon (P.a 0) (P.b 0) x y +
      P.k 1 * mon (P.a 1) (P.b 1) x y + P.k 2 * mon (P.a 2) (P.b 2) x y := fun x y => by
    simp [Trinomial.eval, Fin.sum_univ_three]
  -- the term of the other sign is the third one
  have single : ∀ {i j l : Fin 3}, P.k i * P.k l < 0 → P.k j * P.k l < 0 →
      (∀ x y, P.eval x y = P.k i * mon (P.a i) (P.b i) x y + P.k j * mon (P.a j) (P.b j) x y +
        P.k l * mon (P.a l) (P.b l) x y) →
      ∃ c₁ a₁ b₁ c₂ a₂ b₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x y, 0 < x → 0 < y →
        (P.eval x y = 0 ↔ c₁ * mon a₁ b₁ x y + c₂ * mon a₂ b₂ x y = 1) :=
    fun h₁ h₂ he => ⟨_, _, _, _, _, _, neg_div_pos h₁, neg_div_pos h₂,
      fun x y hx hy => by rw [he]; exact normal_form h₁ h₂ hx hy _ _ _ _ _ _⟩
  -- all terms of one sign: no positive solution
  have same : (∀ i, 0 < P.k i) ∨ (∀ i, P.k i < 0) → ∀ x y, 0 < x → 0 < y → P.eval x y ≠ 0 := by
    rintro (h | h) x y hx hy <;> rw [e]
    · have := mul_pos (h 0) (mon_pos (P.a 0) (P.b 0) hx hy)
      have := mul_pos (h 1) (mon_pos (P.a 1) (P.b 1) hx hy)
      have := mul_pos (h 2) (mon_pos (P.a 2) (P.b 2) hx hy)
      linarith
    · have := mul_neg_of_neg_of_pos (h 0) (mon_pos (P.a 0) (P.b 0) hx hy)
      have := mul_neg_of_neg_of_pos (h 1) (mon_pos (P.a 1) (P.b 1) hx hy)
      have := mul_neg_of_neg_of_pos (h 2) (mon_pos (P.a 2) (P.b 2) hx hy)
      linarith
  rcases (hP 0).lt_or_gt with a | a <;> rcases (hP 1).lt_or_gt with b | b <;>
    rcases (hP 2).lt_or_gt with c | c
  · exact Or.inl (same (Or.inr fun i => by fin_cases i <;> assumption))
  · exact Or.inr (single (mul_neg_of_neg_of_pos a c) (mul_neg_of_neg_of_pos b c) e)
  · exact Or.inr (single (i := 0) (j := 2) (l := 1) (mul_neg_of_neg_of_pos a b)
      (mul_neg_of_neg_of_pos c b) fun x y => by rw [e]; ring)
  · exact Or.inr (single (i := 1) (j := 2) (l := 0) (mul_neg_of_pos_of_neg b a)
      (mul_neg_of_pos_of_neg c a) fun x y => by rw [e]; ring)
  · exact Or.inr (single (i := 1) (j := 2) (l := 0) (mul_neg_of_neg_of_pos b a)
      (mul_neg_of_neg_of_pos c a) fun x y => by rw [e]; ring)
  · exact Or.inr (single (i := 0) (j := 2) (l := 1) (mul_neg_of_pos_of_neg a b)
      (mul_neg_of_pos_of_neg c b) fun x y => by rw [e]; ring)
  · exact Or.inr (single (mul_neg_of_pos_of_neg a c) (mul_neg_of_pos_of_neg b c) e)
  · exact Or.inl (same (Or.inl fun i => by fin_cases i <;> assumption))

/-- **Two trinomials** (Theorem 4 of the paper, first statement): two trinomial equations in two
variables with nonzero real coefficients and real exponents have at most five positive
solutions, if they have finitely many. -/
theorem two_trinomials_general (P Q : Trinomial) (hP : ∀ i, P.k i ≠ 0) (hQ : ∀ i, Q.k i ≠ 0)
    (hfin : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ P.eval z.1 z.2 = 0 ∧ Q.eval z.1 z.2 = 0}.Finite) :
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ P.eval z.1 z.2 = 0 ∧ Q.eval z.1 z.2 = 0}.encard ≤ 5 := by
  rcases P.normal hP with hP0 | ⟨c₁, a₁, b₁, c₂, a₂, b₂, hc₁, hc₂, hPe⟩
  · rw [show {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ P.eval z.1 z.2 = 0 ∧ Q.eval z.1 z.2 = 0} = ∅ by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hP0 _ _ h.1 h.2.1 h.2.2.1]
    simp
  rcases Q.normal hQ with hQ0 | ⟨d₁, p₁, q₁, d₂, p₂, q₂, hd₁, hd₂, hQe⟩
  · rw [show {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ P.eval z.1 z.2 = 0 ∧ Q.eval z.1 z.2 = 0} = ∅ by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hQ0 _ _ h.1 h.2.1 h.2.2.2]
    simp
  have hS : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ P.eval z.1 z.2 = 0 ∧ Q.eval z.1 z.2 = 0} =
      Sol a₁ b₁ a₂ b₂ c₁ c₂ d₁ p₁ q₁ d₂ p₂ q₂ := by
    ext ⟨x, y⟩
    simp only [Sol, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hy, h1, h2⟩
      exact ⟨hx, hy, (hPe x y hx hy).mp h1, (hQe x y hx hy).mp h2⟩
    · rintro ⟨hx, hy, h1, h2⟩
      exact ⟨hx, hy, (hPe x y hx hy).mpr h1, (hQe x y hx hy).mpr h2⟩
  rw [hS] at hfin ⊢
  exact two_trinomials hc₁ hc₂ hd₁ hd₂ hfin

/-! ## Systems with five positive solutions -/

/-- The reduced function of the system `x⁵/y + a y = 1`, `y⁵/x + b x = 1`, `a = b = 174/125`. -/
theorem paper_fSys : fSys 5 (-1) 0 1 1 (174/125) 1 (-1) 5 (174/125) 1 0 =
    f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((174/125 : ℝ) ^ (4/5 : ℝ))
      ((174/125 : ℝ) ^ (-24/5 : ℝ)) := by
  rw [f_swap]
  have ha : (174/125 : ℝ) ^ (4/5 : ℝ) = 174/125 * (174/125 : ℝ) ^ (-1/5 : ℝ) := by
    rw [show (4/5 : ℝ) = 1 + -1/5 by norm_num, rpow_add (by norm_num), rpow_one]
  rw [ha]
  simp only [fSys, coef, expα, expβ]
  norm_num

/-- The system `x⁵/y + a y = 1`, `y⁵/x + b x = 1` with `a = b = 174/125 = 1.392` has at least
five positive solutions. -/
theorem paper_system_five :
    5 ≤ (Sol 5 (-1) 0 1 1 (174/125) 1 (-1) 5 (174/125) 1 0).encard := by
  obtain ⟨t, ht, hz⟩ := example_paper_five
  rw [encard_sol (by norm_num) (by norm_num) (by norm_num), paper_fSys]
  calc (5 : ℕ∞) = (t : Set ℝ).encard := by rw [encard_coe_eq_coe_finsetCard, ht]; rfl
    _ ≤ _ := encard_le_encard fun x hx => hz x hx

/-- The system has exactly five positive solutions: its reduced function does not vanish
identically (`f_vanishes_iff`), so it has at most five zeros. -/
theorem paper_system_exactly_five :
    (Sol 5 (-1) 0 1 1 (174/125) 1 (-1) 5 (174/125) 1 0).encard = 5 := by
  have hγ₁ : 0 < (174/125 : ℝ) ^ (4/5 : ℝ) := by positivity
  have hγ₂ : 0 < (174/125 : ℝ) ^ (-24/5 : ℝ) := by positivity
  have hne : ∃ x, 0 < x ∧ x < 1 ∧ f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ)
      ((174/125 : ℝ) ^ (4/5 : ℝ)) ((174/125 : ℝ) ^ (-24/5 : ℝ)) x ≠ 0 := by
    by_contra h
    push Not at h
    have := ((f_vanishes_iff (by norm_num) (by norm_num) hγ₁ hγ₂).mp h).1
    norm_num at this
  have h5 : (Sol 5 (-1) 0 1 1 (174/125) 1 (-1) 5 (174/125) 1 0).encard ≤ ((5 : ℕ) : ℕ∞) :=
    encard_sol_le (by norm_num) (by norm_num) (by norm_num)
      (by rw [paper_fSys]; exact zerosLE_five hγ₁ hγ₂ hne)
  exact le_antisymm (by exact_mod_cast h5) paper_system_five

/-- The system of the fewnomials paper, written with real powers: `x⁵/y + a y = 1`,
`y⁵/x + a x = 1` with `a = 174/125 = 1.392` has exactly five positive solutions. -/
theorem paper_system_five_solutions :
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

/-! ### A polynomial system of degree five

For positive `x`, `y`, dividing `10 x⁵ + 7 y² - 4 y = 0` by `4 y` and `10 y⁵ + 7 x² - 4 x = 0`
by `4 x` gives the system `c x⁵/y + a y = 1`, `c y⁵/x + a x = 1` with `c = 5/2`, `a = 7/4`. With
`λ = c x⁵/y` the reduced function is
`f = a^(4/5) c^(-1/5) s_(1/5,1/5) + c^(6/5) a^(-24/5) s_(-1/5,24/5) - 1`, with coefficients
`≈ 1.30269` and `≈ 0.20462`, a hump plus a decreasing term (row (g) of the table, reflected);
`example_polynomial_five` gives its five zeros. -/

/-- For positive `y`, `c x⁵/y + a y = 1` with `c = 5/2`, `a = 7/4` is `10 x⁵ + 7 y² - 4 y = 0`. -/
theorem polynomial_eq_iff {x y : ℝ} (hy : 0 < y) :
    5/2 * mon 5 (-1) x y + 7/4 * mon 0 1 x y = 1 ↔ 10 * x ^ 5 + 7 * y ^ 2 - 4 * y = 0 := by
  have h : 5/2 * mon 5 (-1) x y + 7/4 * mon 0 1 x y - 1 =
      (10 * x ^ 5 + 7 * y ^ 2 - 4 * y) / (4 * y) := by
    simp only [mon, rpow_neg_one, rpow_zero, rpow_one, one_mul]
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast]
    field_simp
    ring
  rw [← sub_eq_zero, h, div_eq_zero_iff]
  simp [hy.ne']

/-- The positive solutions of the polynomial system are those of
`c x⁵/y + a y = 1`, `c y⁵/x + a x = 1`, `c = 5/2`, `a = 7/4`. -/
theorem polynomial_system_eq_sol :
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ 10 * z.1 ^ 5 + 7 * z.2 ^ 2 - 4 * z.2 = 0 ∧
      10 * z.2 ^ 5 + 7 * z.1 ^ 2 - 4 * z.1 = 0} =
    Sol 5 (-1) 0 1 (5/2) (7/4) (5/2) (-1) 5 (7/4) 1 0 := by
  ext ⟨x, y⟩
  have hm : ∀ a b, mon a b x y = mon b a y x := fun _ _ => mul_comm _ _
  simp only [Sol, Set.mem_ofPred_eq, hm (-1) 5, hm 1 0]
  constructor
  · rintro ⟨hx, hy, h1, h2⟩
    exact ⟨hx, hy, (polynomial_eq_iff hy).mpr h1, (polynomial_eq_iff hx).mpr h2⟩
  · rintro ⟨hx, hy, h1, h2⟩
    exact ⟨hx, hy, (polynomial_eq_iff hy).mp h1, (polynomial_eq_iff hx).mp h2⟩

/-- The reduced function of the system `c x⁵/y + a y = 1`, `c y⁵/x + a x = 1`, `c = 5/2`,
`a = 7/4`. -/
theorem polynomial_fSys : fSys 5 (-1) 0 1 (5/2) (7/4) (5/2) (-1) 5 (7/4) 1 0 =
    f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ) ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ))
      ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ)) := by
  rw [f_swap]
  have ha : (7/4 : ℝ) ^ (4/5 : ℝ) = 7/4 * (7/4 : ℝ) ^ (-1/5 : ℝ) := by
    rw [show (4/5 : ℝ) = 1 + -1/5 by norm_num, rpow_add (by norm_num), rpow_one]
  have hc : (5/2 : ℝ) ^ (6/5 : ℝ) = 5/2 * (5/2 : ℝ) ^ (1/5 : ℝ) := by
    rw [show (6/5 : ℝ) = 1 + 1/5 by norm_num, rpow_add (by norm_num), rpow_one]
  rw [ha, hc]
  simp only [fSys, coef, expα, expβ]
  norm_num
  ring_nf

/-- The polynomial system has at least five positive solutions. -/
theorem polynomial_system_five :
    5 ≤ (Sol 5 (-1) 0 1 (5/2) (7/4) (5/2) (-1) 5 (7/4) 1 0).encard := by
  obtain ⟨t, ht, hz⟩ := example_polynomial_five
  rw [encard_sol (by norm_num) (by norm_num) (by norm_num), polynomial_fSys]
  calc (5 : ℕ∞) = (t : Set ℝ).encard := by rw [encard_coe_eq_coe_finsetCard, ht]; rfl
    _ ≤ _ := encard_le_encard fun x hx => hz x hx

/-- **Five positive solutions in degree five.** The system `10 x⁵ + 7 y² - 4 y = 0`,
`10 y⁵ + 7 x² - 4 x = 0` has exactly five positive solutions: at least five by
`polynomial_system_five`, and at most five since its reduced function does not vanish
identically (`f_vanishes_iff`). -/
theorem polynomial_system_exactly_five :
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ 10 * z.1 ^ 5 + 7 * z.2 ^ 2 - 4 * z.2 = 0 ∧
      10 * z.2 ^ 5 + 7 * z.1 ^ 2 - 4 * z.1 = 0}.encard = 5 := by
  rw [polynomial_system_eq_sol]
  have hγ₁ : 0 < (7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ) := by positivity
  have hγ₂ : 0 < (5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ) := by positivity
  have hne : ∃ x, 0 < x ∧ x < 1 ∧ f (1/5 : ℝ) (1/5 : ℝ) (-1/5 : ℝ) (24/5 : ℝ)
      ((7/4 : ℝ) ^ (4/5 : ℝ) * (5/2 : ℝ) ^ (-1/5 : ℝ))
      ((5/2 : ℝ) ^ (6/5 : ℝ) * (7/4 : ℝ) ^ (-24/5 : ℝ)) x ≠ 0 := by
    by_contra h
    push Not at h
    have := ((f_vanishes_iff (by norm_num) (by norm_num) hγ₁ hγ₂).mp h).1
    norm_num at this
  have h5 : (Sol 5 (-1) 0 1 (5/2) (7/4) (5/2) (-1) 5 (7/4) 1 0).encard ≤ ((5 : ℕ) : ℕ∞) :=
    encard_sol_le (by norm_num) (by norm_num) (by norm_num)
      (by rw [polynomial_fSys]; exact zerosLE_five hγ₁ hγ₂ hne)
  exact le_antisymm (by exact_mod_cast h5) polynomial_system_five

end SignChar
