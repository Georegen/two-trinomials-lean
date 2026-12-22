# Two trinomials: a formal proof

This repository accompanies the paper

> S. Müller, G. Regensburger, *Two trinomials revisited: exact bounds for every sign pattern
> of the exponents, formally verified* (preprint in preparation).

It contains a computer-checked proof of the paper's Theorem A (the exact maximum), of
theorems 1–4, and of Propositions 5(a), 5(b), 5(c) and 6, in the proof assistant
[Lean 4](https://lean-lang.org) with the mathematics library
[Mathlib](https://github.com/leanprover-community/mathlib4).

## What is proved

1. **Two trinomials have at most five positive solutions** (Li, Rojas and Wang, 2003). Two
   equations `k₀ x^{a₀} y^{b₀} + k₁ x^{a₁} y^{b₁} + k₂ x^{a₂} y^{b₂} = 0` and
   `l₀ x^{p₀} y^{q₀} + l₁ x^{p₁} y^{q₁} + l₂ x^{p₂} y^{q₂} = 0`, with nonzero real coefficients and
   real exponents, have at most five common solutions with `x, y > 0`, if they have finitely many.
2. **Five is attained, already in degree five**: the polynomial system
   `10 x⁵ + 7 y² − 4 y = 0`, `10 y⁵ + 7 x² − 4 x = 0` has exactly five positive solutions
   (`SignChar.polynomial_system_exactly_five`). The earlier system
   `x⁵/y + 1.392 y = 1`, `y⁵/x + 1.392 x = 1` of the fewnomials paper of Müller and Regensburger
   is also formalized (`SignChar.paper_system_five_solutions`).
3. **Exact bounds for every sign pattern.** After solving the first equation, the second becomes
   `γ₁ t^{α₁}(1−t)^{β₁} + γ₂ t^{α₂}(1−t)^{β₂} = 1` on `0 < t < 1`. Its maximal number of solutions
   is determined for every combination of signs of `α₁, β₁, α₂, β₂` (Theorem 1 of the paper,
   `SignChar.table`), including zero exponents (Theorem 3, `SignChar.table_all`), and every bound
   is attained (Theorem 2, `SignChar.table_attained`). For instance, if the first term has an
   interior maximum and the second is increasing, five solutions require
   `α₂ + β₂ > α₁ + β₁`; otherwise there are at most three.
4. **Five solutions need infinite slope** (Proposition 5(a) of the paper). If the first term
   has an interior maximum and vanishes at `t = 1` at least linearly (`β₁ ≥ 1`), and the second
   is increasing, there are at most three solutions, whatever the sums of the exponents
   (headline statement `TwoTrinomials.hump_increasing_three_of_finite_slope`; the full
   Proposition 5(a), with the alternative `σ₂ ≤ σ₁`, is `SignChar.prop_five_a`).
5. **Five solutions need three zeros of a cubic** (Proposition 5(b) of the paper, necessity).
   If the first term has an interior maximum, the second is increasing, and there are five
   solutions, then `α₂ + β₂ > α₁ + β₁` and the cubic `N` of the paper has three distinct zeros
   between the maximum `α₁/(α₁+β₁)` and `1` (headline statement
   `TwoTrinomials.five_solutions_need_three_zeros`; `SignChar.prop_five_b_necessity`).
6. **The upper bound of the exact maximum** (Theorem A of the paper, upper bound). The number of
   solutions is at most `1 + k + r`, where `k` is the number of intervals of the mixed set and
   `r` the number of *sign changes* of `N` there
   (`SignChar.zerosLE_of_mixed_one_sign_changes`, `SignChar.zerosLE_of_mixed_two_sign_changes`).
7. **Attainment in Theorem A, first cases.** For a decreasing plus an increasing term with
   `δ ≥ 0` (row (d)) and for a valley plus an increasing term (row (c)), `1 + k + r = 2`, and
   for these exponents and every ratio `γ₂/γ₁` there are coefficients with two solutions, so the
   maximum is exactly two (`SignChar.max_decreasing_increasing`, `SignChar.max_valley_increasing`).
   The general tools of the proof are formalized: alternating signs at the critical points and
   near the ends give `m + 1` zeros (`SignChar.zerosGE_of_alternating`), and solutions of
   `φ = c` by the intermediate value theorem.

8. **Five solutions if and only if three zeros of a cubic** (Proposition 5(b) of the paper).
   If the first term has an interior maximum and the second is increasing, then there are
   coefficients with exactly five solutions if and only if `N` has three distinct zeros between
   `α₁/(α₁+β₁)` and `1` (headline statement
   `TwoTrinomials.five_solutions_iff_three_zeros`; `SignChar.prop_five_b`,
   `SignChar.prop_five_b_sufficiency`).
9. **Attainment in Theorem A, all rows** (`TwoTrinomials/Shapes.lean`). `F_c = s₁ + e^c s₂`
   tends to `0` or `∞` at each end; so `Z(f) ≥ m + 1` needs only a few points where `F_c` lies
   alternately above and below a level, and these come from points where `F_c'` has a given
   sign, i.e. from a choice of `c` between two values of `φ`. Formalized: row (a) one zero; rows
   (b)–(d) two zeros for every ratio `γ₂/γ₁`; row (d) with `N < 0` somewhere in `(0,1)` and
   row (e) with `N > 0` somewhere in the mixed set (that is, `r = 2`) four zeros; row (f) four
   zeros; row (g) three zeros; and, with the upper bounds, `max Z(f) = 1 + k + r` in rows (a),
   (b), (c), (f) and (g) with `σ₂ ≤ σ₁` (`max_both_increasing`, `max_two_valleys`,
   `max_valley_decreasing`, `max_hump_valley`, `max_hump_increasing_three`,
   `max_hump_decreasing_three`).
10. **Theorem A as one statement: the exact maximum** (headline statement
   `TwoTrinomials.exact_maximum`; `SignChar.theorem_A` in `TwoTrinomials/TheoremA.lean`). For
   nonzero exponents without a common turning point, there are coefficients with at least
   `n + 1` solutions if and only if there is a *sign chain* of length `n`: points
   `y 0 < ⋯ < y (n−1)` of the mixed set `M` with `N(y i) ≠ 0` such that `N` has opposite signs at
   two consecutive points whenever the closed interval between them lies in `M`. The longest
   chain has length `k + r` (one alternating sequence per interval of `M`), so this is
   `max Z(f) = 1 + k + r` without defining `k` and `r`. Upper bound: `n + 1` zeros give `n`
   critical points, and a chain is built next to them (`chain_of_crit`). Attainment: in every
   row the length of a chain is bounded by the signs of `N` (sign rule, concave rule, values of
   `N` at the ends, a nonzero cubic has no four sign changes), and the attainment results of
   `Shapes.lean` apply (`attains`); exchanging the terms and `λ ↦ 1 − λ` reduce the sixteen sign
   patterns to seven.
11. **An infinite slope allows five solutions** (Proposition 5(c)). For a hump with `β₁ < 1`
   there is an increasing term with `α₂ + β₂ > α₁ + β₁` for which `N` has three distinct zeros
   in `(λ₁*, 1)` (headline statement `TwoTrinomials.three_zeros_of_infinite_slope`;
   `SignChar.prop_five_c`). The proof is simpler than in the paper: for `β₂ = 0`,
   `N = α₂(1−λ)(ℓ₁² − α₂(1−λ)ℓ₁ − β₁λ)`, which for large `α₂` is positive at the midpoint of
   `(λ₁*, 1)` and negative near `1` (as `β₁ < 1`); then perturb `β₂` slightly below `0`. With
   Propositions 5(a) and 5(b): for a hump, there are an increasing term and coefficients with
   exactly five solutions if and only if `β₁ < 1` (headline statement
   `TwoTrinomials.five_solutions_iff_infinite_slope`; `SignChar.exists_five_iff`).
12. **The table and its sharpness as headline statements** (`TwoTrinomials.table`,
   `TwoTrinomials.table_attained`): Theorems 1 and 2 with the shapes written as sign conditions
   on the exponents and every line of the table attained with exactly that number of solutions.

## How to read the Lean statements without knowing Lean

The file [`Challenge.lean`](Challenge.lean) contains only the twelve headline statements, written
with Mathlib notions alone. A statement such as

```lean
theorem two_trinomials (k a b l p q : Fin 3 → ℝ) (hk : ∀ i, k i ≠ 0) (hl : ∀ i, l i ≠ 0)
    (hfin : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ ∑ i, k i * z.1 ^ a i * z.2 ^ b i = 0 ∧
      ∑ i, l i * z.1 ^ p i * z.2 ^ q i = 0}.Finite) :
    {z : ℝ × ℝ | ...the same set...}.encard ≤ 5
```

reads: *for all real numbers `k i, a i, b i, l i, p i, q i` (`i = 0, 1, 2`) with all `k i ≠ 0` and
all `l i ≠ 0`, if the set of pairs `z = (x, y)` with `x > 0`, `y > 0` solving both equations is
finite, then it has at most five elements.* Here `Fin 3 → ℝ` is a triple of real numbers, `∑ i`
is the sum over `i = 0, 1, 2`, `x ^ a` with real `a` is the real power `exp(a log x)`, and
`encard` is the number of elements of a set. In `Challenge.lean` every statement is followed by
`sorry` (an unproved placeholder); the same statements are proved in
[`Solution.lean`](Solution.lean) using the files in `TwoTrinomials/`. Lean accepts a proof only
if every step follows from the axioms; `#print axioms` shows that only the three standard axioms
of Lean's logic are used (`propext`, `Classical.choice`, `Quot.sound`).

## The files

| File | Contents | Paper |
|---|---|---|
| `TwoTrinomials/Method.lean` | `s`, `f`, `ℓ`, the log-ratio `φ` and the cubic `N`; the method; rows (a), (b), (c), (d) with `δ ≥ 0`, (f) | Sections 2–4 |
| `TwoTrinomials/Cubic.lean` | the cubic rule; rows (d) with `δ < 0`, (e), (g); the computable bound; `table` (Theorem 1) | Sections 3–4 |
| `TwoTrinomials/FiniteSlope.lean` | Proposition 5(a): the bound three for a hump with `β₁ ≥ 1` plus an increasing term; `prop_five_a` | Section 5 |
| `TwoTrinomials/ZeroExponents.lean` | zero exponents; when `f` vanishes identically; `table_all` (Theorem 3) | Section 6 |
| `TwoTrinomials/Examples.lean` | certified examples for every bound; `table_attained` (Theorem 2) | Section 8 |
| `TwoTrinomials/ExactMaximum.lean` | Proposition 5(b), necessity; Theorem A, upper bound with sign changes; the identity for `F_c` and the limits of `φ` | Sections 3, 5 |
| `TwoTrinomials/Attainment.lean` | Theorem A, attainment: level crossings, solutions of `φ = c`, one critical point; rows (c) and (d) with `δ ≥ 0` | Section 5 |
| `TwoTrinomials/Shapes.lean` | limits of `F_c`; attainment from the shape of `F_c` in all rows; Proposition 5(b), sufficiency, and `prop_five_b` | Section 5 |
| `TwoTrinomials/TheoremA.lean` | Theorem A as one statement with sign chains: the mixed set, chains, the upper bound and the attainment for all sign patterns; `theorem_A` | Sections 2, 5 |
| `TwoTrinomials/InfiniteSlope.lean` | Proposition 5(c); `exists_five_iff` (5(a)–(c) together) | Section 5 |
| `TwoTrinomials/System.lean` | the reduction from two trinomials; the dependent case; `two_trinomials_general` (Theorem 4); the systems with five solutions | Sections 2, 7 |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | the headline statements and their proofs, in the format of the [Palomar](https://github.com/PalomarRegistry) registry | |

The variable `λ` of the paper is called `x` or `t` in Lean, because `λ` is a reserved word there.

### Paper and Lean names

| In the paper | In Lean |
|---|---|
| `s_{α,β}`, `f`, `ℓ_i`, `N`, `Z(g) ≤ n` | `s`, `f`, `ℓ`, `N`, `ZerosLE g n` |
| `λ(1−λ) f′ = γ₁ s₁ ℓ₁ + γ₂ s₂ ℓ₂` | `hasDerivAt_f` |
| Step 1, the mixed set | `crit_ℓ₁`, `crit_ℓ₂`, `mixed_of_crit` |
| Step 2, `φ = log(γ₂/γ₁)` at critical points | `φ_eq_of_crit` |
| Step 3, formula for `φ′` | `hasDerivAt_φ`, `φ'_eq_N` |
| values of `N` at `0`, `1` and the turning points | `N_zero`, `N_one`, `N_of_ℓ₁_eq_zero` |
| expansion of `N` | `N_cubic` |
| Lemma 1 (monotone log-ratio), Lemma 2 (concave log-ratio) | `φ'_neg`, `φ'_pos`, `φ'_anti` |
| `Z(f) ≤ 1 + Z(f′)` (Rolle) | `ZerosLE.f_of_crit` |
| sign rule, concave rule, cubic rule | `sign_rule_neg`, `concave_rule`, `exists_N_zero` |
| the cubic sign fact | `cubic_eq_of_three_zeros`, `cubic_three_zeros_contra` |
| Proposition "a computable bound" | `zerosLE_of_mixed_empty`, `zerosLE_of_mixed_one`, `zerosLE_of_mixed_two` |
| Theorem 1 (the table) | `table`; rows: `zerosLE_both_increasing`, …, `zerosLE_hump_increasing_three` |
| Proposition 5(a) | `prop_five_a`; `zerosLE_hump_increasing_three_finite_slope`, `zerosLE_hump_decreasing_three_finite_slope` |
| proof of Proposition 5(a): `(1−λ)φ′ = ψ₀(u) + D(u)`, `u = (1−λ)/λ` | `ψ₀`, `D`, `one_sub_mul_φ'`, `D_neg`, `D_mono`, `ψ₀_lt`, `φ'_zeros_finite_slope` |
| Proposition 5(b), necessity | `prop_five_b_necessity`, `four_crit_of_zerosGE_five` |
| Proposition 5(b), sufficiency; the equivalence | `prop_five_b_sufficiency`, `five_of_three_zeros` (without `σ₂ > σ₁`), `attain_five_of_local_min`; `prop_five_b` |
| Proposition 5(c) | `prop_five_c`; with 5(a), 5(b): `exists_five_iff` |
| Theorem A (one statement) | `theorem_A`; the mixed set `mixed`, sign chains `IsChain`; upper bound `chain_of_zerosGE`, `chain_of_crit`; attainment `attains`, `Attains.swap`, `Attains.reflect`, `attains_DI`, `attains_VV`, `attains_VI`, `attains_HH`, `attains_HV`, `attains_HI` |
| `F_c = s₁ + e^c s₂` and its limits `0` or `∞` at `0` and `1` | `F`, `f_one_exp`, `tendsto_F_zero_nhds`, `tendsto_F_zero_atTop`, `tendsto_F_one_nhds`, `tendsto_F_one_atTop`; `tendsto_s_zero_nhds`, … |
| `f = γ₁F_c − 1` has `m + 1` zeros if `F_c − 1/γ₁` alternates in sign | `attain_of_levels`; `attain_one`, `attain_one'`, `attain_two_top`, `attain_two_zero`, `attain_three`, `attain_three'`, `attain_four_top`, `attain_four_zero` |
| Theorem A, attainment, row by row | `attain_both_increasing`, `attain_both_decreasing`, `attain_two_of_unbounded`, `attain_two_humps_two`, `attain_decreasing_increasing_four`, `attain_two_humps_four`, `attain_hump_valley`, `attain_hump_increasing`, `attain_hump_decreasing`; `max_both_increasing`, `max_two_valleys`, `max_valley_decreasing`, `max_hump_valley`, `max_hump_increasing_three`, `max_hump_decreasing_three` |
| Theorem A, upper bound `Z(f) ≤ 1 + k + r` with `r` sign changes of `N` | `zerosLE_of_mixed_one_sign_changes`, `zerosLE_of_mixed_two_sign_changes`; `crit_zerosInLE_of_sign_changes` |
| no sign change of `N` on an interval of the mixed set: `f′` has at most one zero there | `N_eq_zero_of_crit_of_no_sign_change`, `crit_zerosInLE_one_of_no_sign_change` |
| `N` is not the zero polynomial if the mixed set is not empty | `exists_N_ne_zero` |
| `λ(1−λ)F_c′ = s₂ℓ₂(e^c − e^φ)` on the mixed set, `F_c = s₁ + e^c s₂` | `crit_eq_exp_sub`, `exp_φ`, `crit_eq_mul`, `crit_pos_iff` |
| limits of `φ` at the ends of the mixed set | `tendsto_φ_turning_point₁`, `tendsto_φ_turning_point₂`, `tendsto_φ_zero_atBot`, `tendsto_φ_zero_atTop`, `tendsto_φ_one_atBot`, `tendsto_φ_one_atTop`, `tendsto_φ_hump_increasing` |
| Theorem A, attainment: `f = γ₁ F_c − 1` has `m + 1` zeros if `1/γ₁` lies between the local maxima and minima of `F_c` | `zerosGE_of_alternating` (alternating signs at `ν₀ < ⋯ < ν_{m−1}` and near `0`, `1`) |
| solutions of `φ = c` on a monotone piece (intermediate value theorem) | `exists_eq_of_tendsto_atBot_left`, `…_atTop_left`, `…_atBot_right`, `…_atTop_right`; `continuousOn_φ`, `φ_strictAntiOn` |
| one critical point of `F_c`: two zeros | `zerosGE_two_of_one_min`, `f_lt_of_crit_neg`, `f_lt_of_crit_pos`, `crit_neg_of_lt` |
| Theorem A in row (d) with `δ ≥ 0` and in row (c): `max Z(f) = 2` | `max_decreasing_increasing`, `attain_decreasing_increasing`; `max_valley_increasing`, `attain_valley_increasing` |
| Theorem 2 (sharpness) | `table_attained`; `example_a`, …, `example_paper_five`, `example_polynomial_five` |
| Theorem 3 (zero exponents) | `table_all`, `f_vanishes_iff`, `zerosLE_hump_monotone_zero`, `example_g4_zero` |
| the reduction from two trinomials | `first_sol`, `eq_sol`, `term_sol`, `reduction` |
| Theorem 4 | `two_trinomials_general`, `two_trinomials`, `sol_le_four_dep` |
| the systems with five solutions | `polynomial_fSys`, `polynomial_system_exactly_five`; `paper_system_exactly_five`, `paper_system_five_solutions` |
| sign changes give zeros; rational bounds for `x^{p/q}` | `zerosGE_of_signs`; `rpow_ge_of_pow`, `rpow_le_of_pow` |

## Building

Install Lean with [elan](https://github.com/leanprover/elan), then

```
lake exe cache get   # downloads the compiled Mathlib
lake build
```

The toolchain is `leanprover/lean4:v4.36.0` with Mathlib at tag `v4.36.0`.

## Scope and relation to other work

Theorem A is stated with sign chains instead of the numbers `k` and `r`, which are not defined
in Lean: there are coefficients with at least `n + 1` solutions if and only if there is a chain
of length `n`, for every `n`; the longest chain has length `k + r`. Not formalized: the remark
that in the infinite cases no solution is isolated, and the symmetry obtained by solving the
second trinomial first.

Li, Rojas and Wang state the bound five for *isolated* positive solutions; here it is proved
under the assumption that there are only finitely many. The two agree: the paper shows that in
the infinite cases no solution is isolated, but this remark is not formalized. One-variable
Descartes' rule of signs is in Mathlib (`Mathlib/Algebra/Polynomial/RuleOfSigns.lean`); Besevic
gave a Lean proof of the lower bound `3t − 4` for a trinomial and a `t`-nomial
([repository](https://github.com/ivan-fr/fewnomial-lower-bound-3t-minus-4)), which is
independent of this work. To our knowledge, the bound five here is the first formally verified
upper bound for a system of fewnomials.

## How this was made

The Lean code was written with the AI assistant Claude (Anthropic), used through Claude Code,
under the direction of the authors; see Section 10 and the declaration on generative AI in the
paper. The proofs are
checked by Lean independently of how they were produced.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE).
