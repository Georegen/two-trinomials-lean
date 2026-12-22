# Two trinomials: a formal proof

This repository accompanies the paper

> S. Müller, G. Regensburger, *Two trinomials revisited: exact bounds for every sign pattern
> of the exponents, formally verified* (preprint in preparation).

It contains a computer-checked proof of the paper's Theorem A (the exact maximum), of
theorems 1–4, and of Propositions 5(a), 5(b), 5(c) and 6, in the proof assistant
[Lean 4](https://lean-lang.org) with the mathematics library
[Mathlib](https://github.com/leanprover-community/mathlib4).

## What is proved

Two trinomial equations `k₀ x^{a₀} y^{b₀} + k₁ x^{a₁} y^{b₁} + k₂ x^{a₂} y^{b₂} = 0` and
`l₀ x^{p₀} y^{q₀} + l₁ x^{p₁} y^{q₁} + l₂ x^{p₂} y^{q₂} = 0`, with nonzero real coefficients and
real exponents, have at most five common solutions with `x, y > 0`, if they have finitely many
(Li, Rojas and Wang, 2003), and five is attained already by the polynomial system
`10 x⁵ + 7 y² − 4 y = 0`, `10 y⁵ + 7 x² − 4 x = 0`. After solving the first equation, the second
becomes `γ₁ t^{α₁}(1−t)^{β₁} + γ₂ t^{α₂}(1−t)^{β₂} = 1` on `0 < t < 1`. For given nonzero
exponents without a common turning point, the maximal number of its solutions over all
coefficients is `1 + k + r` (Theorem A): `k` is the number of intervals where one term rises and
the other falls (the *mixed set*), and `r` the number of sign changes there of an explicit cubic
`N`.

The file [`Challenge.lean`](Challenge.lean) contains twelve headline statements, written with
Mathlib notions only:

| Paper | Headline statement |
|---|---|
| Theorem A (the exact maximum) | `exact_maximum` |
| Theorem 1 (the table of bounds for every sign pattern) | `table`; row (g) with `σ₂ ≤ σ₁` also `hump_increasing_three` |
| Theorem 2 (every bound attained; the system above has exactly five solutions) | `table_attained`, `five_solutions` |
| Theorems 1 and 3: at most five solutions unless the equation holds identically | `at_most_five` |
| Theorem 4, bound five | `two_trinomials` |
| Proposition 5(a), `β₁ ≥ 1` | `hump_increasing_three_of_finite_slope` |
| Proposition 5(b) | `five_solutions_need_three_zeros`, `five_solutions_iff_three_zeros` |
| Proposition 5(c); 5(a)–(c) together | `three_zeros_of_infinite_slope`, `five_solutions_iff_infinite_slope` |

In `exact_maximum` the number `k + r` is expressed without counting intervals: there are
coefficients with at least `n + 1` solutions if and only if there is a *sign chain* of length `n`,
that is, points `y 0 < ⋯ < y (n−1)` of the mixed set `M` with `N(y i) ≠ 0` such that `N` has
opposite signs at two consecutive points whenever the closed interval between them lies in `M`.
The longest chain has length `k + r` (one alternating sequence per interval of `M`); this step is
not formalized. The hypothesis is that the two terms have no common turning point, which
follows from the paper's `δ ≠ 0` and also covers `δ = 0` for two monotone terms.

**Further results of the paper, proved in the development** (namespace `SignChar`, stated with
its definitions such as `ZerosLE g n` for `Z(g) ≤ n`):

- Theorem 3 in full (zero exponents; when `f` vanishes identically): `table_all`,
  `f_vanishes_iff`, `zerosLE_hump_monotone_zero`, `example_g4_zero`;
- Theorem 4, at most four in the dependent case: `sol_le_four_dep`;
- Proposition 6 (`Z(f) ≤ 1 + k + r`): `zerosLE_of_mixed_empty`,
  `zerosLE_of_mixed_one_sign_changes`, `zerosLE_of_mixed_two_sign_changes`;
- Lemma 1 (sign rule) and Lemma 2 (concave rule): `φ'_neg`, `φ'_pos`, `φ'_anti`;
- Remark 1 and the table of the maxima by rows: `max_both_increasing`, `max_two_valleys`,
  `max_valley_increasing`, `max_valley_decreasing`, `max_decreasing_increasing`,
  `max_hump_valley`, `max_hump_increasing_three`, `max_hump_decreasing_three`; for two humps with
  a common turning point the bound two (`zerosLE_crit_two_humps_of_zero`) and its attainment
  (`attain_two_humps_two`) are separate statements;
- the full Propositions 5(a), 5(b), 5(c): `prop_five_a`, `prop_five_b`, `prop_five_c`,
  `exists_five_iff`; Theorem A in the development: `theorem_A`;
- the system `x⁵/y + 1.392 y = 1`, `y⁵/x + 1.392 x = 1` of the fewnomials paper of Müller and
  Regensburger has five solutions: `paper_system_five_solutions`.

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
| `TwoTrinomials/Method.lean` | `s`, `f`, `ℓ`, the log-ratio `φ` and the cubic `N`; the method; the sign rule and the concave rule; rows (a), (b), (c), (d) with `δ ≥ 0`, (f) | Sections 2–4 |
| `TwoTrinomials/Cubic.lean` | the cubic rule; rows (d) with `δ < 0`, (e), (g); `table` (Theorem 1) | Sections 3–4 |
| `TwoTrinomials/FiniteSlope.lean` | Proposition 5(a); `prop_five_a` | Section 5 |
| `TwoTrinomials/ZeroExponents.lean` | zero exponents; when `f` vanishes identically; `table_all` (Theorem 3) | Section 6 |
| `TwoTrinomials/Examples.lean` | certified examples for every bound; `table_attained` (Theorem 2) | Section 8 |
| `TwoTrinomials/ExactMaximum.lean` | Proposition 5(b), necessity; Proposition 6 (`Z(f) ≤ 1 + k + r` with sign changes); the identity for `F_c′` | Sections 3, 5 |
| `TwoTrinomials/Attainment.lean` | level crossings: alternating signs give zeros; helpers | Section 5 |
| `TwoTrinomials/Shapes.lean` | limits of `F_c`; attainment from the shape of `F_c` in all rows; the maxima by rows; Proposition 5(b), sufficiency, and `prop_five_b` | Sections 2, 5 |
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
| Step 4, `F_c = s₁ + e^c s₂` and `λ(1−λ)F_c′ = s₁ℓ₁(1 − e^{c−φ})` on the mixed set | `F`, `f_one_exp`, `crit_eq_exp_sub` (written as `s₂ℓ₂(e^c − e^φ)`), `exp_φ`, `crit_pos_iff` |
| Lemma 1 (sign rule), Lemma 2 (concave rule) | `φ'_neg`, `φ'_pos`, `φ'_anti`; for `f′`: `sign_rule_neg`, `concave_rule` |
| `Z(f) ≤ 1 + Z(f′)` (Rolle) | `ZerosLE.f_of_crit` |
| cubic rule | `exists_N_zero` |
| the cubic sign fact | `cubic_eq_of_three_zeros`, `cubic_three_zeros_contra` |
| Proposition 6, `Z(f) ≤ 1 + k + r` with `r` sign changes of `N` | `zerosLE_of_mixed_empty`, `zerosLE_of_mixed_one_sign_changes`, `zerosLE_of_mixed_two_sign_changes`; `crit_zerosInLE_of_sign_changes`, `N_eq_zero_of_crit_of_no_sign_change`; with zeros of `N` instead of sign changes: `zerosLE_of_mixed_one`, `zerosLE_of_mixed_two` |
| `N` is not the zero polynomial if the mixed set is not empty | `exists_N_ne_zero` |
| Theorem 1 (the table) | `table`; rows: `zerosLE_both_increasing`, …, `zerosLE_hump_increasing_three` |
| Remark 1 and the maxima by rows | `max_both_increasing`, `max_two_valleys`, `max_valley_increasing`, `max_valley_decreasing`, `max_decreasing_increasing`, `max_hump_valley`, `max_hump_increasing_three`, `max_hump_decreasing_three`; `zerosLE_crit_two_humps_of_zero`, `zerosLE_crit_hump_valley_of_zero` |
| Proposition 5(a) | `prop_five_a`; `zerosLE_hump_increasing_three_finite_slope`, `zerosLE_hump_decreasing_three_finite_slope` |
| proof of Proposition 5(a): `(1−λ)φ′ = ψ₀(θ) + χ(θ)`, `θ = (1−λ)/λ` (`u` in Lean) | `ψ₀`, `χ`, `one_sub_mul_φ'`, `χ_neg`, `χ_mono`, `ψ₀_lt`, `φ'_zeros_finite_slope` |
| Proposition 5(b), necessity | `prop_five_b_necessity`, `four_crit_of_zerosGE_five` |
| Proposition 5(b), sufficiency; the equivalence | `five_of_three_zeros` (without `σ₂ > σ₁`), `attain_five_of_local_min`; `prop_five_b` |
| Proposition 5(c) | `prop_five_c`; with 5(a), 5(b): `exists_five_iff` |
| Theorem A (one statement) | `theorem_A`; the mixed set `mixed`, sign chains `IsChain`; upper bound `chain_of_zerosGE`, `chain_of_crit`; attainment `attains`, `Attains.swap`, `Attains.reflect`, `attains_DI`, `attains_VV`, `attains_VI`, `attains_HH`, `attains_HV`, `attains_HI` |
| limits `0` or `∞` of `F_c` at `0` and `1` | `tendsto_F_zero_nhds`, `tendsto_F_zero_atTop`, `tendsto_F_one_nhds`, `tendsto_F_one_atTop`; `tendsto_s_zero_nhds`, … |
| `f = γ₁F_c − 1` has `m + 1` zeros if `F_c − 1/γ₁` alternates in sign | `zerosGE_of_alternating`, `attain_of_levels`; `attain_one`, `attain_two_top`, `attain_two_zero`, `attain_three`, `attain_three'`, `attain_four_top`, `attain_four_zero` |
| Theorem A, attainment, row by row | `attain_both_increasing`, `attain_two_of_unbounded`, `attain_two_humps_two`, `attain_decreasing_increasing_four`, `attain_two_humps_four`, `attain_hump_valley`, `attain_hump_increasing`, `attain_hump_decreasing` |
| Theorem 2 (sharpness) | `table_attained`; `example_a`, …, `example_paper_five`, `example_polynomial_five` |
| Theorem 3 (zero exponents) | `table_all`, `f_vanishes_iff`, `zerosLE_hump_monotone_zero`, `example_g4_zero` |
| the reduction from two trinomials | `first_sol`, `eq_sol`, `term_sol`, `reduction`, `Trinomial.normal` |
| Theorem 4 | `two_trinomials_general`, `two_trinomials`, `sol_le_four_dep` |
| the systems with five solutions | `polynomial_fSys`, `polynomial_system_exactly_five`; `paper_system_exactly_five`, `paper_system_five_solutions` |
| sign changes give zeros; rational bounds for `z^{i/j}` | `zerosGE_of_signs`; `rpow_ge_of_pow`, `rpow_le_of_pow` |

## Building

Install Lean with [elan](https://github.com/leanprover/elan), then

```
lake exe cache get   # downloads the compiled Mathlib
lake build
```

The toolchain is `leanprover/lean4:v4.36.0` with Mathlib at tag `v4.36.0`.

## Scope and relation to other work

Theorem A is stated with sign chains instead of the numbers `k` and `r`, which are not defined
in Lean (see above). Not formalized: the step "longest sign chain = `k + r`", the remark that in
the infinite cases no solution is isolated, the symmetry obtained by solving the second
trinomial first, and the remarks and computations of Sections 9 and 11 of the paper (the
description of the exponents with five solutions, the algorithm for the coefficients, the
search for the simplest example, discriminants); the proofs of the theorems and propositions do
not use them.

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
