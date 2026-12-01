/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Constants.Inputs
import FloatLib.Tactic.Interval
import PDE.Analysis.Scalar.Powers.Basic
import PDE.Analysis.Scalar.Powers.Roots

/-!
# Section 4.5.2 of Hou, Wang and Yang: the arithmetic of the profile

## Motivation

Section 4.5.2 of arXiv:2509.25116v3 (pp. 44-45) checks that the certified numbers of
Section 4.5.1 leave the profile map of Proposition 1 a ball to map into itself, and bounds the
correction on it. Do the displays (4.88) to (4.96) hold, and for which inputs?

## The idea

They hold for every input within the printed bounds, not only for one data set. Each display
bounds a formula of `Defs.lean` that is monotone in its inputs, so the proof has two steps:
replace every input by its printed bound, then compare two explicit numbers. The second step is
a closed inequality in rationals, square roots, a fourth root and `π`, which FloatLib's
`interval` tactic checks in the kernel with interval arithmetic.

The coefficients `a^U = 0.0541`, `b^U = 0.0932` and `c^U = 0.00037` are chosen by the paper as
rounded bounds, so they are definitions here, and what is proved is that they are admissible:
`a^U ≤ 1/4 - η₁ - M₂` and `b^U ≤ 1 - M₁` ((4.90)), `M₄ > 0` ((4.92)), and `c^U` is above the
right side of (4.41) ((4.94)). The radius `R_U` is then below `7.06·10⁻⁵`, and with these
coefficients the joint bound `J` of (4.43) gives `‖U‖₂ < 0.000487` and `‖∇U‖₂ < 0.000445`.

## Main results

Scope of all of them: every `ProfileInputs` with `Certified`, that is all data whose certified
constants are within the bounds printed in Section 4.5.1.

* `aU`, `bU`, `cU`, `etaU`, `JU`: the chosen coefficients of (4.90) and (4.94), `η_U = a^U/b^U`,
  and `J` at these coefficients and `ε_U`.
* `profile_M1_lt`, `profile_M2_lt`: `M₁ < 0.9068` and `M₂ < 0.005`.
* `aU_le_and_bU_le`: `a^U ≤ 1/4 - η₁ - M₂` and `b^U ≤ 1 - M₁`.
* `profile_M3_lt`, `profile_M4_gt`: `M₃ < 4.42` and `M₄ > 0.00283`.
* `profileBoundedMapping`: Assumption 6 holds.
* `profile_R_lt`: `R_U < 7.06·10⁻⁵`.
* `invariance_slack`: at the radius `7.06·10⁻⁵` the invariance inequality holds with more than
  `5.2·10⁻⁹` to spare (p. 44).
* `cLower_lt_cU`: the right side of (4.41) is below `c^U = 0.00037`, for every constant `K₄` of
  Lemma 6 that is at most `2 / (3^{3/4} π)`.
* `discriminant_gt`: `4 a^U b^U - (c^U)² > 0.0201` (p. 45).
* `JU_correction_lt`, `JU_correction_grad_lt`: `J(…; 1 + Θ_φ, 0) < 0.000487` and
  `J(…; Θ_∇φ, 1) < 0.000445`, the bounds of `‖U‖₂` and `‖∇U‖₂`.

## Relations

The formulas and their monotonicity are in `Defs.lean`, the records in `Inputs.lean`.
`ProfileInputs.printed_certified` shows that the hypothesis is met by the printed bounds
themselves. `Eigenpair.lean` uses `JU_correction_lt` and `JU_correction_grad_lt` through the numbers
`0.000487` and `0.000445`. The existing proof of level 8 closes its own budget in
`NavierStokes.Nonuniqueness.Frozen.budget`, with two radii and other constants.

## What stays open

Step 3 of Section 4.5.2 (the fixed point and the weak limit) is analysis and is not here. The
displays (4.95) and (4.96) are stated for `J`; that `‖U‖₂` and `‖∇U‖₂` are below these values of
`J` is (4.43) with (4.44), which Section 4.3 proves. That the November data of the authors
satisfy `ProfileInputs.Certified` is the work of the certificates.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact

open Real PDE.Analysis

/-! ## The chosen coefficients -/

/-- The mass coefficient `a^U = 0.0541` of the profile estimate ((4.90), p. 44). -/
noncomputable def aU : ℝ := 541 / 10000

/-- The gradient coefficient `b^U = 0.0932` of the profile estimate ((4.90), p. 44). -/
noncomputable def bU : ℝ := 932 / 10000

/-- The mixed coefficient `c^U = 0.00037` of the refined estimate (4.42) ((4.94), p. 45). -/
noncomputable def cU : ℝ := 37 / 100000

/-- The weight `η_U = a^U / b^U` of the energy norm of the profile ball ((4.35), (4.93)). -/
noncomputable def etaU : ℝ := aU / bU

/-- The joint bound `J(a^U, b^U, c^U, ε_U; p, q)` of (4.43) at the chosen coefficients: it bounds
`p ‖U₁‖₂ + q ‖∇U₁‖₂` for the profile correction. -/
noncomputable def JU (p q : ℝ) : ℝ := J aU bU cU epsU p q

/-- `J` at the chosen coefficients grows with `p` and `q`. -/
theorem JU_le_JU {p p' q q' : ℝ} (hp : 0 ≤ p) (hpp : p ≤ p') (hq : 0 ≤ q) (hqq : q ≤ q') :
    JU p q ≤ JU p' q' :=
  J_le_J (by rw [aU]; interval) (by rw [bU]; interval) (by rw [cU]; interval)
    (by rw [aU, bU, cU]; interval) (by rw [epsU]; interval) le_rfl hp hpp hq hqq

/-- `J` at the chosen coefficients is nonnegative. -/
theorem JU_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ JU p q :=
  J_nonneg (by rw [bU]; interval) (by rw [cU]; interval) (by rw [aU, bU, cU]; interval)
    (by rw [epsU]; interval) hp hq

namespace ProfileInputs

variable (s : ProfileInputs)

/-- The nonlinear constant `M₃` of the profile ((4.33)). -/
noncomputable def M3 : ℝ := Exact.M3 s.ΘQ s.G s.I

/-- The discriminant `M₄ = (a^U)² - 4 M₃ ε_U` of Assumption 6 ((4.34)). -/
noncomputable def M4 : ℝ := Exact.M4 aU s.M3 epsU

/-- The radius `R_U` of the profile ball ((4.35)), at the chosen coefficients. -/
noncomputable def R : ℝ := RU aU bU s.M3 epsU

end ProfileInputs

/-! ## Steps 1 and 2: coercivity and the energy ball -/

section Profile

variable {s : ProfileInputs} (h : s.Certified)
include h

/-- **(4.88), p. 44**: `M₁ = K₅ + K₆ / (1 - ε₄)² ≤ 4.47 · 0.1024 + 0.449 / (1 - 2.8·10⁻⁷)² <
0.9068` for the profile family. The first step is the monotonicity of `M₁`, the second a
comparison of rationals. -/
theorem profile_M1_lt : s.M1 < 9068 / 10000 :=
  (h.M1_le (by interval)).trans_lt (by interval)

/-- **(4.89), p. 44**: `M₂ ≤ 0.005 · 0.9068 + 2.8·10⁻⁷ · 4.47 + 0.000454 < 0.005` for the
profile family. -/
theorem profile_M2_lt : s.M2 < 5 / 1000 :=
  (h.M2_le (profile_M1_lt h).le).trans_lt (by interval)

/-- **(4.90), p. 44**: the chosen coefficients are admissible in Assumption 6,
`a^U = 0.0541 ≤ 1/4 - η₁ - M₂` and `b^U = 0.0932 ≤ 1 - M₁`, by (4.88) and (4.89). -/
theorem aU_le_and_bU_le : aU ≤ 1 / 4 - eta1 - s.M2 ∧ bU ≤ 1 - s.M1 := by
  have h1 := profile_M1_lt h
  have h2 := profile_M2_lt h
  rw [aU, bU, eta1]
  constructor <;> linarith

/-- **(4.91), p. 44**: `M₃ = √Θ_Q G + Θ_Q I ≤ √5.25 · 0.37 + 5.25 · 0.68 < 4.42`, from (4.84)
to (4.86). -/
theorem profile_M3_lt : s.M3 < 442 / 100 :=
  (M3_le_M3 h.ΘQ_nonneg h.ΘQ_le h.G_le (by interval) h.I_le (by interval)).trans_lt (by
    rw [Exact.M3]
    interval)

/-- **(4.92), p. 44**: `M₄ = (a^U)² - 4 M₃ ε_U ≥ 0.0541² - 4 · 4.42 · 4.97·10⁻⁶ > 0.00283`. -/
theorem profile_M4_gt : 283 / 10 ^ 5 < s.M4 := by
  have h1 := profile_M3_lt h
  rw [ProfileInputs.M4, Exact.M4, aU, epsU]
  linarith

/-- **Assumption 6 holds** (p. 44, "Assumption 6 therefore holds") for the chosen `a^U`, `b^U`
and `ε_U`, by (4.90) and (4.92). -/
theorem profileBoundedMapping : ProfileBoundedMapping eta1 s.M1 s.M2 s.M3 epsU aU bU where
  a_pos := by rw [aU]; interval
  b_pos := by rw [bU]; interval
  a_le := (aU_le_and_bU_le h).1
  b_le := (aU_le_and_bU_le h).2
  M4_pos := lt_trans (by interval) (profile_M4_gt h)

/-- **(4.93), p. 44**: `R_U = 2 √η_U ε_U / (a^U + √M₄) ≤
2 √(0.0541/0.0932) · 4.97·10⁻⁶ / (0.0541 + √0.00283) < 7.06·10⁻⁵`. The first step uses (4.92),
the second is checked by `interval`. -/
theorem profile_R_lt : s.R < 706 / 10 ^ 7 :=
  (RU_le (by rw [aU]; interval) (by rw [epsU]; interval) (profile_M4_gt h).le).trans_lt (by
    rw [aU, bU, epsU]
    interval)

/-- **The slack at the rounded radius** (p. 44): at `R = 7.06·10⁻⁵` the right side
`b^U √η_U R` of the invariance inequality exceeds the left side `ε_U + (M₃ / η_U) R²` by more
than `5.2·10⁻⁹`, using `M₃ ≤ 4.42`. -/
theorem invariance_slack :
    52 / 10 ^ 10 < bU * √etaU * (706 / 10 ^ 7) - (epsU + s.M3 / etaU * (706 / 10 ^ 7) ^ 2) := by
  have h1 : s.M3 / etaU * (706 / 10 ^ 7) ^ 2 ≤ 442 / 100 / etaU * (706 / 10 ^ 7) ^ 2 := by
    have : (0 : ℝ) ≤ etaU := by rw [etaU, aU, bU]; interval
    have := (profile_M3_lt h).le
    gcongr
  have h2 : 52 / 10 ^ 10 <
      bU * √etaU * (706 / 10 ^ 7) - (epsU + 442 / 100 / etaU * (706 / 10 ^ 7) ^ 2) := by
    rw [etaU, aU, bU, epsU]
    interval
  linarith

/-! ## Step 4: the refined estimates -/

/-- **(4.94), p. 45**: the right side of (4.41) is below `c^U = 0.00037`, for every constant `K₄`
of Lemma 6 with `0 ≤ K₄ ≤ 2 / (3^{3/4} π)`. By monotonicity it is at most its value at
`R = 7.06·10⁻⁵`, `Θ_φ = 4.29`, `Θ_∇φ = 4.8` and `K₄ = 2 / (3^{3/4} π)`, which `interval` compares
with `0.00037` once the real powers are written as square roots. -/
theorem cLower_lt_cU {K₄ : ℝ} (hK₀ : 0 ≤ K₄) (hK : K₄ ≤ 2 / (3 ^ (3 / 4 : ℝ) * π)) :
    cLower K₄ s.R etaU s.Θφ s.Θdφ < cU :=
  (cLower_le_cLower hK₀ hK (RU_nonneg (by rw [aU]; interval) (by rw [epsU]; interval))
    (profile_R_lt h).le (by rw [etaU, aU, bU]; interval) h.Θφ_le h.Θdφ_nonneg h.Θdφ_le).trans_lt (by
      rw [cLower, etaU, aU, bU, cU, rpow_three_quarters_eq_sqrt_mul (by interval),
        rpow_three_halves_eq_sqrt_pow_of_nonneg (by interval),
        rpow_quarter_eq_sqrt_sqrt (by interval)]
      interval)

omit h in
/-- **The discriminant of the refined estimate** (p. 45):
`4 a^U b^U - (c^U)² ≥ 4 · 0.0541 · 0.0932 - 0.00037² > 0.0201`, so (4.42) is an elliptic
constraint on the two norms. -/
theorem discriminant_gt : 201 / 10 ^ 4 < 4 * aU * bU - cU ^ 2 := by
  rw [aU, bU, cU]
  interval

/-- **(4.95), p. 45**: `J(a^U, b^U, c^U, ε_U; 1 + Θ_φ, 0) < 0.000487`, which bounds
`‖U‖₂ ≤ (1 + Θ_φ) ‖U₁‖₂`. By monotonicity in `p` it is at most the value at `p = 5.29`. -/
theorem JU_correction_lt : JU (1 + s.Θφ) 0 < 487 / 10 ^ 6 :=
  (JU_le_JU (by linarith [h.Θφ_nonneg]) (by linarith [h.Θφ_le] : 1 + s.Θφ ≤ 529 / 100) le_rfl
    le_rfl).trans_lt (by
      rw [JU, J, aU, bU, cU, epsU]
      interval)

/-- **(4.96), p. 45**: `J(a^U, b^U, c^U, ε_U; Θ_∇φ, 1) < 0.000445`, which bounds
`‖∇U‖₂ ≤ Θ_∇φ ‖U₁‖₂ + ‖∇U₁‖₂`. By monotonicity in `p` it is at most the value at `p = 4.8`. -/
theorem JU_correction_grad_lt : JU s.Θdφ 1 < 445 / 10 ^ 6 :=
  (JU_le_JU h.Θdφ_nonneg h.Θdφ_le zero_le_one le_rfl).trans_lt (by
    rw [JU, J, aU, bU, cU, epsU]
    interval)

end Profile

end NavierStokes.Nonuniqueness.Exact
