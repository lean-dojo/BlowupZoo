/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Profiles.Axis.Natural.Data.Basic
import Questions.NavierStokes

/-!
# Explicit cutoff parameters for the axis data

## Motivation

Near the axis the vortex is built from axis data. Among them, Section B.1 of the paper that the
default library formalizes (first entry of the References) chooses the cutoff
`χ = H∗² / (H∗² + σ²)` of (B.2), with two parameters `δ∗, σ∗ > 0` such that
`χ > 99/100` wherever `|Z∗| ≤ δ∗`. The default library proves that such parameters exist
(`NavierStokes.NaturalAxisRange.exists_cutoff_parameters`): its proof obtains a positive lower
bound for `H∗²` on a compact set and derives `σ∗` from it, so it gives no explicit number. Which
explicit numbers work? This belongs to Question `zoom` (Hou's fifth question: what a simulation
that zooms into the blowup would have to resolve), thought experiment `zoom`: a computation of
the core of the vortex needs numbers where the default library has an existence statement.

## The idea

Lei and Ren fix `σ₀ = j/500`. Their value works for the axis data of the default library, with
`δ∗ = j/5`. The cutoff is small only where `H∗` is small: `χ ≤ 99/100` gives `|H∗| < 10 σ`, which
is `|H∗| < j/50` for `σ = j/500`. On `[-1, 1]` this happens only in the short interval
`-j/4 < η < -j/5` around the zero of `H∗`: for `η ≤ -j/4` one has `H∗ ≤ D η` with `D = 1/2 - h`,
on `[-j/5, 1/2]` the function `H∗` is at least `H∗(-j/5) > j/50`, and on `[1/2, 1]` it is at
least `D/2`. At a point of that interval with `H∗ < j/50`, a pressure with `P ≤ -1` and `P' ≤ 0`
gives `Z∗ > j/5`: the pressure term `4 A η P` of `Z∗`, with `A = 1/2 + h`, is above `(2/5) j`,
and the other three terms are at least `-(3/25) j`, `-(2/25) j` and `0`. So a point with
`|Z∗| ≤ j/5` cannot have `χ ≤ 99/100`. The three steps are `abs_H_lt_of_chi_le`,
`mem_Ioo_of_abs_H_lt` and `Z_gt`; `pressureData_sign` gives the two conditions on the pressure
from `PressureData`.

## Main results

* **general lemma** `NavierStokes.LeiRen.AxisData.chi_gt_of_abs_Z_le`: for `0 < h ≤ 1/100`,
  `0 < j ≤ 1/20`, every pressure datum with `PressureData` (smooth, `P ≤ -1` and `η P' ≥ 0` on
  `[-1, 1]`) and every `η` in `[-1, 1]`, the inequality `|Z∗(η)| ≤ j/5` implies
  `χ(η) > 99/100` for the cutoff with `σ = j/500`.
* **general lemma** `NavierStokes.LeiRen.AxisData.cutoff_parameters`: for the same parameters and
  pressure data, the conclusion of `NavierStokes.NaturalAxisRange.exists_cutoff_parameters` holds
  with the witnesses `δ∗ = j/5` and `σ∗ = j/500`: both are positive, the implication above holds on
  `[-1, 1]`, and `χ` is smooth.
* **general lemma** `NavierStokes.LeiRen.AxisData.Z_gt`: for the same `h`, `j` and `-j/4 < η < -j/5`
  with `H∗(η) < j/50`, a pressure with `P(η) ≤ -1` and `P'(η) ≤ 0` gives `Z∗(η) > j/5`. Here `P'(η)`
  is `deriv P η`. Differentiability of `P` at `η` is not assumed; where `P` is not
  differentiable, `deriv P η = 0`.
* **one example** `NavierStokes.LeiRen.AxisData.Z_neg_example`: the bound on `H∗` in `Z_gt`
  cannot be dropped. For `h = 1/100`, `j = 1/20` and the constant pressure `-1`, the point
  `η = -201/20000` lies in `(-j/4, -j/5)` and has `Z∗(η) < 0`.
* **one example** `NavierStokes.LeiRen.AxisData.pressureData_const`: the constant pressure `-1`
  satisfies `PressureData`, so the pressure hypothesis of the first two statements is
  satisfiable.
* **definition** `NavierStokes.LeiRen.AxisData.PressureBounds`: the two bounds for the axis
  pressure that Lei and Ren use, with an amplitude `Ps ≥ 1`. Under them `P ≤ -1` and `P' ≤ 0`
  for `-1/80 ≤ η < 0` (`PressureBounds.sign`); these are the conditions on the pressure in
  `Z_gt`. The pressure `-5 Ps² / (2 (1 + η²)²)` has the two bounds
  (`pressureBounds_reference`).
* **one example** `NavierStokes.LeiRen.AxisData.not_pressureData_reference`,
  `NavierStokes.LeiRen.AxisData.not_pressureBounds_const`: `PressureBounds` and the
  `PressureData` of the default library are different hypotheses and neither implies the other:
  for the amplitude `1` the reference pressure is `-5/8` at `η = 1`
  (`not_pressureData_reference`), and the constant pressure `-1` fails the first pressure bound
  at `η = 0` (`not_pressureBounds_const`).

## Relations

* The module uses the axis data `NavierStokes.NaturalAxisData.H`,
  `NavierStokes.NaturalAxisData.Z`, `NavierStokes.NaturalAxisData.chi`, the hypothesis
  `NavierStokes.NaturalAxisData.PressureData` and the parameter range
  `NavierStokes.NaturalAxisRange.Parameters` of the default library.
* `cutoff_parameters` is a corollary of `chi_gt_of_abs_Z_le`. It gives witnesses for
  `NavierStokes.NaturalAxisRange.exists_cutoff_parameters`, whose statement is existential in
  both parameters.
* `Z_gt` has the conclusion of `NavierStokes.NaturalAxisRange.Z_at_root_lower` under the weaker
  hypothesis `H∗(η) < j/50` in place of `H∗(η) = 0`. The older theorem keeps its own proof.
* Used later: `NavierStokes.LeiRen.CoreMargin.exists_entranceProfile_explicit` uses
  `chi_gt_of_abs_Z_le`. `NavierStokes.LeiRen.LinearModel.three_lt_axial` uses `Z_gt`.
  `NavierStokes.LeiRen.LinearModel.three_lt_coneSize_of_amplitude` and
  `NavierStokes.LeiRen.ExitTransfer.coneSize_gt` use `abs_H_lt_of_chi_le` and
  `mem_Ioo_of_abs_H_lt`. `NavierStokes.LeiRen.LinearModel.three_lt_coneSize_of_pressureBounds`
  uses `PressureBounds.sign`, and `NavierStokes.LeiRen.LinearModel.exists_model` uses
  `pressureBounds_reference`. `NavierStokes.LeiRen.LinearModel.three_lt_coneSize` uses
  `pressureData_sign`.

## What stays open

The statements hold for all parameters in the stated ranges. They concern the axis data only.
The construction of the default library keeps the cutoff parameters that it obtains from the
existential theorem; this module proves no relation between those and the explicit pair. The
two numbers `j/5` and `j/500` are not claimed to be the largest that work. Under
`PressureBounds` no bound for `Z∗` without the condition on `H∗` is stated. Nothing is proved
about a simulation.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*, Section B.1: the axis data (B.1) and the cutoff
  choice (B.2).
* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3, Section 6.1: the choice `σ₀ = j/500` and, in the proof of the exit bound
  for the linear model, the inclusion of `{χ_c ≤ 99/100}` in `[-j/4, -j/5]` and the lower bound
  for `g` there. In their notation `δ = 2h`, `Z = η`, `L = d`, `L_δ = L`, `H₀ = H∗`, `g = Z∗`.
-/

noncomputable section

namespace NavierStokes.LeiRen.AxisData

open Set NavierStokes.NaturalAxisData NavierStokes.NaturalAxisRange
open scoped ContDiff

/-- For `σ > 0`: where the cutoff `χ = H∗² / (H∗² + σ²)` is at most `99/100`, `|H∗| < 10 σ`. -/
theorem abs_H_lt_of_chi_le (h j : ℝ) {σ η : ℝ} (hσ : 0 < σ)
    (hchi : chi h j σ η ≤ 99 / 100) : |H h j η| < 10 * σ := by
  have hden : 0 < (H h j η) ^ 2 + σ ^ 2 := by positivity
  have hle : (H h j η) ^ 2 ≤ 99 / 100 * ((H h j η) ^ 2 + σ ^ 2) := by
    unfold chi at hchi
    exact (div_le_iff₀ hden).mp hchi
  apply abs_lt_of_sq_lt_sq _ (by positivity)
  nlinarith [sq_pos_of_pos hσ]

/-- Assume `0 < h ≤ 1/100` and `0 < j ≤ 1/20`. On `[-1, 1]`, a value `|H∗(η)| < j/50` forces
`-j/4 < η < -j/5`. Proof idea: to the left `H∗ ≤ Dη`, on `[-j/5, 1/2]` the function `H∗` is at
least `H∗(-j/5) > j/50`, and on `[1/2, 1]` it is at least `D/2`. -/
theorem mem_Ioo_of_abs_H_lt {h j η : ℝ} (p : Parameters h j) (hη : η ∈ Icc (-1 : ℝ) 1)
    (hH : |H h j η| < j / 50) : η ∈ Ioo (-j / 4) (-j / 5) := by
  have hj := p.j_pos
  have hjle := p.j_le
  have hh := p.h_pos
  have hhle := p.h_le
  have hd : 0 ≤ d η := d_nonneg hη
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hH
  constructor
  -- the left end: for `η ≤ -j/4` the term `d U∗` is nonpositive, so `H∗ ≤ D η ≤ -(49/400) j`
  · by_contra hc
    have hle : η ≤ -j / 4 := le_of_not_gt hc
    have hU : U j η ≤ 0 := by unfold U; linarith
    have hdU : d η * U j η ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hU
    have hHle : H h j η ≤ D h * η := by unfold H; linarith
    have hDη : D h * η ≤ -(49 / 100 * (j / 4)) := by unfold D; nlinarith
    linarith
  -- the right end: for `η ≥ -j/5` the function `H∗` is above `j/50`
  · by_contra hc
    have hge : -j / 5 ≤ η := le_of_not_gt hc
    rcases le_total η (1 / 2) with hhalf | hhalf
    -- on `[-j/5, 1/2]`: `H∗(η) - H∗(-j/5)` is `η + j/5` times a nonnegative factor
    · have hfactor : H h j η - H h j (-j / 5) = (η + j / 5) *
          (9 / 2 - h - 4 * η ^ 2 - j * η / 5 + j ^ 2 / 25) := by
        unfold H U d D
        ring
      have hbracket : 0 ≤ 9 / 2 - h - 4 * η ^ 2 - j * η / 5 + j ^ 2 / 25 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ η + 1 / 2 by linarith),
          mul_nonneg hj.le (sub_nonneg.mpr hhalf), sq_nonneg j]
      have hbase : H h j (-j / 5) = j / 5 * (1 - D h - j ^ 2 / 25) := by
        unfold H U d
        ring
      have hbase_gt : j / 50 < H h j (-j / 5) := by
        rw [hbase]
        unfold D
        nlinarith [mul_pos hj hj, mul_pos hj hh]
      nlinarith [mul_nonneg (show 0 ≤ η + j / 5 by linarith) hbracket]
    -- on `[1/2, 1]`: the term `d U∗` is nonnegative, so `H∗ ≥ D η ≥ 49/200`
    · have hU : 0 ≤ U j η := by unfold U; linarith
      have hHge : D h * η ≤ H h j η := by
        unfold H
        linarith [mul_nonneg hd hU]
      have hDη : 49 / 100 * (1 / 2) ≤ D h * η := by unfold D; nlinarith
      linarith

/-- Assume `0 < h ≤ 1/100` and `0 < j ≤ 1/20`. For `-j/4 < η < -j/5` with `H∗(η) < j/50`, a
pressure with `P(η) ≤ -1` and `P'(η) ≤ 0` gives `Z∗(η) > j/5`. Here `P'(η)` is `deriv P η`.
Differentiability of `P` at `η` is not assumed; where `P` is not differentiable,
`deriv P η = 0`.

Why it matters: the radial derivative of the axial velocity of the linear model is
`-Z∗ / (2 L)`, so this is the lower bound for the axial slope where the cutoff is below `99/100`
(`LinearModel.three_lt_axial`), and it is the last step of `chi_gt_of_abs_Z_le`.
Proof idea: the four terms of `Z∗` are at least `-(3/25) j`, `-(2/25) j`, `0` and `(2/5) j`. -/
theorem Z_gt {h j η : ℝ} {P : ℝ → ℝ} (p : Parameters h j)
    (hη : η ∈ Ioo (-j / 4) (-j / 5)) (hH : H h j η < j / 50)
    (hP : P η ≤ -1) (hP' : deriv P η ≤ 0) : j / 5 < Z h j P η := by
  have hj := p.j_pos
  have hjle := p.j_le
  have hh := p.h_pos
  have hhle := p.h_le
  have hηn : η < 0 := by linarith [hη.2]
  have hI : η ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hη.1, hη.2]
  have hU : 0 < U j η := by unfold U; linarith [hη.1]
  have hUj : U j η < j / 5 := by unfold U; linarith [hη.2]
  have hA : 1 / 2 < A h ∧ A h ≤ 51 / 100 := by
    unfold A
    constructor <;> linarith
  -- the inertial term `A (1 - 2ηU) U` is below `(3/25) j`
  have hprod : -η * U j η ≤ 1 / 80 * (1 / 100) :=
    mul_le_mul (by linarith [hη.1]) (by linarith) hU.le (by norm_num)
  have hfactor : 1 - 2 * η * U j η ≤ 11 / 10 := by linarith
  have hfactor_pos : 0 ≤ 1 - 2 * η * U j η := by
    nlinarith [mul_pos (neg_pos.mpr hηn) hU]
  have hinertial : A h * (1 - 2 * η * U j η) * U j η ≤ 3 / 25 * j := by
    have h1 : A h * (1 - 2 * η * U j η) ≤ 51 / 100 * (11 / 10) :=
      mul_le_mul hA.2 hfactor hfactor_pos (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h1 hU.le]
  -- the pressure term `4 A η P` is above `(2/5) j`
  have hpressure : 2 / 5 * j < 4 * A h * η * P η := by
    have h1 : -η ≤ η * P η := by nlinarith
    have h2 : 4 * A h * -η ≤ 4 * A h * (η * P η) :=
      mul_le_mul_of_nonneg_left h1 (by linarith [hA.1])
    have h3 : 2 * -η ≤ 4 * A h * -η := by
      nlinarith [mul_pos (neg_pos.mpr hηn) (show 0 < A h - 1 / 2 by linarith [hA.1])]
    have h4 : 4 * A h * η * P η = 4 * A h * (η * P η) := by ring
    linarith [hη.2]
  have hderiv : d η * deriv P η ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (d_nonneg hI) hP'
  unfold Z
  linarith

/-- The bound on `H∗` in `Z_gt` cannot be dropped: for `h = 1/100`, `j = 1/20` and the constant
pressure `-1`, the point `η = -201/20000` lies in `(-j/4, -j/5)` and `Z∗(η) < 0`.

Why it matters: the hypothesis `H∗(η) < j/50` of `Z_gt` is needed, also for a pressure with
`PressureData` (`pressureData_const`). One example.
Proof idea: the derivative of the constant pressure is zero, and the rest is a computation
with rational numbers. -/
theorem Z_neg_example :
    (-201 / 20000 : ℝ) ∈ Ioo (-(1 / 20 : ℝ) / 4) (-(1 / 20 : ℝ) / 5) ∧
      Z (1 / 100) (1 / 20) (fun _ : ℝ ↦ (-1 : ℝ)) (-201 / 20000) < 0 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [Z, A, H, D, d, U, deriv_const]
  norm_num

/-- A pressure datum with `PressureData` satisfies the two pointwise conditions of `Z_gt` at every
negative point of `[-1, 1]`. -/
theorem pressureData_sign {P : ℝ → ℝ} (pP : PressureData P) {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1)
    (hηn : η < 0) : P η ≤ -1 ∧ deriv P η ≤ 0 := by
  refine ⟨pP.negative η hη, ?_⟩
  by_contra hpos
  exact (not_lt_of_ge (pP.derivative_sign η hη))
    (mul_neg_of_neg_of_pos hηn (lt_of_not_ge hpos))

/-- **The explicit form of the cutoff choice (B.2).** For `0 < h ≤ 1/100`, `0 < j ≤ 1/20` and
every pressure datum with `PressureData`, for each `η ∈ [-1, 1]` the pointwise inequality
`|Z∗(η)| ≤ j/5` implies `χ(η) > 99/100` for the cutoff with `σ = j/500`.

Why it matters: the default library has this implication for a pair `δ∗, σ∗` whose existence
comes from compactness; here both numbers are explicit, for all parameters of the range and
every such pressure.
Proof idea: by contraposition. If `χ(η) ≤ 99/100`, then `|H∗(η)| < j/50`
(`abs_H_lt_of_chi_le`), so `η` lies in `(-j/4, -j/5)` (`mem_Ioo_of_abs_H_lt`), and there
`Z∗(η) > j/5` (`Z_gt`, with the conditions on the pressure from `pressureData_sign`). -/
@[answers zoom : lemma]
theorem chi_gt_of_abs_Z_le {h j η : ℝ} {P : ℝ → ℝ} (p : Parameters h j) (pP : PressureData P)
    (hη : η ∈ Icc (-1 : ℝ) 1) (hZ : |Z h j P η| ≤ j / 5) :
    99 / 100 < chi h j (j / 500) η := by
  by_contra hc
  have hσ : 0 < j / 500 := by linarith [p.j_pos]
  have hH : |H h j η| < j / 50 := by
    have h1 := abs_H_lt_of_chi_le h j hσ (le_of_not_gt hc)
    linarith
  have hmem := mem_Ioo_of_abs_H_lt p hη hH
  have hηn : η < 0 := by linarith [hmem.2, p.j_pos]
  obtain ⟨hP, hP'⟩ := pressureData_sign pP hη hηn
  have hgt := Z_gt p hmem (lt_of_le_of_lt (le_abs_self _) hH) hP hP'
  linarith [le_abs_self (Z h j P η)]

/-- **Explicit cutoff parameters.** The statement of
`NaturalAxisRange.exists_cutoff_parameters` with the explicit witnesses `δ∗ = j/5` and
`σ∗ = j/500`. For `0 < h ≤ 1/100`, `0 < j ≤ 1/20` and every pressure datum with `PressureData`:
`j/5` and `j/500` are positive, for every `η ∈ [-1, 1]` the inequality `|Z∗(η)| ≤ j/5` implies
`χ(η) > 99/100` for the cutoff with `σ = j/500`, and this cutoff is a smooth function of `η`.

Why it matters: the existence theorem of the default library gives no number for `σ∗`; this
gives one pair of numbers for all parameters of the range and every such pressure.
Proof idea: the implication is `chi_gt_of_abs_Z_le`. The cutoff is smooth because `H∗` is
smooth and the denominator `H∗² + σ²` is positive. -/
@[answers zoom : lemma]
theorem cutoff_parameters {h j : ℝ} {P : ℝ → ℝ} (p : Parameters h j) (pP : PressureData P) :
    0 < j / 5 ∧ 0 < j / 500 ∧
      (∀ η ∈ Icc (-1 : ℝ) 1, |Z h j P η| ≤ j / 5 → 99 / 100 < chi h j (j / 500) η) ∧
      ContDiff ℝ ∞ (chi h j (j / 500)) := by
  have hj := p.j_pos
  refine ⟨by linarith, by linarith, fun η hη hZ ↦ chi_gt_of_abs_Z_le p pP hη hZ, ?_⟩
  unfold chi
  apply ((H_contDiff h j).pow 2).div (((H_contDiff h j).pow 2).add contDiff_const)
  exact fun η ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (by linarith)))

/-- The constant pressure `-1` satisfies `PressureData`. It is the explicit instance that makes
the pressure hypothesis of `chi_gt_of_abs_Z_le`, of `cutoff_parameters` and of
`LinearModel.three_lt_coneSize` satisfiable.

Why it matters: without an instance the statements for every pressure with `PressureData`
could be empty. One example.
Proof idea: a constant function is smooth and its derivative is zero. -/
theorem pressureData_const : PressureData (fun _ : ℝ ↦ (-1 : ℝ)) :=
  ⟨contDiff_const, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩

/-- The two bounds for the axis pressure that Lei and Ren use, with an amplitude `Ps ≥ 1`:
`P ≤ -5 Ps² / (2 (1 + η²)²)` and `η P' ≥ 10 Ps² η² / (1 + η²)³` on `[-1, 1]`. They are not
equivalent to `PressureData`. No smoothness is assumed explicitly. The second bound forces `P`
to be differentiable at every `η ≠ 0` of `[-1, 1]`, because `deriv P η = 0` where `P` is not
differentiable. -/
structure PressureBounds (Ps : ℝ) (P : ℝ → ℝ) : Prop where
  /-- The amplitude is at least one. -/
  one_le : 1 ≤ Ps
  /-- The upper bound for the pressure on the closed parameter interval. -/
  le : ∀ η ∈ Icc (-1 : ℝ) 1, P η ≤ -(5 * Ps ^ 2) / (2 * (1 + η ^ 2) ^ 2)
  /-- The lower bound for `η P'` on the closed parameter interval. -/
  deriv_ge : ∀ η ∈ Icc (-1 : ℝ) 1, 10 * Ps ^ 2 * η ^ 2 / (1 + η ^ 2) ^ 3 ≤ η * deriv P η

namespace PressureBounds

variable {Ps : ℝ} {P : ℝ → ℝ}

/-- Under the pressure bounds, `P(η) ≤ -1` for `|η| ≤ 1/80`. -/
theorem le_neg_one (b : PressureBounds Ps P) {η : ℝ} (hη : |η| ≤ 1 / 80) : P η ≤ -1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hη
  have hI : η ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsq : η ^ 2 ≤ 1 / 6400 := by nlinarith
  have hden : 0 < 2 * (1 + η ^ 2) ^ 2 := by positivity
  have hPs : 1 ≤ Ps ^ 2 := by nlinarith [b.one_le]
  refine (b.le η hI).trans ?_
  rw [div_le_iff₀ hden]
  nlinarith [sq_nonneg η, sq_nonneg (η ^ 2)]

/-- Under the pressure bounds, `d(η) P'(η) ≤ 8 η` for `-1/80 ≤ η < 0`. -/
theorem d_mul_deriv_le (b : PressureBounds Ps P) {η : ℝ} (hη0 : -(1 / 80) ≤ η) (hη1 : η < 0) :
    d η * deriv P η ≤ 8 * η := by
  have hI : η ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsq : η ^ 2 ≤ 1 / 6400 := by nlinarith
  have hPs : 1 ≤ Ps ^ 2 := by nlinarith [b.one_le]
  have hden : 0 < (1 + η ^ 2) ^ 3 := by positivity
  have hd := b.deriv_ge η hI
  rw [div_le_iff₀ hden] at hd
  -- `η P' ≥ 10 η² / (1 + η²)³ ≥ 8 η² / (1 - η²)` and `η < 0`
  have hcube : (1 + η ^ 2) ^ 3 ≤ 1 + 4 * η ^ 2 := by nlinarith [sq_nonneg η, sq_nonneg (η ^ 2)]
  have hkey : 8 * η ^ 2 ≤ (1 - η ^ 2) * (η * deriv P η) := by
    by_contra hc
    have hlt : (1 - η ^ 2) * (η * deriv P η) < 8 * η ^ 2 := lt_of_not_ge hc
    have hpos : 0 ≤ η * deriv P η := by
      by_contra hneg
      have : η * deriv P η * (1 + η ^ 2) ^ 3 < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hden
      nlinarith [sq_nonneg η, sq_nonneg Ps]
    nlinarith [mul_le_mul_of_nonneg_left hcube hpos, sq_nonneg η, sq_nonneg (η ^ 2),
      mul_nonneg hpos (sq_nonneg η)]
  unfold d
  nlinarith

/-- Under the pressure bounds, the two pointwise conditions of `Z_gt` hold for
`-1/80 ≤ η < 0`: `P(η) ≤ -1` and `deriv P η ≤ 0`.

Why it matters: for `0 < j ≤ 1/20` the interval `(-j/4, -j/5)` lies in `[-1/80, 0)`, so a
pressure with the bounds of Lei and Ren has the pressure conditions of `Z_gt` and of the exit
bound of the linear model (`LinearModel.three_lt_coneSize_of_pressureBounds`).
Proof idea: `le_neg_one` gives the value; `d_mul_deriv_le` gives `d P' ≤ 8 η < 0` with
`d > 0`, so `P' ≤ 0`. -/
theorem sign (b : PressureBounds Ps P) {η : ℝ} (hη0 : -(1 / 80) ≤ η) (hη1 : η < 0) :
    P η ≤ -1 ∧ deriv P η ≤ 0 := by
  refine ⟨b.le_neg_one (by rw [abs_le]; constructor <;> linarith), ?_⟩
  have hd : 0 < d η := by unfold d; nlinarith
  have h := b.d_mul_deriv_le hη0 hη1
  by_contra hpos
  nlinarith [mul_pos hd (lt_of_not_ge hpos)]

end PressureBounds

/-- The reference pressure `P(η) = -5 Ps² / (2 (1 + η²)²)`, `Ps ≥ 1`, satisfies
`PressureBounds`.

Why it matters: the two bounds of `PressureBounds` are satisfiable, for every amplitude
`Ps ≥ 1`; `LinearModel.exists_model` uses this pressure.
Proof idea: the first bound holds with equality. The derivative is `10 Ps² η / (1 + η²)³`, so
the second bound holds with equality too. -/
theorem pressureBounds_reference {Ps : ℝ} (hPs : 1 ≤ Ps) :
    PressureBounds Ps (fun η : ℝ ↦ -(5 * Ps ^ 2) / (2 * (1 + η ^ 2) ^ 2)) := by
  refine ⟨hPs, fun η _ ↦ le_rfl, fun η _ ↦ ?_⟩
  have hden : (1 + η ^ 2) ≠ 0 := by positivity
  have hderiv : HasDerivAt (fun η : ℝ ↦ -(5 * Ps ^ 2) / (2 * (1 + η ^ 2) ^ 2))
      (10 * Ps ^ 2 * η / (1 + η ^ 2) ^ 3) η := by
    have h1 : HasDerivAt (fun η : ℝ ↦ 2 * (1 + η ^ 2) ^ 2) (2 * (2 * (1 + η ^ 2) * (2 * η))) η := by
      have h0 : HasDerivAt (fun η : ℝ ↦ 1 + η ^ 2) (2 * η) η := by
        simpa using (hasDerivAt_pow 2 η).const_add 1
      simpa using (h0.fun_pow 2).const_mul 2
    have h2 := (hasDerivAt_const η (-(5 * Ps ^ 2))).fun_div h1 (by positivity)
    convert h2 using 1
    field_simp
    ring
  rw [hderiv.deriv]
  apply le_of_eq
  field_simp

/-- The constant pressure `-1` does not satisfy `PressureBounds Ps` for any `Ps`: for `Ps ≥ 1`
the first pressure bound fails at `η = 0`. It satisfies `PressureData` (`pressureData_const`),
so `PressureData` does not imply `PressureBounds`. -/
theorem not_pressureBounds_const (Ps : ℝ) : ¬PressureBounds Ps (fun _ : ℝ ↦ (-1 : ℝ)) := by
  intro b
  have h := b.le 0 ⟨by norm_num, by norm_num⟩
  norm_num at h
  nlinarith [b.one_le]

/-- The reference pressure with the amplitude `Ps = 1` does not satisfy `PressureData`: it is
`-5/8` at `η = 1`. It satisfies `PressureBounds 1` (`pressureBounds_reference`), so
`PressureBounds` does not imply `PressureData`. -/
theorem not_pressureData_reference :
    ¬PressureData (fun η : ℝ ↦ -(5 * (1 : ℝ) ^ 2) / (2 * (1 + η ^ 2) ^ 2)) := by
  intro pP
  have h := pP.negative 1 ⟨by norm_num, le_rfl⟩
  norm_num at h

end NavierStokes.LeiRen.AxisData

end
