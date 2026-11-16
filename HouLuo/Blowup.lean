/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
module

public import HouLuo.Functional
import CAS.CEGA
import CAS.ExactTactic
import CAS.IntegrationTactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PDE.Analysis.Calculus.Parity.Primitive
import HouLuo.ArctanComparison

/-!
# Finite-time blowup of the Hou–Luo model on the circle

The Hou–Luo model is the system

`ω_t + u ω_x = θ_x`, `θ_t + u θ_x = 0`, `u_x = Hω`,

of period `L` in `x`, with `H` the periodic Hilbert transform. Luo and Hou proposed it for the
dynamics on the wall in their scenario of a singularity of the axisymmetric Euler equations:
`ω` stands for the angular vorticity on the wall and `θ` for the square of the swirl, or for the
temperature of the Boussinesq system in a half plane. It is the model of level 4 of the blowup
ladder (`DeGregorio.blowup`, on the real line) with the stretching term `u_x ω` replaced by the
derivative `θ_x` of a second, transported field. Level 5 is the planar Boussinesq system with a
force.

`HouLuo.blowup` is the periodic case of Theorem 2.1 of Choi, Hou, Kiselev, Luo, Šverák and Yao,
for all the data of Section 4 of the paper: if `ω₀` and `θ₀ₓ` are odd and nonnegative on the half
period `[0, L / 2]` and `I₀ = ∫₀^{L/2} (θ₀ (x) - θ₀ (0)) cot (π x / L) dx > 0`, the model has no
solution on `[0, ∞)` with `ω` of class `C¹` and `θ` of class `C²`. The paper states this for
smooth solutions. The larger class is a statement of this library: it is what the argument of
Section 4 proves when it is written out. `HouLuo.lifespan_lt_arctan` bounds the lifespan:
a solution on `[0, T]` has `T < π L / √(2 I₀)`. The previous `lifespan_lt` statement is retained
as a corollary. `HouLuo.exists_blowup` is the theorem in the words of the paper: there are smooth
periodic data without a global solution. `HouLuo.sine_blowup` names such
data: `A sin (2 π x / L)` and `B (1 - cos (2 π x / L))` with `A ≥ 0`, `B > 0`, for which
`I₀ = B L / π`.

## The statement and the paper

| Paper, Sections 2.1 and 4 | Lean | Reading |
| --- | --- | --- |
| period `L`, `x ∈ S¹` | `periodic_vorticity`, `periodic_temperature` | Same |
| the model (1.7a), (1.7b) | `vorticity_eq`, `temperature_eq` | Same |
| the velocity `u = Qω`, (4.1) | LeanPDE's `logSinePotential` | Same |
| `u_x = Hω`, (1.1) | LeanPDE's `fourierCoeffOn_logSinePotential_deriv` | Same, different form (1) |
| a smooth global solution | `∀ T > 0, IsSolution L T ω θ` | Better in Lean: a larger class (2) |
| smooth periodic data | no hypothesis on `ω₀`, `θ₀` | Better in Lean: any data (3) |
| `ω₀`, `θ₀ₓ` odd | `hω : ω₀.Odd`, `hθ : (deriv θ₀).Odd` | Same |
| `ω₀, θ₀ₓ ≥ 0` on `[0, L / 2]` | `hω₀`, `hθ₀` | Same |
| `θ₀ (0) = 0`, "we may assume" | no hypothesis | Same, different form (4) |
| `I (0) > 0`, with `I` of (4.7) | `hI : 0 < moment L θ₀` | Same |
| no smooth global solution | `¬ ∃ ω θ, ...` | Better in Lean: none in the larger class (2) |
| Theorem 2.1, periodic case: such data exist | `exists_blowup` | Same data, conclusion of (2) |
| Theorem 2.1, the case of the real line | none | Less in Lean (5) |
| no time is stated | `lifespan_lt_arctan` | Better in Lean (6) |

1. The paper writes `u_x = Hω` with `Hω (x) = (1 / L) P.V. ∫₀ᴸ ω (y) cot (π (x - y) / L) dy` and
   then defines `u` by (4.1). LeanPDE proves, for `ω` of class `C¹`, that `u_x` is the velocity
   of `ω_x` (`PDE.Analysis.hasDerivAt_logSinePotential`) and that its Fourier coefficients are
   `-i sgn n` times those of `ω`. The principal value formula is not formalized.
2. `IsSolution L T ω θ` asks that `ω` be `C¹` and `θ` be `C²` on the closed slab `ℝ × [0, T]`.
   A smooth global solution is in this class for every `T > 0`, so the Lean conclusion excludes
   it. It also excludes the global solutions that are only `C¹ × C²`, of which Theorem 2.1 says
   nothing. This stronger conclusion is a statement of this library, proved by the argument of
   Section 4. It is not a statement of the paper.
3. The paper takes smooth data of period `L`. `blowup` asks no regularity and no period of `ω₀`
   and `θ₀`: it is stated for every pair of functions with the symmetry, the signs and `I₀ > 0`.
   The data of a solution of the class are its slice at `t = 0`, so they are `C¹`, `C²` and of
   period `L`. For data that are not, no solution of the class exists and the statement is
   vacuous. Its content is the case of `C¹ × C²` data of period `L`, which contains the smooth
   data of the paper. `exists_blowup` gives smooth data of period `L`.
4. `moment` subtracts `θ₀ (0)`, so the normalization of the paper is not needed.
5. Section 3 of the paper, on the real line with compactly supported data, is not formalized.
6. The theorem of the paper states no time; the sketch after (4.9) is quantitative.
   `lifespan_lt_arctan` gives `T < π L / √(2 I₀)` through
   `ScalarComparison.right_endpoint_lt_arctan_of_deriv_ge`. The previous `lifespan_lt` bound
   follows as a numerical corollary. Neither constant is asserted to be optimal.

The paper shows that `I` becomes infinite in finite time and concludes with a criterion of
Beale–Kato–Majda type that the solution loses smoothness. The criterion is not needed for the
statement above: on `[0, T]` the moment `I` of a solution of the class is finite. Local existence
is not proved here, nor in the paper (Section 2.1 calls it standard): the only solution this
library exhibits is the constant one, `isSolution_const`.

## How it works

Let `I (t) = moment L (θ (·, t))` and `J (t) = mixedMoment L (ω (·, t)) (θ (·, t))`, that is
`J = (2 / π) ∫₀^{L/2} (θ - θ (0)) ω cot (π x / L) dx`.

* The solution stays in the class of the data (`IsSolution.isAdmissible`). The symmetry is
  uniqueness (`IsSolution.eq_of_initial_eq`, an energy estimate that uses the `L²` bound of the
  periodic Hilbert transform, LeanPDE's `integral_sq_logSinePotential_deriv_le`) applied to the
  reflected solution. The signs are a minimum principle on the half period (LeanPDE's
  `Transport.nonneg_of_transport_ineq`), whose end points the velocity of an odd vorticity does
  not move.
* `I' ≥ J` (`IsSolution.mixedMoment_le_deriv_moment`), from Lemma 4.1 of the paper: on the half
  period the velocity is an integral of the vorticity against a kernel `K ≥ 0` with `K ≥ 2` for
  `x < y` (`velocity_mul_cot`, `two_div_pi_mul_integral_le`).
* `J' ≥ (2 / L²) I²` (`IsSolution.le_deriv_mixedMoment`), from the Cauchy–Schwarz inequality
  and Lemma 4.2 of the paper, the sign of a quadratic form of the vorticity (`form_nonneg`).
* The scalar step: `I' ≥ J`, `J' ≥ c I²`, `I (0) > 0` and `J (0) ≥ 0` on `[0, T]` force
  `T < π / √(c I (0))` (`ScalarComparison.right_endpoint_lt_arctan_of_deriv_ge`).
  The cubic energy gives a lower derivative bound for a bounded arctangent clock, without an
  optimized waiting time or a separate Riccati comparison.

## The files

| Files | Content | Paper |
| --- | --- | --- |
| `Model` | the class of solutions, with the velocity (4.1) | (1.7), (4.1) |
| `Regularity`, `Uniqueness` | regularity; equal data give equal solutions | Section 4 |
| `Symmetry` | the solution stays in the class of the data | Section 4 |
| `Kernel`, `Representation` | Lemma 4.1 | (4.2), (4.3), (4.4) |
| `Convolution`, `Form` | Lemma 4.2 | (4.5) |
| `HalfPeriod`, `Functional` | `I`, `J`, `I' ≥ J`, `J' ≥ (2 / L²) I²` | (4.7), (4.8) |
| `ArctanComparison`, `Blowup` | the scalar bound, theorems and sine data | Theorem 2.1 |

The general analysis that these files use is in LeanPDE:

* `PDE.Analysis.Fourier.HilbertTransform.Periodic.LogSinePotential`: the log-sine potential
  `logSinePotential`, which is the velocity (4.1), with its continuity, its derivative and the
  half-period formula (4.4);
* `PDE.Analysis.Fourier.HilbertTransform.Periodic.Multiplier`: `u_x = Hω`, (1.1), as an identity
  of Fourier coefficients, and the `L²` bounds of the velocity and its derivative;
* `PDE.Analysis.Calculus.Transport.MinimumPrinciple`: the minimum principle behind the signs;

The scalar comparison is in `HouLuo.ArctanComparison`, which uses Mathlib directly.

The remaining shared analysis includes:

* `PDE.Analysis.Calculus.Periodic`, `PDE.Analysis.Calculus.SliceDerivative`,
  `PDE.Analysis.Calculus.Parity.Primitive`, `PDE.Analysis.Integration.BoundedIntegrand`,
  `PDE.Analysis.Integration.DerivativeEnergy`, `PDE.Analysis.Integration.HalfLineInequality`,
  `PDE.Analysis.Convolution.ExponentialWeight`: periodic and odd functions, fields on a closed
  time slab, integrals with a bounded integrand, an inequality on a half-line and a weighted
  translate.

## Main results

* `HouLuo.blowup`: no global solution from the data of Section 4 of the paper.
* `HouLuo.lifespan_lt_arctan`: a solution on `[0, T]` has `T < π L / √(2 I₀)`.
* `HouLuo.lifespan_lt`: the previous `T < 2 L √(√3 / I₀)` bound, retained as a corollary.
* `HouLuo.sine_blowup`: no global solution from `A sin (2 π x / L)`, `B (1 - cos (2 π x / L))`.
* `HouLuo.exists_blowup`: Theorem 2.1 in the periodic case, as the paper states it.

## References

* K. Choi, T. Y. Hou, A. Kiselev, G. Luo, V. Šverák, and Y. Yao, "On the finite-time blowup of a
  one-dimensional model for the three-dimensional axisymmetric Euler equations", *Comm. Pure
  Appl. Math.* 70 (2017), no. 11, 2218-2243; numbering of arXiv:1407.4776v2, Theorem 2.1 and
  Section 4. <https://doi.org/10.1002/cpa.21697> <https://arxiv.org/abs/1407.4776v2>
* G. Luo and T. Y. Hou, "Potentially singular solutions of the 3D axisymmetric Euler equations",
  *Proc. Natl. Acad. Sci. USA* 111 (2014), no. 36, 12968-12973.
  <https://doi.org/10.1073/pnas.1405238111>
-/

@[expose] public noncomputable section

open Set Real Function
open PDE.Analysis (even_of_odd_deriv)
open HouLuo.ScalarComparison (right_endpoint_lt_arctan_of_deriv_ge)

/-- The order of smoothness `C^∞`. The scoped notation of Mathlib also makes `ω` a keyword. -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HouLuo

variable {L T A B : ℝ} {ω₀ θ₀ : ℝ → ℝ} {ω θ : ℝ → ℝ → ℝ}

/-- The data of a solution on `[0, T]`, `T > 0`, with `ω₀` and `θ₀ₓ` odd and nonnegative on
`[0, L / 2]` are in the class `IsAdmissible`. -/
theorem IsSolution.isAdmissible_zero (h : IsSolution L T ω θ) (hT : 0 < T)
    (hω : (ω · 0).Odd) (hθ : (deriv (θ · 0)).Odd) (hω₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ ω x 0)
    (hθ₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv (θ · 0) x) : IsAdmissible L (ω · 0) (θ · 0) :=
  ⟨hω, even_of_odd_deriv ((h.contDiff_temperature ⟨le_rfl, hT.le⟩).differentiable two_ne_zero)
    hθ, hω₀, hθ₀⟩

/-- **Sharper lifespan of the Hou–Luo model.** The arctangent comparison yields
`T < π L / √(2 I₀)` under the same data and regularity assumptions as `lifespan_lt`. -/
theorem lifespan_lt_arctan (hL : 0 < L) (h : IsSolution L T ω θ) (hω : (ω · 0).Odd)
    (hθ : (deriv (θ · 0)).Odd) (hω₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ ω x 0)
    (hθ₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv (θ · 0) x) (hI : 0 < moment L (θ · 0)) :
    T < π * L / √(2 * moment L (θ · 0)) := by
  rcases le_or_gt T 0 with hT | hT
  · exact hT.trans_lt (by positivity)
  have h₀ := h.isAdmissible_zero hT hω hθ hω₀ hθ₀
  have key : T < 0 + π / √(2 / L ^ 2 * moment L (θ · 0)) :=
    right_endpoint_lt_arctan_of_deriv_ge (I := fun t ↦ moment L (θ · t))
    (J := fun t ↦ mixedMoment L (ω · t) (θ · t)) (c := 2 / L ^ 2) (t₀ := 0) (T := T)
    (by positivity) hI (h.mixedMoment_nonneg hL h₀ ⟨le_rfl, hT.le⟩)
    (h.continuousOn_moment hL hT h₀) (h.continuousOn_mixedMoment hL hT h₀)
    (fun t ht ↦ (h.hasDerivAt_moment hL h₀ ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (h.differentiableAt_mixedMoment hL h₀ ht).differentiableWithinAt)
    (fun t ht ↦ h.mixedMoment_le_deriv_moment hL h₀ ht)
    (fun t ht ↦ h.le_deriv_mixedMoment hL h₀ ht)
  have e : 2 / L ^ 2 * moment L (θ · 0) = 2 * moment L (θ · 0) / L ^ 2 := by ring
  rw [zero_add, e, sqrt_div (by positivity), sqrt_sq hL.le] at key
  simpa only [div_div_eq_mul_div] using key

/-- **Lifespan of the Hou–Luo model.** This compatibility theorem retains the previous bound
`T < 2 L √(√3 / I₀)` as a consequence of the sharper `lifespan_lt_arctan`. -/
theorem lifespan_lt (hL : 0 < L) (h : IsSolution L T ω θ) (hω : (ω · 0).Odd)
    (hθ : (deriv (θ · 0)).Odd) (hω₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ ω x 0)
    (hθ₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv (θ · 0) x) (hI : 0 < moment L (θ · 0)) :
    T < 2 * L * √(√3 / moment L (θ · 0)) := by
  have key := lifespan_lt_arctan hL h hω hθ hω₀ hθ₀ hI
  have hconstant : π / √2 ≤ 2 * √(√3) := by cega
  have hscale := mul_le_mul_of_nonneg_right hconstant
    (show 0 ≤ L / √(moment L (θ · 0)) by positivity)
  have e₁ : π * L / √(2 * moment L (θ · 0)) =
      (π / √2) * (L / √(moment L (θ · 0))) := by
    rw [sqrt_mul (by norm_num)]
    ring
  have e₂ : 2 * L * √(√3 / moment L (θ · 0)) =
      (2 * √(√3)) * (L / √(moment L (θ · 0))) := by
    rw [sqrt_div (by positivity)]
    ring
  exact key.trans_le (by rw [e₁, e₂]; exact hscale)

/-- **Finite-time blowup of the Hou–Luo model**, the periodic case of Theorem 2.1 of Choi, Hou,
Kiselev, Luo, Šverák and Yao as Section 4 of the paper proves it. For data `ω₀`, `θ₀` with `ω₀`
and `θ₀ₓ` odd and nonnegative on `[0, L / 2]` and
`∫₀^{L/2} (θ₀ (x) - θ₀ (0)) cot (π x / L) dx > 0`, the model has no global solution of the class
`IsSolution`. -/
theorem blowup (hL : 0 < L) (hω : ω₀.Odd) (hθ : (deriv θ₀).Odd)
    (hω₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ ω₀ x) (hθ₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv θ₀ x)
    (hI : 0 < moment L θ₀) :
    ¬ ∃ ω θ : ℝ → ℝ → ℝ,
      (∀ T > 0, IsSolution L T ω θ) ∧ (∀ x, ω x 0 = ω₀ x) ∧ (∀ x, θ x 0 = θ₀ x) := by
  rintro ⟨ω, θ, hsol, hω0, hθ0⟩
  obtain rfl : (ω · 0) = ω₀ := funext hω0
  obtain rfl : (θ · 0) = θ₀ := funext hθ0
  have hT : 0 < 2 * L * √(√3 / moment L (θ · 0)) := by positivity
  exact lt_irrefl _ (lifespan_lt hL (hsol _ hT) hω hθ hω₀ hθ₀ hI)

/-! ### A datum -/

/-- `(1 - cos (2 a)) cot a = sin (2 a)` for every real `a`. At the zeros of `sin` both sides are
`0`, by Lean's value of a division by zero. -/
theorem one_sub_cos_mul_cot (a : ℝ) : (1 - cos (2 * a)) * cot a = sin (2 * a) := by
  rw [cot_eq_cos_div_sin, cos_two_mul, sin_two_mul]
  by_cases h : sin a = 0
  · simp [h]
  · cas using [h]

/-- The moment of the temperature `B (1 - cos (2 π x / L))` is `B L / π`. -/
theorem moment_one_sub_cos (hL : 0 < L) (B : ℝ) :
    moment L (fun x ↦ B * (1 - cos (2 * π * x / L))) = B * L / π := by
  have h : ∫ x in (0 : ℝ)..(L / 2), B * sin (2 * π * x / L) =
      B * L / (2 * π) - B * L / (2 * π) * cos (2 * π * (L / 2) / L) := by
    cas using [hL.ne']
  have e : ∀ x : ℝ, (B * (1 - cos (2 * π * x / L)) - B * (1 - cos (2 * π * 0 / L))) *
      cot (π * x / L) = B * sin (2 * π * x / L) := fun x ↦ by
    have := one_sub_cos_mul_cot (π * x / L)
    rw [show 2 * (π * x / L) = 2 * π * x / L by cas] at this
    rw [mul_zero, zero_div, cos_zero, sub_self, mul_zero, sub_zero, mul_assoc, this]
  unfold moment
  simp_rw [e]
  rw [h, show 2 * π * (L / 2) / L = π by cas using [hL.ne'], cos_pi]
  cas

/-- The data `A sin (2 π x / L)`, `B (1 - cos (2 π x / L))` with `A ≥ 0` and `B ≥ 0` satisfy the
symmetry and sign conditions of Section 4 of the paper: the vorticity and the derivative of the
temperature are odd and nonnegative on `[0, L / 2]`. -/
theorem sine_data (hL : 0 < L) (hA : 0 ≤ A) (B : ℝ) (hB : 0 ≤ B) :
    (fun x ↦ A * sin (2 * π * x / L)).Odd ∧
      (deriv fun x ↦ B * (1 - cos (2 * π * x / L))).Odd ∧
      (∀ x ∈ Icc 0 (L / 2), 0 ≤ A * sin (2 * π * x / L)) ∧
      ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv (fun x ↦ B * (1 - cos (2 * π * x / L))) x := by
  have hd : ∀ x : ℝ, deriv (fun x ↦ B * (1 - cos (2 * π * x / L))) x =
      B * (2 * π / L) * sin (2 * π * x / L) := fun x ↦ by
    cas
  have hsin : ∀ x ∈ Icc 0 (L / 2), 0 ≤ sin (2 * π * x / L) := fun x hx ↦ by
    refine sin_nonneg_of_nonneg_of_le_pi (by have := hx.1; positivity) ?_
    rw [div_le_iff₀ hL]
    cas using [mul_nonneg pi_pos.le (sub_nonneg.mpr hx.2)]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ mul_nonneg hA (hsin x hx), fun x hx ↦ ?_⟩
  · change A * sin (2 * π * -x / L) = -(A * sin (2 * π * x / L))
    rw [show 2 * π * -x / L = -(2 * π * x / L) by cas, sin_neg, mul_neg]
  · rw [hd, hd, show 2 * π * -x / L = -(2 * π * x / L) by cas, sin_neg, mul_neg]
  · rw [hd]
    exact mul_nonneg (by positivity) (hsin x hx)

/-- **Blowup from sine data.** For `A ≥ 0` and `B > 0` the Hou–Luo model of period `L` has no
global solution from the vorticity `A sin (2 π x / L)` and the temperature
`B (1 - cos (2 π x / L))`. -/
theorem sine_blowup (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 < B) :
    ¬ ∃ ω θ : ℝ → ℝ → ℝ, (∀ T > 0, IsSolution L T ω θ) ∧
      (∀ x, ω x 0 = A * sin (2 * π * x / L)) ∧ (∀ x, θ x 0 = B * (1 - cos (2 * π * x / L))) := by
  obtain ⟨h1, h2, h3, h4⟩ := sine_data hL hA B hB.le
  refine blowup hL h1 h2 h3 h4 ?_
  rw [moment_one_sub_cos hL]
  positivity

/-- **Lifespan from sine data.** For `A ≥ 0` and `B > 0`, a solution of the Hou–Luo model of
period `L` on `[0, T]` from the vorticity `A sin (2 π x / L)` and the temperature
`B (1 - cos (2 π x / L))` has `T < 2 √(√3 π L / B)`. -/
theorem sine_lifespan_lt (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 < B) (h : IsSolution L T ω θ)
    (hω : ∀ x, ω x 0 = A * sin (2 * π * x / L))
    (hθ : ∀ x, θ x 0 = B * (1 - cos (2 * π * x / L))) : T < 2 * √(√3 * π * L / B) := by
  obtain ⟨h1, h2, h3, h4⟩ := sine_data hL hA B hB.le
  have e1 : (ω · 0) = fun x ↦ A * sin (2 * π * x / L) := funext hω
  have e2 : (θ · 0) = fun x ↦ B * (1 - cos (2 * π * x / L)) := funext hθ
  have hm := moment_one_sub_cos hL B
  have key := lifespan_lt hL h (e1 ▸ h1) (e2 ▸ h2) (fun x hx ↦ (hω x).symm ▸ h3 x hx)
    (fun x hx ↦ e2 ▸ h4 x hx) (by rw [e2, hm]; positivity)
  rw [e2, hm] at key
  have e : (2 * L) ^ 2 * (√3 / (B * L / π)) = 2 ^ 2 * (√3 * π * L / B) := by
    cas using [hL.ne', hB.ne']
  have hX : √((2 * L) ^ 2 * (√3 / (B * L / π))) = 2 * L * √(√3 / (B * L / π)) := by
    rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
  have hY : √(2 ^ 2 * (√3 * π * L / B)) = 2 * √(√3 * π * L / B) := by
    rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
  rwa [← hX, e, hY] at key

/-- **Sharper lifespan from sine data.** This is `lifespan_lt_arctan` with the exact
moment `I₀ = B L / π`. -/
theorem sine_lifespan_lt_arctan (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 < B)
    (h : IsSolution L T ω θ)
    (hω : ∀ x, ω x 0 = A * sin (2 * π * x / L))
    (hθ : ∀ x, θ x 0 = B * (1 - cos (2 * π * x / L))) :
    T < π * L / √(2 * (B * L / π)) := by
  obtain ⟨h1, h2, h3, h4⟩ := sine_data hL hA B hB.le
  have e1 : (ω · 0) = fun x ↦ A * sin (2 * π * x / L) := funext hω
  have e2 : (θ · 0) = fun x ↦ B * (1 - cos (2 * π * x / L)) := funext hθ
  have hm := moment_one_sub_cos hL B
  have key := lifespan_lt_arctan hL h (e1 ▸ h1) (e2 ▸ h2)
    (fun x hx ↦ (hω x).symm ▸ h3 x hx) (fun x hx ↦ e2 ▸ h4 x hx)
    (by rw [e2, hm]; positivity)
  rwa [e2, hm] at key

/-- The unit sine data have a lifespan strictly below `3.94`, using the arctangent bound. -/
theorem sine_lifespan_lt_one_arctan (h : IsSolution 1 T ω θ)
    (hω : ∀ x, ω x 0 = sin (2 * π * x)) (hθ : ∀ x, θ x 0 = 1 - cos (2 * π * x)) :
    T < 3.94 := by
  have key := sine_lifespan_lt_arctan (A := 1) (B := 1) one_pos zero_le_one one_pos h
    (fun x ↦ by rw [hω, one_mul, div_one]) (fun x ↦ by rw [hθ, one_mul, div_one])
  have hnum : π * 1 / √(2 * (1 * 1 / π)) < 3.94 := by cega
  exact key.trans hnum

/-- A solution of the Hou–Luo model of period `1` from the vorticity `sin (2 π x)` and the
temperature `1 - cos (2 π x)` lives less than `4.67` units of time. -/
theorem sine_lifespan_lt_one (h : IsSolution 1 T ω θ) (hω : ∀ x, ω x 0 = sin (2 * π * x))
    (hθ : ∀ x, θ x 0 = 1 - cos (2 * π * x)) : T < 4.67 := by
  exact (sine_lifespan_lt_one_arctan h hω hθ).trans (by norm_num)

/-- **Theorem 2.1 of Choi, Hou, Kiselev, Luo, Šverák and Yao, periodic case.** For every period
`L > 0` there are smooth data of period `L` from which the Hou–Luo model has no global
solution of the class `IsSolution`. -/
theorem exists_blowup (hL : 0 < L) :
    ∃ ω₀ θ₀ : ℝ → ℝ, ContDiff ℝ ∞ ω₀ ∧ ContDiff ℝ ∞ θ₀ ∧ ω₀.Periodic L ∧ θ₀.Periodic L ∧
      ¬ ∃ ω θ : ℝ → ℝ → ℝ,
        (∀ T > 0, IsSolution L T ω θ) ∧ (∀ x, ω x 0 = ω₀ x) ∧ (∀ x, θ x 0 = θ₀ x) := by
  have hper : ∀ x : ℝ, 2 * π * (x + L) / L = 2 * π * x / L + 2 * π := fun x ↦ by
    cas using [hL.ne']
  refine ⟨fun x ↦ 1 * sin (2 * π * x / L), fun x ↦ 1 * (1 - cos (2 * π * x / L)),
    by fun_prop, by fun_prop, fun x ↦ ?_, fun x ↦ ?_, sine_blowup hL zero_le_one one_pos⟩
  · simp only [hper, sin_add_two_pi]
  · simp only [hper, cos_add_two_pi]

end HouLuo
