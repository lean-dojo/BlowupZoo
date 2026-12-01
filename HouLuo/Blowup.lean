/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HouLuo.Functional
import CAS.CEGA
import CAS.ExactTactic
import CAS.IntegrationTactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PDE.Analysis.Calculus.Parity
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
Section 4 proves when it is written out. `HouLuo.lifespan_lt` bounds the lifespan: a solution on
`[0, T]` has `T < π L / √(2 I₀)`. `HouLuo.exists_blowup` is the theorem in the words of the
paper: there are smooth periodic data without a global solution. `HouLuo.sine_blowup` names such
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
| no time is stated | `lifespan_lt` | Better in Lean (6) |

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
   `lifespan_lt` states the bound `T < π L / √(2 I₀)` and proves it by another comparison
   (`QuadraticSystem.right_endpoint_lt_arctan_of_deriv_ge`). The constant of the bound is not
   optimal.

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
  `T < π / √(c I (0))` (`QuadraticSystem.right_endpoint_lt_arctan_of_deriv_ge`: the energy
  `J² - (2 c / 3) w³` of a primitive `w` of `J` is nondecreasing, which bounds the derivative of
  `arctan √(2 (w - w (0)) / (3 w (0)))` from below).

## The files

| Files | Content | Paper |
| --- | --- | --- |
| `Model` | the class of solutions, with the velocity (4.1) | (1.7), (4.1) |
| `Regularity`, `Uniqueness` | regularity; equal data give equal solutions | Section 4 |
| `Symmetry` | the solution stays in the class of the data | Section 4 |
| `Kernel`, `Representation` | Lemma 4.1 | (4.2), (4.3), (4.4) |
| `Convolution`, `Form` | Lemma 4.2 | (4.5) |
| `HalfPeriod`, `Functional` | `I`, `J`, `I' ≥ J`, `J' ≥ (2 / L²) I²` | (4.7), (4.8) |
| `ArctanComparison` | the scalar step, a general lemma that is to move to LeanPDE | (4.9) |
| `Blowup` | the theorems and the sine data | Theorem 2.1 |

The general analysis that these files use is in LeanPDE:

* `PDE.Analysis.Fourier.HilbertTransform.Periodic.LogSinePotential`: the log-sine potential
  `logSinePotential`, which is the velocity (4.1), with its continuity, its derivative and the
  half-period formula (4.4);
* `PDE.Analysis.Fourier.HilbertTransform.Periodic.Multiplier`: `u_x = Hω`, (1.1), as an identity
  of Fourier coefficients, and the `L²` bounds of the velocity and its derivative;
* `PDE.Analysis.Calculus.Transport.MinimumPrinciple`: the minimum principle behind the signs;
* `PDE.Analysis.Calculus.Periodic`, `PDE.Analysis.Calculus.SliceDerivative`,
  `PDE.Analysis.Calculus.Parity`, `PDE.Analysis.Integration.BoundedIntegrand`,
  `PDE.Analysis.Integration.DerivativeEnergy`, `PDE.Analysis.Integration.HalfLineInequality`,
  `PDE.Analysis.Convolution.ExponentialWeight`: periodic and odd functions, fields on a closed
  time slab, integrals with a bounded integrand, an inequality on a half-line and a weighted
  translate.

## Main results

* `HouLuo.blowup`: no global solution from the data of Section 4 of the paper.
* `HouLuo.lifespan_lt`: a solution on `[0, T]` from such data has `T < π L / √(2 I₀)`.
* `HouLuo.lifespan_lt_of`, `HouLuo.blowup_of`, `HouLuo.sine_lifespan_lt_of` (all): the same with
  the constants of the argument as variables, for every constant `C` of the scalar comparison
  (`HouLuo.ScalarComparison`) and every coefficient `κ > 0` of `J' ≥ (κ / L²) I²`
  (`HouLuo.SecondInequality`): `T < C √(2 / κ) L / √(2 I₀)`. The paper's constants are `C = π`
  (`HouLuo.scalarComparison_pi`) and `κ = 2` (`HouLuo.secondInequality_two`), and the three
  theorems above are these at `π` and `2`.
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
open PDE.Solution.Singularity.FiniteTime.QuadraticSystem (right_endpoint_lt_arctan_of_deriv_ge)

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

/-- The scalar comparison with the constant `C`: for `c > 0`, real functions `I` and `J`,
continuous on `[t₀, T]` and differentiable inside, with `I' ≥ J`, `J' ≥ c I²`, `I (t₀) > 0` and
`J (t₀) ≥ 0` on `(t₀, T)`, have `T < t₀ + C / √(c I (t₀))`. -/
abbrev ScalarComparison (C : ℝ) : Prop :=
  ∀ (I J : ℝ → ℝ) (c t₀ T : ℝ), 0 < c → 0 < I t₀ → 0 ≤ J t₀ →
    ContinuousOn I (Icc t₀ T) → ContinuousOn J (Icc t₀ T) → DifferentiableOn ℝ I (Ioo t₀ T) →
    DifferentiableOn ℝ J (Ioo t₀ T) → (∀ t ∈ Ioo t₀ T, J t ≤ deriv I t) →
    (∀ t ∈ Ioo t₀ T, c * I t ^ 2 ≤ deriv J t) → T < t₀ + C / √(c * I t₀)

/-- The second differential inequality with the coefficient `κ`: along every solution from
admissible data, `J' ≥ (κ / L²) I²` for `0 < t < T`, with `I` and `J` the functionals `moment` and
`mixedMoment`. -/
abbrev SecondInequality (κ : ℝ) : Prop :=
  ∀ (L T : ℝ) (ω θ : ℝ → ℝ → ℝ), IsSolution L T ω θ → 0 < L →
    IsAdmissible L (ω · 0) (θ · 0) → ∀ t ∈ Ioo 0 T,
      κ / L ^ 2 * moment L (θ · t) ^ 2 ≤ deriv (fun s ↦ mixedMoment L (ω · s) (θ · s)) t

/-- The lifespan bound with the constant `C`: every solution on `[0, T]` from data of Section 4
of the paper, with `I₀ > 0`, has `T < C L / √(2 I₀)`. -/
abbrev LifespanBound (C : ℝ) : Prop :=
  ∀ (L T : ℝ) (ω θ : ℝ → ℝ → ℝ), 0 < L → IsSolution L T ω θ → (ω · 0).Odd →
    (deriv (θ · 0)).Odd → (∀ x ∈ Icc 0 (L / 2), 0 ≤ ω x 0) →
    (∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv (θ · 0) x) → 0 < moment L (θ · 0) →
    T < C * L / √(2 * moment L (θ · 0))

/-- LeanPDE's `QuadraticSystem.right_endpoint_lt_arctan_of_deriv_ge` is the scalar comparison with
the constant `π`, which the paper uses. -/
theorem scalarComparison_pi : ScalarComparison π :=
  fun I J c t₀ T hc hI hJ h1 h2 h3 h4 h5 h6 ↦ right_endpoint_lt_arctan_of_deriv_ge (I := I) (J := J)
    (c := c) (t₀ := t₀) (T := T) hc hI hJ h1 h2 h3 h4 h5 h6

/-- The second inequality of the paper, `IsSolution.le_deriv_mixedMoment`, has the coefficient
`2`. -/
theorem secondInequality_two : SecondInequality 2 :=
  fun _ _ _ _ h hL h₀ _ ht ↦ h.le_deriv_mixedMoment hL h₀ ht

/-- Every constant of the scalar comparison is positive: the comparison applies to the pair
`I = 1`, `J = 0` on the interval `[0, 0]`. -/
theorem ScalarComparison.pos {C : ℝ} (hC : ScalarComparison C) : 0 < C := by
  have h := hC (fun _ ↦ 1) (fun _ ↦ 0) 1 0 0 one_pos one_pos le_rfl continuousOn_const
    continuousOn_const (differentiableOn_const _) (differentiableOn_const _)
    (fun _ ht ↦ absurd ht (by simp)) (fun _ ht ↦ absurd ht (by simp))
  simpa using h

/-- **The lifespan from the constants of the argument.** For every constant `C` of the scalar
comparison and every coefficient `κ > 0` of the second inequality, a solution on `[0, T]` from data
with `ω₀` and `θ₀ₓ` odd and nonnegative on `[0, L / 2]` and `I₀ > 0` has
`T < C √(2 / κ) L / √(2 I₀)`. The comparison applies to `I` and `J` with `c = κ / L²`.
`lifespan_lt` is the case `C = π`, `κ = 2`. -/
theorem lifespan_lt_of {C κ : ℝ} (hC : ScalarComparison C) (hκ : SecondInequality κ)
    (hpos : 0 < κ) (hL : 0 < L) (h : IsSolution L T ω θ) (hω : (ω · 0).Odd)
    (hθ : (deriv (θ · 0)).Odd) (hω₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ ω x 0)
    (hθ₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv (θ · 0) x) (hI : 0 < moment L (θ · 0)) :
    T < C * √(2 / κ) * L / √(2 * moment L (θ · 0)) := by
  have hC0 := hC.pos
  rcases le_or_gt T 0 with hT | hT
  · exact hT.trans_lt (by positivity)
  have h₀ := h.isAdmissible_zero hT hω hθ hω₀ hθ₀
  have key := hC (fun t ↦ moment L (θ · t)) (fun t ↦ mixedMoment L (ω · t) (θ · t))
    (κ / L ^ 2) 0 T (by positivity) hI (h.mixedMoment_nonneg hL h₀ ⟨le_rfl, hT.le⟩)
    (h.continuousOn_moment hL hT h₀) (h.continuousOn_mixedMoment hL hT h₀)
    (fun t ht ↦ (h.hasDerivAt_moment hL h₀ ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (h.differentiableAt_mixedMoment hL h₀ ht).differentiableWithinAt)
    (fun t ht ↦ h.mixedMoment_le_deriv_moment hL h₀ ht) (fun t ht ↦ hκ L T ω θ h hL h₀ t ht)
  have e : √(κ / L ^ 2 * moment L (θ · 0)) = √κ * √(moment L (θ · 0)) / L := by
    rw [show κ / L ^ 2 * moment L (θ · 0) = κ * moment L (θ · 0) / L ^ 2 by ring,
      sqrt_div' _ (sq_nonneg L), sqrt_sq hL.le, sqrt_mul hpos.le]
  rw [zero_add, e] at key
  rw [sqrt_div' 2 hpos.le, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  convert key using 1
  have h1 := sqrt_pos.2 hpos
  have h2 := sqrt_pos.2 hI
  field_simp

/-- **Lifespan of the Hou–Luo model.** A solution on `[0, T]` from data with `ω₀` and `θ₀ₓ` odd
and nonnegative on `[0, L / 2]` and `I₀ = ∫₀^{L/2} (θ₀ (x) - θ₀ (0)) cot (π x / L) dx > 0` has
`T < π L / √(2 I₀)`. This is `lifespan_lt_of` at the constants `π` and `2` of the paper. -/
theorem lifespan_lt (hL : 0 < L) (h : IsSolution L T ω θ) (hω : (ω · 0).Odd)
    (hθ : (deriv (θ · 0)).Odd) (hω₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ ω x 0)
    (hθ₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv (θ · 0) x) (hI : 0 < moment L (θ · 0)) :
    T < π * L / √(2 * moment L (θ · 0)) := by
  have key := lifespan_lt_of scalarComparison_pi secondInequality_two two_pos hL h hω hθ hω₀ hθ₀ hI
  rwa [div_self two_ne_zero, sqrt_one, mul_one] at key

/-- **Blowup from the constants of the argument.** For every constant `C` of the scalar comparison
and every coefficient `κ > 0` of the second inequality, the model has no global solution from data
with `ω₀` and `θ₀ₓ` odd and nonnegative on `[0, L / 2]` and `I₀ > 0`: a solution on `[0, T]` for
`T = C √(2 / κ) L / √(2 I₀)` would have `T < T` by `lifespan_lt_of`. `blowup` is the case `C = π`,
`κ = 2`. -/
theorem blowup_of {C κ : ℝ} (hC : ScalarComparison C) (hκ : SecondInequality κ) (hpos : 0 < κ)
    (hL : 0 < L) (hω : ω₀.Odd) (hθ : (deriv θ₀).Odd)
    (hω₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ ω₀ x) (hθ₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv θ₀ x)
    (hI : 0 < moment L θ₀) :
    ¬ ∃ ω θ : ℝ → ℝ → ℝ,
      (∀ T > 0, IsSolution L T ω θ) ∧ (∀ x, ω x 0 = ω₀ x) ∧ (∀ x, θ x 0 = θ₀ x) := by
  rintro ⟨ω, θ, hsol, hω0, hθ0⟩
  obtain rfl : (ω · 0) = ω₀ := funext hω0
  obtain rfl : (θ · 0) = θ₀ := funext hθ0
  have hC0 := hC.pos
  have hT : 0 < C * √(2 / κ) * L / √(2 * moment L (θ · 0)) := by positivity
  exact lt_irrefl _ (lifespan_lt_of hC hκ hpos hL (hsol _ hT) hω hθ hω₀ hθ₀ hI)

/-- **Finite-time blowup of the Hou–Luo model**, the periodic case of Theorem 2.1 of Choi, Hou,
Kiselev, Luo, Šverák and Yao as Section 4 of the paper proves it. For data `ω₀`, `θ₀` with `ω₀`
and `θ₀ₓ` odd and nonnegative on `[0, L / 2]` and
`∫₀^{L/2} (θ₀ (x) - θ₀ (0)) cot (π x / L) dx > 0`, the model has no global solution of the class
`IsSolution`. This is `blowup_of` at the constants `π` and `2` of the paper. -/
theorem blowup (hL : 0 < L) (hω : ω₀.Odd) (hθ : (deriv θ₀).Odd)
    (hω₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ ω₀ x) (hθ₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv θ₀ x)
    (hI : 0 < moment L θ₀) :
    ¬ ∃ ω θ : ℝ → ℝ → ℝ,
      (∀ T > 0, IsSolution L T ω θ) ∧ (∀ x, ω x 0 = ω₀ x) ∧ (∀ x, θ x 0 = θ₀ x) :=
  blowup_of scalarComparison_pi secondInequality_two two_pos hL hω hθ hω₀ hθ₀ hI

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

/-- **Lifespan from sine data, for every lifespan constant.** If every solution on `[0, T]` from
data of Section 4 has `T < C L / √(2 I₀)`, then for `A ≥ 0` and `B > 0` a solution of period `L`
on `[0, T]` from the vorticity `A sin (2 π x / L)` and the temperature `B (1 - cos (2 π x / L))`
has `T < C L / √(2 B L / π)`: these data are of Section 4 with `I₀ = B L / π`
(`moment_one_sub_cos`). -/
theorem sine_lifespan_lt_of {C : ℝ} (hC : LifespanBound C) (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 < B)
    (h : IsSolution L T ω θ) (hω : ∀ x, ω x 0 = A * sin (2 * π * x / L))
    (hθ : ∀ x, θ x 0 = B * (1 - cos (2 * π * x / L))) : T < C * L / √(2 * (B * L / π)) := by
  obtain ⟨h1, h2, h3, h4⟩ := sine_data hL hA B hB.le
  have e1 : (ω · 0) = fun x ↦ A * sin (2 * π * x / L) := funext hω
  have e2 : (θ · 0) = fun x ↦ B * (1 - cos (2 * π * x / L)) := funext hθ
  have hm := moment_one_sub_cos hL B
  have key := hC L T ω θ hL h (e1 ▸ h1) (e2 ▸ h2) (fun x hx ↦ (hω x).symm ▸ h3 x hx)
    (fun x hx ↦ e2 ▸ h4 x hx) (by rw [e2, hm]; positivity)
  rwa [e2, hm] at key

/-- **Lifespan from sine data.** For `A ≥ 0` and `B > 0`, a solution of the Hou–Luo model of
period `L` on `[0, T]` from the vorticity `A sin (2 π x / L)` and the temperature
`B (1 - cos (2 π x / L))` has `T < π L / √(2 B L / π)`: `sine_lifespan_lt_of` with the lifespan
constant `π` of `lifespan_lt`. -/
theorem sine_lifespan_lt (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 < B) (h : IsSolution L T ω θ)
    (hω : ∀ x, ω x 0 = A * sin (2 * π * x / L))
    (hθ : ∀ x, θ x 0 = B * (1 - cos (2 * π * x / L))) : T < π * L / √(2 * (B * L / π)) :=
  sine_lifespan_lt_of (fun _ _ _ _ hL h hω hθ hω₀ hθ₀ hI ↦ lifespan_lt hL h hω hθ hω₀ hθ₀ hI)
    hL hA hB h hω hθ

/-- A solution of the Hou–Luo model of period `1` from the vorticity `sin (2 π x)` and the
temperature `1 - cos (2 π x)` lives less than `3.94` units of time. -/
theorem sine_lifespan_lt_one (h : IsSolution 1 T ω θ) (hω : ∀ x, ω x 0 = sin (2 * π * x))
    (hθ : ∀ x, θ x 0 = 1 - cos (2 * π * x)) : T < 3.94 := by
  have key := sine_lifespan_lt (A := 1) (B := 1) one_pos zero_le_one one_pos h
    (fun x ↦ by rw [hω, one_mul, div_one]) (fun x ↦ by rw [hθ, one_mul, div_one])
  have hnum : π * 1 / √(2 * (1 * 1 / π)) < 3.94 := by
    cega
  exact key.trans hnum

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
