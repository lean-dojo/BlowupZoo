/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Grades.MajorantShift

import Euler.Transverse.Packets.Joined.Bounds.UnitBounds
import Euler.Transverse.Packets.Budgets.Amplitude
import Euler.Transverse.Packets.Joined.Fields.Pressure
public import Euler.Transverse.Packets.Joined.Corrector.Basic
import Euler.Transverse.Packets.Corrector.Bounds
public import Euler.Transverse.Packets.Budgets.Normal

/-!
# The transverse inverse: §3.4 and Lemma 3.2(b)

Section 3.4 of the paper solves, for a force `f(t, y, θ)` with zero angle mean,
`A_t + M A + m ∂_θ π = f`, `m · A = 0`,
where `m = F⁻ᵀ m₀` and `R⊥` is a constant `3 × 2` matrix whose orthonormal columns span `m₀⊥`.
Lemma 3.2(b) adds the derivative bounds in the shift convention (3.1), at the radius `R = P^c` of
the lemma: a force with spatial support in `|y| ≤ 1/2` and shift `d - 10` with the profile
`h = h₀` on `[0, t₀]` and `h = h₀ g` on `[t₀, S]` gives `A`, `A_t`, `π`, the vector potential
`Q_A = -∂_θ⁻¹(m × A/D_m)`, the curl correction `C_A = d × Q_A`, `C_{A,t}` and `dπ` of shift `d`
with profile `h`; here `g` is the propagator profile of §3.2 (iii), with `g(t₀) = 1`. The fields
are transverse, keep zero angle mean and stay in every closed set that contains the support of the
force at every time, and the curl correction makes `A + k⁻¹ C_A` exactly divergence free.
Proposition 3.1 uses the step in §3.5 for the oscillatory coefficients of each packet.

## How it works

The equations contain no derivatives in `y` or `θ`, so we solve them separately at each point. When
`t₀ > 0` we first solve on the history interval `[0, t₀]`: the displacement `η = F R⊥ ξ`, with `ξ`
vanishing at both ends, solves the variational problem (3.27). The pressure Hessian is bounded
above, `H ≤ K₊ I`, and (3.11) makes `K₊ S²` small, so the action is coercive. Integration by parts
gives the strong equation (3.28). The residual `f - A_t - M A` is then parallel to `m`, and its
coefficient is `∂_θ π` for the pressure `π` of (3.29). After `t₀` we solve the first-order
equation (3.30) forward from `a(t₀) = ξ_t(t₀)`, or from zero when `t₀ = 0`, and the propagator bound
of §3.2 (iii) controls it with the profile `g`, never with a Gronwall factor exponential in the
matrix norm. Each spatial derivative solves the same equations with lower derivatives in its force,
and we count the shifts as in the table (3.32). The remark after the lemma treats a prescribed
terminal displacement `ξ(t₀) = ξ_T` by the split `ξ = ξ₀ + t ξ_T / t₀`; with `f = 0` this gives the
history of the primary coefficient `v` of (3.9).

## Main definitions

* `Euler.TransversePacketJoin.Budget.pressureAmplitude`,
  `Euler.TransversePacketJoin.Budget.correctorAmplitude`,
  `Euler.TransversePacketJoin.Budget.correctorTimeAmplitude`: the amplitudes of the bounds for
  `π`, `C_A` and `C_{A,t}`.
* `Euler.TransverseVariationalInverse.transverseDerivatives`: the space of (3.27).
* `Euler.TransverseFixedSpaceInverse.fixedFrameSolver`: the inverse of (3.27).
* `Euler.TransverseForwardInverse.generator`: the homogeneous part of (3.30).
* `Euler.TransversePacketEndpoint.velocityPath`: the velocity of the split
  `ξ = ξ₀ + t ξ_T / t₀`.

## Main results

* `Euler.TransversePacketJoin.Budget.velocity_bound`,
  `Euler.TransversePacketJoin.Budget.derivative_bound`: Lemma 3.2(b) for `A` and `A_t`, with
  shift `d + 3`.
* `Euler.TransversePacketJoin.Budget.pressure_bound`,
  `Euler.TransversePacketJoin.Budget.pressure_gradient_bound`: Lemma 3.2(b) for `π` and for the
  spatial gradient `∇_y π`, with shifts `d + 3` and `d + 4`.
* `Euler.TransversePacketJoin.Budget.corrector_bound`,
  `Euler.TransversePacketJoin.Budget.corrector_time_bound`: Lemma 3.2(b) for `C_A` and `C_{A,t}`,
  with shift `d + 4`.
* `Euler.TransverseFixedSpaceInverse.fixedFrameOperator_coercive`: coercivity of (3.27).
* `Euler.TransverseStrongEquation.exists_strong_of_weak_momentum`: the strong equation (3.28).
* `Euler.TransverseNormalResidual.physical_velocity_balance`: the residual parallel to `m`, and
  the pressure of (3.29).
* `Euler.TransversePacketJoin.equation`: (3.29) on `[0, S]`, across `t₀`.
* `Euler.TransversePacketJoin.vector_tangent`: `m · A = 0`.
* `Euler.TransversePacketJoin.velocityPath_supported`,
  `Euler.TransversePacketJoin.velocityPath_mean_zero`: support and zero angle mean.

## Layout

* `Frame/`: the frame `Q = F R⊥`, the normal `m = F⁻ᵀ m₀`, the Gram inverse `K_R⁻¹`, the
  coordinates of `η = F R⊥ ξ`, and the size of the generator of (3.30).
* `Variational/`: the space of (3.27) and the operator `I - J* H J` of its form, coercivity,
  factorial bounds for its coefficients and its inverse, and regularity in parameters.
* `Strong/`: the strong equation (3.28), the normal residual and the pressure of (3.29), bounds for
  the coordinate inverse, and homogeneity.
* `Fixed/`: the inverse of (3.27) on a fixed coordinate Hilbert space, its classical evolution,
  naturality and Sobolev bounds, and the inverse with prescribed terminal displacement.
* `Endpoint/`: the split `ξ = ξ₀ + t ξ_T / t₀` after Lemma 3.2: coordinates, energy, the Green
  identity, momentum, uniqueness, and neighboring-label estimates.
* `Forward/`: the generator of (3.30) and the radius condition for its coefficients.
* `Source/`: the forward solve of (3.30) on cylinder `L²` by Duhamel's formula, the pressure of
  (3.29) and its zero angle mean, the normal coefficient, `Q_A` and its time derivative, and
  parity.
* `Packets/`: the provider used in §3.5: data and forcing, the history on `[0, t₀]`, matching at
  `t₀`, the joined fields, `Q_A` and `C_A`, the budgets, the forward provider for `t₀ = 0`, the
  primary, and parity.
* `History/`: uniform-time bounds for the primary history and its dependence on the label, with
  costs polynomial in the parent bounds and in `t₀⁻¹`, used in §5.
* `Activation/`: the choice of the terminal displacement of the primary in §4.2, and the trial
  path that bounds the endpoint map.

## Implementation notes

The derivative bounds of the history inverse use bounds on `F` and `F_t` only. By the Jacobi
equation `F_tt = -HF`, one integration by parts turns the form of (3.27) into
`∫ (F R⊥ ξ_t · ζ_t - F_t R⊥ ξ_t · ζ) dt` with `ζ = F R⊥ b`
(`Euler.TransverseFixedSpaceInverse.fixedFrameOperator_eq_momentum`), which contains no `H`. So
`Euler.TransversePacketJoin.Budget` carries no bound on `H` or on `F_tt`; the Hessian enters
through the Jacobi equation and the upper bound `H ≤ K₊ I` of the coercivity.

In the component bounds of `Euler.TransversePacketJoin.Budget`, the time `t₀` is `τ`, `S` is
`D.T`, and the profile `h / h₀` is
`Euler.TransversePacketJoin.Budget.fullProfile`, equal to `1` on `[0, τ]` and
to `g (t - τ)` after it, with `g` in elapsed time. The variable `A` of the bounds is the amplitude
`h₀` of the force, and the paper's velocity `A` is `Euler.TransversePacketJoin.velocityPath`. A
force of shift `d` gives `A`, `A_t` and `π` of shift `d + 3`, and the spatial gradient `∇_y π`,
`C_A` and `C_{A,t}` of shift `d + 4`, all divided by the profile. The paper's `dπ = F⁻ᵀ ∇_y π` has
the same shift, with a factor from the bounds for `F⁻¹`: this is
`Euler.PacketCylinderField.Field.WordBound.normalized_slowPressure`, which the recursion of §3.5
applies in `Euler.PacketCylinderField.CoefficientBudget.previousPressure_bound`. The amplitudes
are linear in the forcing amplitude and come from a budget `Euler.TransversePacketJoin.Budget`
fixed by the source data before the force, the shift and the grade. The potential `Q_A` keeps the
shift of `A`, by `Euler.TransversePacketProvider.Data.potentialPath_normalized_bound`. The paper
allows ten shifts, and its table (3.32) spends at most nine; the constant factors that it absorbs
into the remaining shifts appear as explicit amplitudes. The same bounds hold for `t₀ = 0`, from
initial data bounded like the force, with one and two shifts
(`Euler.TransversePacketForward.Budget.velocity_bound` to
`Euler.TransversePacketForward.Budget.corrector_time_bound`), and for the primary history with
prescribed terminal displacement, with three and four shifts
(`Euler.TransversePacketPrimary.Budget.velocity_bound` to
`Euler.TransversePacketPrimary.Budget.corrector_time_bound`).

Proposition 3.1 uses the step in §3.5. The leading coefficient is `A₁ = α χ₁ v f_δ`, built from
the primary. For `2 ≤ p ≤ N_k`, the coefficient `A_p` solves (3.38), whose force has shift
`a_p - 10` and profile `γ H₀^(2p-2)` with `a_p`, `γ` and `H₀` from (3.39). The grade budgets
`Euler.TransversePacketJoin.Budget.gradeBudget` (for `t₀ > 0`) and
`Euler.TransversePacketForward.Budget.forward_gradeBudget` (for `t₀ = 0`, from zero initial data)
turn these bounds into `Euler.TransversePacketProvider.Solver.GradeBudget`, the form in which
the recursion of §3.5 reads them, and `Euler.TransversePacketPrimary.Budget.grade_fields` and
`Euler.TransversePacketForward.Budget.primary_profile_budget` do the same for the primary at
grade one. The fields `Q_p` and `C_p` of (3.33) are `Q_A` and `C_A` for `A = A_p`. The support in
`|y| ≤ 1/2` gives the support `{|a| ≤ ℓ/2}` of the initial high increment in Claim 3 (§3.9).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4: Lemma 3.2(b).
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1).
  Section 7, the same step in more detail, and Section 6 for the history of the primary and its
  activation data.
-/

public section

noncomputable section

namespace Euler.TransversePacketJoin.Budget

open Set ContinuousLinearMap Euler.TransversePacketProvider Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.PacketProfileRecursion Euler.ParameterWordGevrey Euler.Gevrey
  Euler.ContinuousTimeWeight
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : Budget D τ hτ hτT ι q) {raw : VectorField} (G : Forcing P D raw)
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hforce : ∀ n, block directions q (fun a ↦ pathTranslate P a
    (normalize L.fullProfile L.fullProfile_pos (HistoryData.forcingPath G))) n 0 ≤
        A * majorant L.R d n)

include hdir hA hforce

/-- **Lemma 3.2(b) for `A`, with `t₀ = τ > 0`.** Suppose the force divided by the profile
`L.fullProfile` has shift `d` with amplitude `A` in the sense of (3.1), for derivative words in
the directions `directions`. Then the velocity coefficient of (3.29), which is the history
solution of (3.27) and (3.28) on `[0, τ]` continued by (3.30), divided by the same profile, has
shift `d + 3` with amplitude `L.velocityCost * A`. -/
theorem velocity_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B G))) n 0 ≤
        (L.velocityCost*A)*majorant L.R (d+3) n :=
  amplitude_bound (fun {r} H ↦ velocityPath τ hτ hτT B (H : Forcing P D r))
    (fun H ↦ velocityPath_orbit τ hτ hτT B H)
    (fun H J a he ↦ velocityPath_eq_smul τ hτ hτT B H J a he)
    L.fullProfile L.fullProfile_pos directions q L.R L.velocityCost d (d+3)
    (fun H he ↦ L.velocity_unit_bound H directions hdir d he) G A hA hforce n

/-- **Lemma 3.2(b) for `A_t`, with `t₀ = τ > 0`.** Under the hypothesis of `velocity_bound`, the
time derivative `A_t` divided by the same profile has shift `d + 3` with amplitude
`L.derivativeCost * A`. The bound is for `A_t / h`, as in (3.1), so no derivative of the profile
appears. -/
theorem derivative_bound (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (derivativePath τ hτ hτT B G))) n 0 ≤
        (L.derivativeCost*A)*majorant L.R (d+3) n :=
  amplitude_bound (fun {r} H ↦ derivativePath τ hτ hτT B (H : Forcing P D r))
    (fun H ↦ derivativePath_orbit τ hτ hτT B H)
    (fun H J a he ↦ derivativePath_eq_smul τ hτ hτT B H J a he)
    L.fullProfile L.fullProfile_pos directions q L.R L.derivativeCost d (d+3)
    (fun H he ↦ L.derivative_unit_bound H directions hdir d he) G A hA hforce n

end Euler.TransversePacketJoin.Budget

/-!
## The pressure and the curl correction

For derivative words in `standardDirection`, the angle and the three spatial axes of the
cylinder, the bounds for `A` and `A_t` hold with the single amplitude `L.commonCost`. A second
budget `Euler.TransversePacketJoin.NormalBudget`, with bounds for `F⁻¹`, `M` and `1/D_m`, then
gives the bounds for `π`, `∇_y π`, `C_A` and `C_{A,t}`. Both budgets are fixed by the source data
before the force. All six bounds hold at the radius `L.R` and the Sobolev order `q` of the force,
and they spend at most four of the ten shifts that Lemma 3.2(b) allows.
-/

namespace Euler.TransversePacketJoin.Budget

open Set ContinuousLinearMap Euler.TransversePacketProvider Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.PacketProfileRecursion Euler.ParameterWordGevrey Euler.Gevrey
  Euler.ContinuousTimeWeight Euler.CylinderSobolev Euler.SourceNormalResidualBounds
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {q : ℕ}
  (L : Budget D τ hτ hτT (Fin 4) q) (N : NormalBudget D q L.R)

/-- The amplitude of the pressure bound. -/
@[expose] def pressureAmplitude : ℝ := P*pressureCost (Fin 4) q N.Ri N.C N.C 1 L.commonCost
/-- The amplitude of the corrector bound. -/
@[expose] def correctorAmplitude : ℝ := 27*N.blockAmplitude^2*(P*L.commonCost)
/-- The amplitude of the bound on the time derivative of the corrector. -/
@[expose] def correctorTimeAmplitude : ℝ := 108*N.blockAmplitude^2*(P*L.commonCost)

variable {raw : VectorField} (G : Forcing P D raw) (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hforce : ∀ n, block standardDirection q (fun a ↦ pathTranslate P a
    (normalize L.fullProfile L.fullProfile_pos (HistoryData.forcingPath G))) n 0 ≤
        A * majorant L.R d n)

include hA hforce

/-- `velocity_bound` for the cylinder directions, with the amplitude `L.commonCost * A`. -/
theorem velocity_common_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B G))) n 0 ≤
        (L.commonCost*A)*majorant L.R (d+3) n :=
  (L.velocity_bound G standardDirection standardDirection_norm_le A hA d hforce n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L.velocityCost_le_common hA)
      (majorant_nonneg L.R (zero_le_one.trans L.radius_bounds.1) (d+3) n))

/-- `derivative_bound` for the cylinder directions, with the amplitude `L.commonCost * A`. -/
theorem derivative_common_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (derivativePath τ hτ hτT B G))) n 0 ≤
        (L.commonCost*A)*majorant L.R (d+3) n :=
  (L.derivative_bound G standardDirection standardDirection_norm_le A hA d hforce n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L.derivativeCost_le_common hA)
      (majorant_nonneg L.R (zero_le_one.trans L.radius_bounds.1) (d+3) n))

/-- **Lemma 3.2(b) for `π`, with `t₀ = τ > 0`.** If the force divided by `L.fullProfile` has
shift `d` with amplitude `A`, then the pressure `π` of (3.29) divided by the same profile has
shift `d + 3` with amplitude `L.pressureAmplitude N * A`. -/
theorem pressure_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (pressurePath τ hτ hτT B G))) n 0 ≤
        (L.pressureAmplitude (P := P) N*A)*majorant L.R (d+3) n := by
  have hf (j : ℕ) : block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (HistoryData.forcingPath G))) j 0 ≤ A *
          majorant L.R (d + 3) j :=
    (hforce j).trans (mul_le_mul_of_nonneg_left
      (majorant_mono_shift L.R L.radius_bounds.1 d (d+3) j (by omega)) hA)
  have h := source_pressure_bound τ hτ hτT B G L.fullProfile L.fullProfile_pos
    standardDirection standardDirection_norm_le q N.Rc N.C N.C N.Ri L.R A (L.commonCost*A)
    N.Rc_nonneg N.C_nonneg N.C_nonneg hA (mul_nonneg L.commonCost_nonneg hA)
    N.inverse_radius N.pressure_radius N.normal_bound N.strain_bound (d+3) hf
    (L.velocity_common_bound G A hA d hforce) n
  exact h.trans_eq (by unfold pressureAmplitude pressureCost; ring)

/-- **Lemma 3.2(b) for `∇_y π`, with `t₀ = τ > 0`.** Under the hypothesis of `pressure_bound`,
the spatial gradient `∇_y π` divided by `L.fullProfile` has shift `d + 4` with amplitude
`3 * L.pressureAmplitude N * A`. The paper's `dπ = F⁻ᵀ ∇_y π` has the same shift, with a factor
from the bounds for `F⁻¹` (`Euler.PacketCylinderField.Field.WordBound.normalized_slowPressure`). -/
theorem pressure_gradient_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (scalarGradientField τ hτ hτT B G).path)) n 0 ≤
        (3*L.pressureAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  have h := scalarGradientField_normalized_bound τ hτ hτT B G L.fullProfile L.fullProfile_pos
    q L.R (L.pressureAmplitude (P := P) N*A) (d+3) (L.pressure_bound N G A hA d hforce) n
  simpa only [show d+3+1=d+4 by omega,mul_assoc] using h

/-- **Lemma 3.2(b) for `C_A`, with `t₀ = τ > 0`.** Under the hypothesis of `pressure_bound`, the
curl correction `C_A = d × Q_A` divided by `L.fullProfile` has shift `d + 4` with amplitude
`L.correctorAmplitude N * A`. -/
theorem corrector_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (correctorPath τ hτ hτT B G))) n 0 ≤
        (L.correctorAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  have hc := N.coefficient_bounds
  have h := D.correctorPath_normalized_bound (velocityPath τ hτ hτT B G)
    (velocityPath_orbit τ hτ hτT B G) L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (L.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg L.commonCost_nonneg hA) N.radius (d+3)
    (L.velocity_common_bound G A hA d hforce)
    (fun j a ↦ (hc.2.2 j a).2.2.1) (fun j a ↦ (hc.2.2 j a).1) n
  rw [show d+3+1=d+4 by omega] at h
  exact h.trans_eq (by unfold correctorAmplitude NormalBudget.blockAmplitude; ring)

/-- **Lemma 3.2(b) for `C_{A,t}`, with `t₀ = τ > 0`.** Under the hypothesis of `pressure_bound`,
the time derivative of `C_A` divided by `L.fullProfile` has shift `d + 4` with amplitude
`L.correctorTimeAmplitude N * A`. -/
theorem corrector_time_bound (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (correctorTimePath τ hτ hτT B G))) n 0 ≤
        (L.correctorTimeAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  have hc := N.coefficient_bounds
  have h := D.correctorTimePath_normalized_bound
    (velocityPath τ hτ hτT B G) (derivativePath τ hτ hτT B G)
    (velocityPath_orbit τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (L.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg L.commonCost_nonneg hA) N.radius (d+3)
    (L.velocity_common_bound G A hA d hforce)
    (L.derivative_common_bound G A hA d hforce)
    (fun j a ↦ (hc.2.2 j a).2.2.1) (fun j a ↦ (hc.2.2 j a).2.2.2)
    (fun j a ↦ (hc.2.2 j a).1) (fun j a ↦ (hc.2.2 j a).2.1) n
  rw [show d+3+1=d+4 by omega] at h
  exact h.trans_eq (by unfold correctorTimeAmplitude NormalBudget.blockAmplitude; ring)

end Euler.TransversePacketJoin.Budget
