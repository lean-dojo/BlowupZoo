/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.Statements
public import EulerBlowup.Boundary.Stability.TruncatedProfile
public import EulerBlowup.Boundary.Velocity.SourceBounds
public import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
public import PDE.Fluid.Incompressible.HalfPlane.WeightedHessian
public import PDE.Spaces.Holder.ScaleInvariant
public import PDE.Analysis.Calculus.Radial.PowerSumFar
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Truncating the planar profile near the cylinder wall

## Motivation

The planar profile does not have compact support. To localize the reference profile near the
cylinder wall, Chen and Hou cut it off at the rescaled radius `ν`. Which bounds does
the truncated vorticity satisfy uniformly in `ν`, and how far is it from the profile? (step 3
of the Euler outline, Part I (6.64)-(6.67); question `bb-euler`)

## The idea

Chen and Hou truncate the Boussinesq profile at the scale `ν`, `ω̄₀ = χ_ν ω̄` with
`χ_ν(x) = χ̃(|x|/ν)²` (Part I (6.64)), and use two facts about the truncation in the rate estimate
behind (6.112) and in the far-field estimate (6.97): the strain of the truncated vorticity is
close to that of the profile, and the truncated vorticity lies, uniformly in `ν`, in the weighted
class of the 3D velocity estimates (Part I, Lemmas 6.11-6.12 with the weight
`w₂(x) = |x|²/(1 + |x|²)`).

All bounds come from the decay of the profile, `|ω̄(x)| ≲ ⟨x⟩^{ᾱ₁}` and `|∇ω̄(x)| ≲ ⟨x⟩^{ᾱ₁ - 1}`
with `-1 < ᾱ₁ < -1/3`, from the oddness of `ω̄` (which gives a factor `|x₁|` near the axis by
the mean value theorem) and from the cutoff: `χ_ν` has values in `[0, 1]`, is `1` on `|x| ≤ ν`
and `0` on `|x| ≥ 2ν`, and its gradient is `O(1/ν)` on the annulus, so `|∇χ_ν(x)| ≤ L ⟨x⟩⁻¹`
uniformly in `ν ≥ 1`. The tail `ω̄ - ω̄₀ = (1 - χ_ν) ω̄` vanishes on `|x| ≤ ν`, where the decay
leaves a factor `ν^{-1/4}` in the norm `X₁` and `ν^{-1/3}` in the strain.

## Main results

* `truncationCutoff` (definition): `χ_ν(x) = χ̃(|x|/ν)²`, with `truncationCutoff_mem_Icc`,
  `truncationCutoff_eq_one`, `truncationCutoff_eq_zero` and the gradient bound
  `exists_norm_fderiv_truncationCutoff_le`: `|∇χ_ν(x)| ≤ L ⟨x⟩⁻¹` uniformly in `ν ≥ 1` (all
  truncation cutoffs).
* `FrozenProfile.Spec.exists_abs_vorticity_le`: `|ω̄(x)| ≤ K |x₁| ⟨x⟩^{ᾱ₁ - 1}` on the open upper
  half-plane, from the oddness of `ω̄` and the decay of its gradient (all profiles with
  `P.Spec`); `FrozenProfile.Spec.exists_vorticity_decay`: the decay of `ω̄` and of `∇ω̄`.
* `exists_holder_truncatedProfile_fst`: `ω̄₀` is `1/2`-Hölder on the closed upper half-plane,
  uniformly in `ν ≥ 1` (all profiles with `P.Spec`, all truncation cutoffs).
* `exists_abs_strainAtOrigin_truncatedProfile_sub_le`: the truncation error of the strain,
  `|c_ω(ω̄₀) - c_ω(ω̄)| ≤ C ν^{-1/3}` for `ν ≥ 1` (the same scope).
* `exists_sourceNorm_truncatedProfile_le`: the weighted class uniformly in `ν`:
  `‖w₂ ω̄₀‖_{X₁} ≤ M` and `|ω̄₀(y)| ≤ M |y|` on the closed upper half-plane for `ν ≥ 1` (the
  same scope). Its parts are `exists_weightedNorm_truncatedProfile_le` and
  `exists_weightedHolder_truncatedProfile_le`.
* `exists_sourceNorm_vorticity_sub_truncatedProfile_le`: the tail `ω̄ - ω̄₀`, which vanishes on
  `|x| ≤ ν`, has `‖ω̄ - ω̄₀‖_{X₁} ≤ C ν^{-1/4}` for `ν ≥ 1` (the same scope).
* `continuousOn_truncatedProfile_fst`, `continuous_evenReflection_truncatedProfile`,
  `truncatedProfile_fst_eq_zero`, `exists_norm_fderiv_truncatedProfile_le`: continuity, the
  support in `|x| ≤ 2ν` and the gradient of `ω̄₀`.

## Relations

The truncated profile `truncatedProfile` and the class `IsTruncationCutoff` are defined in
`Interfaces/Statements.lean`; the decay of the profile is a field of `FrozenProfile.Spec`. The
norm `sourceNorm` of `X₁` is in `Velocity/SourceBounds.lean`, and the weights and their Hölder
lemmas are in `BoussinesqBlowup/Boundary/Analysis/EnergyContinuity.lean`.

`exists_sourceNorm_truncatedProfile_le` is used in ten modules, wherever the 3D velocity of the
truncated profile is estimated: among them `Rate.lean`, `ProfileVelocityHolder.lean`,
`VelocityDifference.lean`, `FarFieldBounds.lean` and `InnerComparisons.lean`. The tail bound
`exists_sourceNorm_vorticity_sub_truncatedProfile_le` enters the comparison of the profile
velocities (`VelocityDifference.lean`, `ProfileVelocityHolder.lean`, `FarXiVelocity.lean`) and
`ResidualTailTerms.lean`. `Rate.lean` uses the truncation error of the strain for the rate
estimate. `ProfileDerivatives.lean` and `FarFieldBounds.lean` use the cutoff lemmas.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constants are not computed. The
exponents `1/3` and `1/4` are what `ᾱ₁ < -1/3` gives; no sharper rate is claimed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.64)-(6.67), (6.97), (6.111).
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Boussinesq Boussinesq.BoundaryBlowup
open scoped ENNReal Topology ContDiff

set_option linter.missingDocs true

/-! ### The profile vorticity near the axis -/

open EuclideanSpace (abs_apply_le_norm)
namespace Boussinesq.BoundaryBlowup.FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-- The decay of `ω̄` and of its gradient on the open upper half-plane, Part I (Decay):
`|ω̄(x)| ≤ C ⟨x⟩^{ᾱ₁}` and `|∇ω̄(x)| ≤ C ⟨x⟩^{ᾱ₁ - 1}`, with `ω̄` differentiable there. -/
theorem exists_vorticity_decay : ∃ C, 0 ≤ C ∧ ∀ x ∈ upperHalfPlane,
    DifferentiableAt ℝ P.vorticity x ∧
      |P.vorticity x| ≤ C * (1 + ‖x‖) ^ P.farFieldExponent ∧
      ‖fderiv ℝ P.vorticity x‖ ≤ C * (1 + ‖x‖) ^ (P.farFieldExponent - 1) := by
  obtain ⟨C, hC⟩ := hP.vorticity_decay
  have hx₀ : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : ℝ^2) ∈ upperHalfPlane := by
    change (0 : ℝ) < _
    simp
  have hC0 : 0 ≤ C := by
    have h := hC 0 (by norm_num) _ hx₀
    have hp : 0 < (1 + ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : ℝ^2)‖) ^
        (P.farFieldExponent - ((0 : ℕ) : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) hp
  refine ⟨C, hC0, fun x hx ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (hP.vorticity_regular.contDiffOn.contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx)).differentiableAt (by norm_num)
  · have h := hC 0 (by norm_num) x hx
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at h
  · have h := hC 1 (by norm_num) x hx
    rwa [norm_iteratedFDeriv_one, Nat.cast_one] at h

/-- **`ω̄` near the axis**: `|ω̄(x)| ≤ K |x₁| ⟨x⟩^{ᾱ₁ - 1}` on the open upper half-plane. The
vorticity vanishes on the axis `x₁ = 0` (it is odd in `x₁`), and the mean value theorem along the
horizontal segment from the foot `(0, x₂)` gives the bound where `x₂ ≥ |x|/2` (the segment stays
at distance `x₂` from the origin) and near the origin; elsewhere `|x₁| ≥ |x|/2` and the decay of
`ω̄` gives it. -/
theorem exists_abs_vorticity_le : ∃ K, 0 ≤ K ∧ ∀ x : ℝ^2, 0 < x 1 →
    |P.vorticity x| ≤ K * |x 0| * (1 + ‖x‖) ^ (P.farFieldExponent - 1) := by
  obtain ⟨C, hC0, hC⟩ := hP.exists_vorticity_decay
  set α := P.farFieldExponent with hα
  have hαm := hP.farFieldExponent_mem
  set a := α - 1 with ha
  have ha0 : a ≤ 0 := by rw [ha]; linarith [hαm.2]
  have h2a : 1 ≤ (2 : ℝ) ^ (-a) := Real.one_le_rpow (by norm_num) (by linarith)
  refine ⟨4 * C * 2 ^ (-a), by positivity, fun x hx ↦ ?_⟩
  set p : ℝ^2 := EuclideanSpace.single 1 (x 1) with hp
  have hp0 : p 0 = 0 := by simp [hp]
  have hp1 : p 1 = x 1 := by simp [hp]
  have hseg : ∀ w ∈ segment ℝ p x, w 1 = x 1 := by
    rintro w ⟨s, t, -, -, hst, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp1]
    rw [← add_mul, hst, one_mul]
  have hsegU : ∀ w ∈ segment ℝ p x, w ∈ upperHalfPlane := fun w hw ↦ by
    change (0 : ℝ) < w 1
    rw [hseg w hw]; exact hx
  have hvan : P.vorticity p = 0 :=
    Euler.BoundaryBlowup.eq_zero_of_apply_zero_eq_zero hP.symmetric.vorticity_odd
      (by rw [hp1]; exact hx.le) hp0
  have hmv : ∀ B : ℝ, (∀ w ∈ segment ℝ p x, ‖fderiv ℝ P.vorticity w‖ ≤ B) →
      |P.vorticity x| ≤ B * |x 0| := fun B hB ↦
    abs_le_mul_abs_of_foot (fun w hw ↦ (hC w (hsegU w hw)).1) hvan hB
  have hr0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hx1r : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
  have hx0r : |x 0| ≤ ‖x‖ := abs_apply_le_norm x 0
  have hpos : 0 < (1 + ‖x‖) ^ a := Real.rpow_pos_of_pos (by positivity) _
  have hCa : 0 ≤ C * 2 ^ (-a) := by positivity
  by_cases hA : ‖x‖ ≤ 2 * x 1
  · -- the segment stays at distance at least `|x|/2` from the origin
    have hB : ∀ w ∈ segment ℝ p x, ‖fderiv ℝ P.vorticity w‖ ≤ C * 2 ^ (-a) * (1 + ‖x‖) ^ a := by
      intro w hw
      have hw1 : x 1 ≤ ‖w‖ := by
        rw [← hseg w hw]; exact (le_abs_self _).trans (abs_apply_le_norm w 1)
      have hle : (1 + ‖x‖) / 2 ≤ 1 + ‖w‖ := by linarith
      have h1 : (1 + ‖w‖) ^ a ≤ ((1 + ‖x‖) / 2) ^ a :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle ha0
      have h2 : ((1 + ‖x‖) / 2) ^ a = 2 ^ (-a) * (1 + ‖x‖) ^ a := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num)]
        ring
      calc ‖fderiv ℝ P.vorticity w‖ ≤ C * (1 + ‖w‖) ^ a := (hC w (hsegU w hw)).2.2
        _ ≤ C * (2 ^ (-a) * (1 + ‖x‖) ^ a) := by rw [← h2]; gcongr
        _ = C * 2 ^ (-a) * (1 + ‖x‖) ^ a := by ring
    calc |P.vorticity x| ≤ C * 2 ^ (-a) * (1 + ‖x‖) ^ a * |x 0| := hmv _ hB
      _ ≤ 4 * C * 2 ^ (-a) * |x 0| * (1 + ‖x‖) ^ a := by
          have h0 : 0 ≤ C * 2 ^ (-a) * (1 + ‖x‖) ^ a * |x 0| := by positivity
          have h4 : 4 * C * 2 ^ (-a) * |x 0| * (1 + ‖x‖) ^ a =
              4 * (C * 2 ^ (-a) * (1 + ‖x‖) ^ a * |x 0|) := by ring
          linarith
  push Not at hA
  by_cases hB1 : ‖x‖ ≤ 1
  · -- near the origin the gradient is bounded
    have hB : ∀ w ∈ segment ℝ p x, ‖fderiv ℝ P.vorticity w‖ ≤ C := by
      intro w hw
      have h1 : (1 + ‖w‖) ^ a ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg w]) ha0
      calc ‖fderiv ℝ P.vorticity w‖ ≤ C * (1 + ‖w‖) ^ a := (hC w (hsegU w hw)).2.2
        _ ≤ C * 1 := by gcongr
        _ = C := mul_one C
    have h2 : (2 : ℝ) ^ a ≤ (1 + ‖x‖) ^ a :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) ha0
    have h3 : 1 ≤ 2 ^ (-a) * (1 + ‖x‖) ^ a := by
      calc (1 : ℝ) = 2 ^ (-a) * 2 ^ a := by
            rw [← Real.rpow_add (by norm_num)]; simp
        _ ≤ 2 ^ (-a) * (1 + ‖x‖) ^ a := by gcongr
    calc |P.vorticity x| ≤ C * |x 0| := hmv C hB
      _ ≤ C * |x 0| * (4 * (2 ^ (-a) * (1 + ‖x‖) ^ a)) := by
          have : 1 ≤ 4 * (2 ^ (-a) * (1 + ‖x‖) ^ a) := by linarith
          nlinarith [abs_nonneg (x 0), mul_nonneg hC0 (abs_nonneg (x 0))]
      _ = 4 * C * 2 ^ (-a) * |x 0| * (1 + ‖x‖) ^ a := by ring
  · -- far from the origin and from the axis the decay of `ω̄` suffices
    push Not at hB1
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hx0 : ‖x‖ ≤ 2 * |x 0| := by
      nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
    have hdec := (hC x hx).2.1
    have hsplit : (1 + ‖x‖) ^ α = (1 + ‖x‖) * (1 + ‖x‖) ^ a := by
      rw [ha, Real.rpow_sub (by positivity), Real.rpow_one]
      field_simp
    calc |P.vorticity x| ≤ C * ((1 + ‖x‖) * (1 + ‖x‖) ^ a) := by rw [← hsplit]; exact hdec
      _ ≤ C * (4 * |x 0| * (1 + ‖x‖) ^ a) := by
          gcongr
          linarith
      _ ≤ 4 * C * 2 ^ (-a) * |x 0| * (1 + ‖x‖) ^ a := by
          have : 0 ≤ C * (4 * |x 0| * (1 + ‖x‖) ^ a) := by positivity
          nlinarith

end Boussinesq.BoundaryBlowup.FrozenProfile.Spec

namespace Euler.BoundaryBlowup

/-! ### The cutoff of the truncation -/

/-- The cutoff `χ_ν(x) = χ̃(|x|/ν)²` of the truncated profile, Part I (6.64). -/
def truncationCutoff (χ : ℝ → ℝ) (ν : ℝ) (x : ℝ^2) : ℝ :=
  χ (‖x‖ / ν) ^ 2

/-- The truncated vorticity is `ω̄₀ = χ_ν ω̄`. -/
theorem truncatedProfile_fst (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) :
    (truncatedProfile P χ ν).1 = fun x ↦ truncationCutoff χ ν x * P.vorticity x :=
  rfl

variable {χ : ℝ → ℝ} {ν : ℝ}

/-- The cutoff takes values in `[0, 1]`. -/
theorem truncationCutoff_mem_Icc (hχ : IsTruncationCutoff χ) (ν : ℝ) (x : ℝ^2) :
    truncationCutoff χ ν x ∈ Icc 0 1 := by
  have h := hχ.mem_Icc (‖x‖ / ν)
  exact ⟨sq_nonneg _, pow_le_one₀ h.1 h.2⟩

/-- The cutoff is `1` on the disc of radius `ν`. -/
theorem truncationCutoff_eq_one (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {x : ℝ^2}
    (hx : ‖x‖ ≤ ν) : truncationCutoff χ ν x = 1 := by
  rw [truncationCutoff, hχ.eq_one _ ?_, one_pow]
  rw [abs_div, abs_norm, abs_of_pos hν, div_le_one hν]
  exact hx

/-- The cutoff is `0` outside the disc of radius `2ν`. -/
theorem truncationCutoff_eq_zero (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {x : ℝ^2}
    (hx : 2 * ν ≤ ‖x‖) : truncationCutoff χ ν x = 0 := by
  rw [truncationCutoff, hχ.eq_zero _ ?_, zero_pow two_ne_zero]
  rw [abs_div, abs_norm, abs_of_pos hν, le_div_iff₀ hν]
  exact hx

/-- The derivative of a truncation cutoff is bounded and vanishes outside `1 ≤ |z| ≤ 2`. -/
theorem IsTruncationCutoff.exists_abs_deriv_le (hχ : IsTruncationCutoff χ) :
    ∃ L, 0 ≤ L ∧ ∀ z, |deriv χ z| ≤ L ∧ (|z| < 1 ∨ 2 < |z| → deriv χ z = 0) := by
  have hcont : Continuous (deriv χ) := hχ.contDiff.continuous_deriv (by exact_mod_cast le_top)
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hzero : ∀ z, |z| < 1 ∨ 2 < |z| → deriv χ z = 0 := by
    intro z hz
    rcases hz with hz | hz
    · have hev : χ =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz] with w hw
        exact hχ.eq_one w (le_of_lt hw)
      rw [hev.deriv_eq, deriv_const]
    · have hev : χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hz] with w hw
        exact hχ.eq_zero w (le_of_lt hw)
      rw [hev.deriv_eq, deriv_const]
  refine ⟨max L₀ 0, le_max_right _ _, fun z ↦ ⟨?_, hzero z⟩⟩
  by_cases hz : |z| ≤ 2
  · have hmem : z ∈ Icc (-2 : ℝ) 2 := abs_le.1 hz
    exact (hL₀ z hmem).trans (le_max_left _ _)
  · push Not at hz
    rw [hzero z (Or.inr hz), abs_zero]
    exact le_max_right _ _

/-- **The gradient of the cutoff** is bounded by `L ⟨x⟩⁻¹` off the origin, uniformly in
`ν ≥ 1`: it is `O(1/ν)` and supported in `ν ≤ |x| ≤ 2ν`. -/
theorem exists_norm_fderiv_truncationCutoff_le (hχ : IsTruncationCutoff χ) :
    ∃ L, 0 ≤ L ∧ ∀ ν, 1 ≤ ν → ∀ x : ℝ^2, x ≠ 0 →
      DifferentiableAt ℝ (truncationCutoff χ ν) x ∧
        ‖fderiv ℝ (truncationCutoff χ ν) x‖ ≤ L * (1 + ‖x‖)⁻¹ := by
  obtain ⟨L₀, hL₀, hL⟩ := hχ.exists_abs_deriv_le
  have hχd : Differentiable ℝ χ := hχ.contDiff.differentiable (by simp)
  refine ⟨8 * L₀, by positivity, fun ν hν x hx ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hx
  set g' : ℝ := ((2 : ℕ) : ℝ) * χ (r / ν) ^ (2 - 1) * (deriv χ (r / ν) * (1 / ν)) with hg'
  have hg : HasDerivAt (fun s ↦ χ (s / ν) ^ 2) g' r := by
    have h1 : HasDerivAt (fun s ↦ χ (s / ν)) (deriv χ (r / ν) * (1 / ν)) r :=
      (hχd (r / ν)).hasDerivAt.comp r ((hasDerivAt_id r).div_const ν)
    exact h1.pow 2
  have hn : HasFDerivAt (fun y : ℝ^2 ↦ ‖y‖) (fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖) x) x :=
    ((contDiffAt_norm ℝ hx).differentiableAt (n := 1) (by norm_num)).hasFDerivAt
  have hc : HasFDerivAt (truncationCutoff χ ν) (g' • fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖) x) x :=
    hg.comp_hasFDerivAt (h₂ := fun s ↦ χ (s / ν) ^ 2) x hn
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.fderiv, norm_smul, Real.norm_eq_abs]
  have hnorm : ‖fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖) x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_one_norm (E := ℝ^2))
  have hpos : 0 < (1 + r)⁻¹ := inv_pos.2 (by positivity)
  have hχr := hχ.mem_Icc (r / ν)
  have hq : |r / ν| = r / ν := abs_of_nonneg (by positivity)
  by_cases hmid : 1 ≤ r / ν ∧ r / ν ≤ 2
  · have hrν : ν ≤ r := by have := hmid.1; rwa [le_div_iff₀ hν0, one_mul] at this
    have hrν2 : r ≤ 2 * ν := by have := hmid.2; rw [div_le_iff₀ hν0] at this; linarith
    have hinv : 1 / ν ≤ 4 * (1 + r)⁻¹ := by
      rw [div_le_iff₀ hν0, mul_comm, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    have hg'le : |g'| ≤ 2 * L₀ * (1 / ν) := by
      rw [hg']
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, abs_mul, abs_two]
      have h1 : |χ (r / ν)| ≤ 1 := by rw [abs_of_nonneg hχr.1]; exact hχr.2
      have h2 : |1 / ν| = 1 / ν := abs_of_pos (by positivity)
      rw [h2]
      have h3 := (hL (r / ν)).1
      have h4 : 0 ≤ 1 / ν := by positivity
      calc 2 * |χ (r / ν)| * (|deriv χ (r / ν)| * (1 / ν)) ≤ 2 * 1 * (L₀ * (1 / ν)) := by
            gcongr
        _ = 2 * L₀ * (1 / ν) := by ring
    calc |g'| * ‖fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖) x‖ ≤ (2 * L₀ * (1 / ν)) * 1 :=
          mul_le_mul hg'le hnorm (norm_nonneg _) (by positivity)
      _ ≤ 2 * L₀ * (4 * (1 + r)⁻¹) := by rw [mul_one]; gcongr
      _ = 8 * L₀ * (1 + r)⁻¹ := by ring
  · have hz : |r / ν| < 1 ∨ 2 < |r / ν| := by
      rw [hq]
      by_contra hcon
      push Not at hcon
      exact hmid hcon
    have h0 : g' = 0 := by rw [hg', (hL (r / ν)).2 hz]; ring
    rw [h0, abs_zero, zero_mul]
    positivity

/-! ### The truncated vorticity -/

variable {P : FrozenProfile}

/-- The truncated vorticity is at most the profile vorticity in size. -/
theorem abs_truncatedProfile_fst_le (hχ : IsTruncationCutoff χ) (ν : ℝ) (x : ℝ^2) :
    |(truncatedProfile P χ ν).1 x| ≤ |P.vorticity x| := by
  rw [truncatedProfile_fst, abs_mul]
  have h := truncationCutoff_mem_Icc hχ ν x
  rw [abs_of_nonneg h.1]
  exact mul_le_of_le_one_left (abs_nonneg _) h.2

/-- **The gradient of the truncated vorticity**: on the open upper half-plane `ω̄₀ = χ_ν ω̄` is
differentiable with `|∇ω̄₀(x)| ≤ C ⟨x⟩^{ᾱ₁ - 1}`, uniformly in `ν ≥ 1`. -/
theorem exists_norm_fderiv_truncatedProfile_le (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ C, 0 ≤ C ∧ ∀ ν, 1 ≤ ν → ∀ x ∈ upperHalfPlane,
      DifferentiableAt ℝ (truncatedProfile P χ ν).1 x ∧
        ‖fderiv ℝ (truncatedProfile P χ ν).1 x‖ ≤ C * (1 + ‖x‖) ^ (P.farFieldExponent - 1) := by
  obtain ⟨C, hC0, hC⟩ := hP.exists_vorticity_decay
  obtain ⟨L, hL0, hL⟩ := exists_norm_fderiv_truncationCutoff_le hχ
  refine ⟨C * (1 + L), by positivity, fun ν hν x hx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ by
    have : (0 : ℝ) < x 1 := hx
    simp [h] at this
  obtain ⟨hcd, hcn⟩ := hL ν hν x hx0
  obtain ⟨hωd, hω, hωn⟩ := hC x hx
  have hd : DifferentiableAt ℝ (truncatedProfile P χ ν).1 x := by
    rw [truncatedProfile_fst]; exact hcd.mul hωd
  refine ⟨hd, ?_⟩
  rw [truncatedProfile_fst]
  change ‖fderiv ℝ (truncationCutoff χ ν * P.vorticity) x‖ ≤ _
  rw [(hcd.hasFDerivAt.mul hωd.hasFDerivAt).fderiv]
  have hc := truncationCutoff_mem_Icc hχ ν x
  have hpos : 0 < 1 + ‖x‖ := by positivity
  have hsplit : (1 + ‖x‖) ^ P.farFieldExponent * (1 + ‖x‖)⁻¹ =
      (1 + ‖x‖) ^ (P.farFieldExponent - 1) := by
    rw [Real.rpow_sub_one hpos.ne', div_eq_mul_inv]
  calc ‖truncationCutoff χ ν x • fderiv ℝ P.vorticity x +
        P.vorticity x • fderiv ℝ (truncationCutoff χ ν) x‖
      ≤ |truncationCutoff χ ν x| * ‖fderiv ℝ P.vorticity x‖ +
          |P.vorticity x| * ‖fderiv ℝ (truncationCutoff χ ν) x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * (C * (1 + ‖x‖) ^ (P.farFieldExponent - 1)) +
          C * (1 + ‖x‖) ^ P.farFieldExponent * (L * (1 + ‖x‖)⁻¹) := by
        gcongr
        · rw [abs_of_nonneg hc.1]; exact hc.2
    _ = C * (1 + L) * (1 + ‖x‖) ^ (P.farFieldExponent - 1) := by
        rw [← hsplit]; ring

/-- The truncated vorticity is continuous on the closed upper half-plane. -/
theorem continuousOn_truncatedProfile_fst (hP : P.Spec) (hχ : IsTruncationCutoff χ) (ν : ℝ) :
    ContinuousOn (truncatedProfile P χ ν).1 {y | 0 ≤ y 1} := by
  rw [truncatedProfile_fst]
  have hc : Continuous (truncationCutoff χ ν) :=
    ((hχ.contDiff.continuous).comp (continuous_norm.div_const ν)).pow 2
  exact hc.continuousOn.mul hP.vorticity_regular.contDiffOn.continuousOn

/-- The truncated vorticity vanishes outside the disc of radius `2ν`. -/
theorem truncatedProfile_fst_eq_zero (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {x : ℝ^2}
    (hx : 2 * ν ≤ ‖x‖) : (truncatedProfile P χ ν).1 x = 0 := by
  rw [truncatedProfile_fst]
  simp only [truncationCutoff_eq_zero hχ hν hx, zero_mul]

/-- The even extension of the truncated vorticity across the wall is continuous on the plane;
it agrees with `ω̄₀` on the closed upper half-plane
(`PDE.Analysis.evenReflection_of_nonneg`), the form in which the 3D velocity estimates
take a globally continuous source. -/
theorem continuous_evenReflection_truncatedProfile (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) (ν : ℝ) :
    Continuous (PDE.Analysis.evenReflection (truncatedProfile P χ ν).1) :=
  PDE.Analysis.continuous_evenReflection
    (continuousOn_truncatedProfile_fst hP hχ ν)

/-! ### The Hölder bound of the truncated vorticity -/

/-- `|d| ≤ (2B + Λ) t^{1/2}` from `|d| ≤ 2B` and `|d| ≤ Λ t`, `t ≥ 0`. -/
private theorem abs_le_rpow_half_of_le {d B Λ t : ℝ} (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (ht : 0 ≤ t)
    (h1 : |d| ≤ 2 * B) (h2 : |d| ≤ Λ * t) : |d| ≤ (2 * B + Λ) * t ^ (1 / 2 : ℝ) := by
  rcases le_total t 1 with ht1 | ht1
  · have hs : t ≤ t ^ (1 / 2 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge' ht ht1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have h0 : 0 ≤ t ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  · have hs : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    nlinarith

/-- **The truncated vorticity is `1/2`-Hölder on the closed upper half-plane, uniformly in
`ν ≥ 1`**: `ω̄₀ = χ_ν ω̄` is bounded by `|ω̄| ≲ 1` and its gradient by `‖∇ω̄₀‖ ≲ ⟨x⟩^{ᾱ₁ - 1} ≤ 1`
on the open half-plane (`exists_norm_fderiv_truncatedProfile_le`), and it is continuous on the
closed half-plane. -/
theorem exists_holder_truncatedProfile_fst (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ L, 0 ≤ L ∧ ∀ ν, 1 ≤ ν → ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |(truncatedProfile P χ ν).1 y - (truncatedProfile P χ ν).1 z| ≤
        L * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_truncatedProfile_le hP hχ
  obtain ⟨Cd, hCd0, hdec⟩ := hP.exists_vorticity_decay
  have hα := hP.farFieldExponent_mem
  refine ⟨2 * Cd + C, by positivity, fun ν hν y z hy hz ↦ ?_⟩
  set f := (truncatedProfile P χ ν).1 with hf
  have hfc := continuousOn_truncatedProfile_fst hP hχ ν
  -- the bound
  have hB : ∀ w : ℝ^2, 0 ≤ w 1 → |f w| ≤ Cd := fun w hw ↦ by
    refine le_of_forall_upper (F := fun w ↦ |f w|) hfc.abs hw continuousAt_const
      (fun u hu ↦ ?_)
    refine (abs_truncatedProfile_fst_le hχ ν u).trans ((hdec u hu).2.1.trans ?_)
    have : (1 + ‖u‖) ^ P.farFieldExponent ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg u]) (by linarith [hα.2])
    nlinarith
  -- the Lipschitz bound on the open half-plane, then on the closed one
  have hconv : Convex ℝ upperHalfPlane := convex_halfSpace_gt
    (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.isLinear 0
  have hlip : ∀ u ∈ upperHalfPlane, ∀ w ∈ upperHalfPlane, |f u - f w| ≤ C * ‖u - w‖ := by
    intro u hu w hw
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := C)
      (fun p hp ↦ (hC ν hν p hp).1) (fun p hp ↦ (hC ν hν p hp).2.trans ?_) hw hu
    · rwa [Real.norm_eq_abs] at h
    · have : (1 + ‖p‖) ^ (P.farFieldExponent - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg p]) (by linarith [hα.2])
      nlinarith
  have hlip' : ∀ u : ℝ^2, 0 ≤ u 1 → ∀ w ∈ upperHalfPlane, |f u - f w| ≤ C * ‖u - w‖ :=
    fun u hu w hw ↦ le_of_forall_upper (F := fun u ↦ |f u - f w|)
      (hfc.sub continuousOn_const).abs hu
      ((continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt)
      fun u' hu' ↦ hlip u' hu' w hw
  have hlipH : ∀ u : ℝ^2, 0 ≤ u 1 → ∀ w : ℝ^2, 0 ≤ w 1 → |f u - f w| ≤ C * ‖u - w‖ :=
    fun u hu w hw ↦ le_of_forall_upper (F := fun w ↦ |f u - f w|)
      (continuousOn_const.sub hfc).abs hw
      ((continuous_const.mul (continuous_const.sub continuous_id).norm).continuousAt)
      fun w' hw' ↦ hlip' u hu w' hw'
  refine abs_le_rpow_half_of_le hCd0 hC0 (norm_nonneg _) ?_ (hlipH y hy z hz)
  calc |f y - f z| ≤ |f y| + |f z| := abs_sub _ _
    _ ≤ Cd + Cd := add_le_add (hB y hy) (hB z hz)
    _ = 2 * Cd := by ring

/-! ### The truncation error of the strain -/

/-- **The truncation error of the strain functional**, used for (6.111)-(6.112): for `ν ≥ 1`,
`|c_ω(ω̄₀) - c_ω(ω̄)| ≤ C ν^{-1/3}`. The rate of the Euler solution is compared with the rate of
the Boussinesq profile, and this is the part of the difference that the truncation causes.
Proof: the difference `(χ_ν - 1) ω̄` vanishes on `|y| < ν` and is at most `C |y|^{ᾱ₁}` beyond,
with `ᾱ₁ < -1/3`, against the strain kernel `|f_*(y)| ≤ |y|⁻²`. -/
theorem exists_abs_strainAtOrigin_truncatedProfile_sub_le (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) : ∃ C, 0 ≤ C ∧ ∀ ν, 1 ≤ ν →
      |strainAtOrigin (truncatedProfile P χ ν).1 - strainAtOrigin P.vorticity| ≤
        C * ν ^ (-(1 / 3 : ℝ)) := by
  -- the decay `|ω̄(y)| ≤ C ⟨y⟩^{ᾱ₁}` with `-1 < ᾱ₁ < -1/3`, and the gap `b = -ᾱ₁ - 1/3 > 0`
  obtain ⟨C, hC0, hC⟩ := hP.exists_vorticity_decay
  set α := P.farFieldExponent with hα
  have hαm : α ∈ Ioo (-1) (-(1 / 3)) := hP.farFieldExponent_mem
  set b := -α - 1 / 3 with hb
  have hb0 : 0 < b := by rw [hb]; linarith [hαm.2]
  refine ⟨4 / Real.pi * (C * (2 * Real.pi / 1 + 2 * Real.pi / b)), by positivity,
    fun ν hν ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  set f := (truncatedProfile P χ ν).1 with hf
  -- the integrand of the difference of the strains: the strain kernel times `ω̄₀ - ω̄`
  set F : ℝ^2 → ℝ := fun y ↦ |strainKernel y * (f y - P.vorticity y)| with hF
  have hQ : MeasurableSet quadrant := isOpen_quadrant.measurableSet
  have hcont : ContinuousOn (fun y ↦ strainKernel y * (f y - P.vorticity y)) quadrant := by
    refine continuousOn_strainKernel.mul (ContinuousOn.sub ?_ ?_)
    · exact (continuousOn_truncatedProfile_fst hP hχ ν).mono fun y hy ↦ hy.2.le
    · exact hP.vorticity_regular.contDiffOn.continuousOn.mono fun y hy ↦ hy.2.le
  have hm : AEStronglyMeasurable (fun y ↦ strainKernel y * (f y - P.vorticity y))
      (volume.restrict quadrant) := hcont.aestronglyMeasurable hQ
  set c₀ := C * ν ^ (-(1 / 3 : ℝ)) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  -- pointwise: the integrand is zero for `|y| ≤ ν` and at most `C ν^{-1/3} |y|^{-2-b}` beyond
  have hle : ∀ y ∈ quadrant, F y ≤ c₀ * min (‖y‖ ^ ((1 : ℝ) - 2)) (‖y‖ ^ ((1 - b) - 3)) := by
    intro y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    by_cases hyν : ‖y‖ ≤ ν
    · have : f y - P.vorticity y = 0 := by
        rw [hf, truncatedProfile_fst]
        simp only [truncationCutoff_eq_one hχ hν0 hyν, one_mul, sub_self]
      rw [hF]
      simp only [this, mul_zero, abs_zero]
      have : 0 ≤ min (‖y‖ ^ ((1 : ℝ) - 2)) (‖y‖ ^ ((1 - b) - 3)) := by positivity
      positivity
    push Not at hyν
    have hy1 : 1 ≤ ‖y‖ := hν.trans hyν.le
    have hdiff : |f y - P.vorticity y| ≤ |P.vorticity y| := by
      rw [hf, truncatedProfile_fst]
      have h := truncationCutoff_mem_Icc hχ ν y
      rw [show truncationCutoff χ ν y * P.vorticity y - P.vorticity y =
        -((1 - truncationCutoff χ ν y) * P.vorticity y) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by linarith [h.2])]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [h.1])
    have hdec : |P.vorticity y| ≤ C * ‖y‖ ^ α :=
      (hC y hy.2).2.1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hy0 (by linarith) (by linarith [hαm.2])) hC0)
    have hk := abs_strainKernel_le hy
    have hpow : ‖y‖ ^ α * (‖y‖ ^ 2)⁻¹ ≤ ν ^ (-(1 / 3 : ℝ)) * ‖y‖ ^ ((1 - b) - 3) := by
      have e1 : ‖y‖ ^ α * (‖y‖ ^ 2)⁻¹ = ‖y‖ ^ (-(1 / 3 : ℝ)) * ‖y‖ ^ ((1 - b) - 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hy0.le, ← Real.rpow_add hy0,
          ← Real.rpow_add hy0, hb]
        congr 1
        push_cast
        ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hν0 hyν.le (by norm_num)) (by positivity)
    have hmin : min (‖y‖ ^ ((1 : ℝ) - 2)) (‖y‖ ^ ((1 - b) - 3)) = ‖y‖ ^ ((1 - b) - 3) :=
      min_eq_right (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
    rw [hmin]
    change |strainKernel y * (f y - P.vorticity y)| ≤ _
    rw [abs_mul]
    calc |strainKernel y| * |f y - P.vorticity y| ≤ (‖y‖ ^ 2)⁻¹ * (C * ‖y‖ ^ α) :=
          mul_le_mul hk (hdiff.trans hdec) (abs_nonneg _) (by positivity)
      _ = C * (‖y‖ ^ α * (‖y‖ ^ 2)⁻¹) := by ring
      _ ≤ C * (ν ^ (-(1 / 3 : ℝ)) * ‖y‖ ^ ((1 - b) - 3)) := by gcongr
      _ = c₀ * ‖y‖ ^ ((1 - b) - 3) := by rw [hc₀]; ring
  -- the bound `min(|y|^{-1}, |y|^{-2-b})` is integrable over the quadrant
  have hl := IncompressibleFlow.setLIntegral_le_of_le_min (F := F) hQ hc₀0 one_pos
    (by linarith : 1 - b < 1) hle
  have hFnn : ∀ y, 0 ≤ F y := fun y ↦ abs_nonneg _
  have hFint : IntegrableOn F quadrant := by
    refine ⟨hm.norm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hFnn)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  -- the difference of the strains is at most `4/π` times the integral of the integrand
  have key := abs_strainAtOrigin_sub_le_of_bound hm hFint fun y _ ↦ le_rfl
  have hint : ∫ y in quadrant, F y ≤ c₀ * (2 * Real.pi / 1 + 2 * Real.pi / (1 - (1 - b))) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hFnn) hFint.1]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc₀0 ?_) hl
    rw [show 1 - (1 - b) = b by ring]
    positivity
  rw [show 1 - (1 - b) = b by ring] at hint
  calc |strainAtOrigin f - strainAtOrigin P.vorticity| ≤ 4 / Real.pi * ∫ y in quadrant, F y :=
        key
    _ ≤ 4 / Real.pi * (c₀ * (2 * Real.pi / 1 + 2 * Real.pi / b)) := by gcongr
    _ = 4 / Real.pi * (C * (2 * Real.pi / 1 + 2 * Real.pi / b)) * ν ^ (-(1 / 3 : ℝ)) := by
        rw [hc₀]; ring

/-! ### The weighted class -/

/-- `0 ≤ w₂ ≤ min(|x|², 1)`. -/
private theorem weight_bounds (x : ℝ^2) :
    0 ≤ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ∧ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤ ‖x‖ ^ 2 ∧
      ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤ 1 := by
  have hp : 0 < 1 + ‖x‖ ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hp]; nlinarith [sq_nonneg ‖x‖, sq_nonneg (‖x‖ ^ 2)]
  · rw [div_le_iff₀ hp]; linarith

/-- The derivative of `w₂`: `|∇w₂(x)| ≤ 2|x|` and `|∇w₂(x)| ≤ 2/|x|³`, `w₂` differentiable. -/
private theorem weight_fderiv (x : ℝ^2) :
    DifferentiableAt ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) x ∧
      ‖fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) x‖ ≤ 2 * ‖x‖ ∧
      (x ≠ 0 → ‖fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) x‖ ≤ 2 / ‖x‖ ^ 3) := by
  set s := ‖x‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hp : (1 + s) ≠ 0 := by positivity
  have hg : HasDerivAt (fun u : ℝ ↦ u / (1 + u)) ((1 * (1 + s) - s * 1) / (1 + s) ^ 2) s :=
    (hasDerivAt_id s).div ((hasDerivAt_id s).const_add 1) hp
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hc : HasFDerivAt (fun y : ℝ^2 ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))
      (((1 * (1 + s) - s * 1) / (1 + s) ^ 2) • (2 • innerSL ℝ x)) x :=
    hg.comp_hasFDerivAt (h₂ := fun u : ℝ ↦ u / (1 + u)) x hn
  have hval : ‖((1 * (1 + s) - s * 1) / (1 + s) ^ 2) • (2 • innerSL ℝ x)‖ =
      2 * ‖x‖ / (1 + s) ^ 2 := by
    have hnum : (1 * (1 + s) - s * 1) = 1 := by ring
    rw [hnum, ← Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ x), norm_smul, norm_smul,
      innerSL_apply_norm, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (1 + s) ^ 2)]
    field_simp
    ring
  refine ⟨hc.differentiableAt, ?_, fun hx ↦ ?_⟩
  · rw [hc.fderiv, hval, div_le_iff₀ (by positivity)]
    have : 1 ≤ (1 + s) ^ 2 := by nlinarith
    nlinarith [norm_nonneg x]
  · have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [hc.fderiv, hval, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : ‖x‖ ^ 4 ≤ (1 + s) ^ 2 := by rw [hs]; nlinarith [sq_nonneg (‖x‖ ^ 2)]
    nlinarith [norm_nonneg x]

/-- Near the origin: `r² u^{1/2} r^{-12/5} ≤ 1`, `r² u r^{-1/6} ≤ 1` and `r² u ≤ 1` for
`0 < u ≤ r ≤ 1`. -/
private theorem near_aux {u r : ℝ} (hu : 0 < u) (hur : u ≤ r) (hr1 : r ≤ 1) :
    r ^ 2 * (u ^ (1 / 2 : ℝ) * r ^ (-(12 / 5) : ℝ)) ≤ 1 ∧ r ^ 2 * (u * r ^ (-(1 / 6) : ℝ)) ≤ 1 ∧
      r ^ 2 * u ≤ 1 := by
  have hr : 0 < r := hu.trans_le hur
  have hsq : u ^ (1 / 2 : ℝ) ≤ r ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hu.le hur (by norm_num)
  have h2 : r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_natCast r 2).symm
  refine ⟨?_, ?_, ?_⟩
  · calc r ^ 2 * (u ^ (1 / 2 : ℝ) * r ^ (-(12 / 5) : ℝ))
        ≤ r ^ (2 : ℝ) * (r ^ (1 / 2 : ℝ) * r ^ (-(12 / 5) : ℝ)) := by rw [h2]; gcongr
      _ = r ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; norm_num
      _ ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
  · calc r ^ 2 * (u * r ^ (-(1 / 6) : ℝ)) ≤ r ^ (2 : ℝ) * (r ^ (1 : ℝ) * r ^ (-(1 / 6) : ℝ)) := by
          rw [h2, Real.rpow_one]; gcongr
      _ = r ^ (17 / 6 : ℝ) := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; norm_num
      _ ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
  · have : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    nlinarith

/-- Far from the origin: `u^{1/2} ⟨r⟩^a ≤ 1`, `u ⟨r⟩^a ≤ 1` and `u r^{1/16} ⟨r⟩^a ≤ 1` for
`0 < u ≤ r` and `a ≤ -17/16`. -/
private theorem far_aux {u r a : ℝ} (hu : 0 < u) (hur : u ≤ r) (ha : a ≤ -(17 / 16)) :
    u ^ (1 / 2 : ℝ) * (1 + r) ^ a ≤ 1 ∧ u * (1 + r) ^ a ≤ 1 ∧
      u * r ^ (1 / 16 : ℝ) * (1 + r) ^ a ≤ 1 := by
  have hr : 0 < r := hu.trans_le hur
  have h1r : 0 < 1 + r := by linarith
  have hu1 : u ≤ 1 + r := by linarith
  refine ⟨?_, ?_, ?_⟩
  · calc u ^ (1 / 2 : ℝ) * (1 + r) ^ a ≤ (1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ a := by
          gcongr
      _ = (1 + r) ^ (1 / 2 + a) := (Real.rpow_add h1r _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  · calc u * (1 + r) ^ a ≤ (1 + r) ^ (1 : ℝ) * (1 + r) ^ a := by
          rw [Real.rpow_one]; gcongr
      _ = (1 + r) ^ (1 + a) := (Real.rpow_add h1r _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  · calc u * r ^ (1 / 16 : ℝ) * (1 + r) ^ a
        ≤ (1 + r) ^ (1 : ℝ) * (1 + r) ^ (1 / 16 : ℝ) * (1 + r) ^ a := by
          rw [Real.rpow_one]; gcongr; linarith
      _ = (1 + r) ^ (1 + 1 / 16 + a) := by rw [← Real.rpow_add h1r, ← Real.rpow_add h1r]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

/-- **The envelope of the sup weights `φ₁` and `φ_{g,1}`**: on the quadrant, near the origin
`φ ≤ B (x₁^{-1/2} |x|^{-12/5} + |x|^{-1/6} + 1)` and far from it
`φ ≤ B (x₁^{-1/2} + 1 + |x|^{1/16})`, for `φ = φ₁` and `φ = φ_{g,1}`. -/
private theorem exists_weight_envelope : ∃ B, 0 ≤ B ∧ ∀ x ∈ quadrant,
    (‖x‖ ≤ 1 → |decayWeight 0 x| ≤ B * (x 0 ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ) +
        ‖x‖ ^ (-(1 / 6) : ℝ) + 1) ∧ |growWeight 0 x| ≤ B * (x 0 ^ (-(1 / 2) : ℝ) *
        ‖x‖ ^ (-(12 / 5) : ℝ) + ‖x‖ ^ (-(1 / 6) : ℝ) + 1)) ∧
    (1 ≤ ‖x‖ → |decayWeight 0 x| ≤ B * (x 0 ^ (-(1 / 2) : ℝ) + 1 + ‖x‖ ^ (1 / 16 : ℝ)) ∧
      |growWeight 0 x| ≤ B * (x 0 ^ (-(1 / 2) : ℝ) + 1 + ‖x‖ ^ (1 / 16 : ℝ))) := by
  set c₁ : Fin 3 → ℝ := fun k ↦ (decayCoeff 0 (Fin.castLE (by norm_num) k) : ℝ)
  set e₁ : Fin 3 → ℝ := fun k ↦ (decayExponent 0 (Fin.castLE (by norm_num) k) : ℝ)
  set c₂ : Fin 2 → ℝ := fun k ↦ (decayCoeff 0 (Fin.natAdd 3 k) : ℝ)
  set e₂ : Fin 2 → ℝ := fun k ↦ (decayExponent 0 (Fin.natAdd 3 k) : ℝ)
  set c₃ : Fin 2 → ℝ := fun k ↦ (growCoeff 0 k : ℝ)
  set e₃ : Fin 2 → ℝ := fun k ↦ (growWeightExponent 0 k : ℝ)
  have he₁ : ∀ k, -(12 / 5 : ℝ) ≤ e₁ k ∧ e₁ k ≤ 0 := by
    intro k; fin_cases k <;> norm_num [e₁, decayExponent]
  have he₂ : ∀ k, -(1 / 6 : ℝ) ≤ e₂ k ∧ e₂ k ≤ 0 := by
    intro k; fin_cases k <;> norm_num [e₂, decayExponent]
  have he₃ : ∀ k, (0 : ℝ) ≤ e₃ k ∧ e₃ k ≤ 1 / 16 := by
    intro k; fin_cases k <;> norm_num [e₃, growWeightExponent]
  set A₁ : ℝ^2 → ℝ := fun y ↦ ∑ k ∈ Finset.univ, c₁ k * ‖y‖ ^ e₁ k
  set A₂ : ℝ^2 → ℝ := fun y ↦ ∑ k ∈ Finset.univ, c₂ k * ‖y‖ ^ e₂ k
  set A₃ : ℝ^2 → ℝ := fun y ↦ ∑ k ∈ Finset.univ, c₃ k * ‖y‖ ^ e₃ k
  have hdec : ∀ y : ℝ^2, decayWeight 0 y = |y 0| ^ (-(1 / 2) : ℝ) * A₁ y + A₂ y := fun y ↦ rfl
  have hgrow : ∀ y : ℝ^2, growWeight 0 y = |y 0| ^ (-(1 / 2) : ℝ) * A₁ y + A₂ y + A₃ y :=
    fun y ↦ rfl
  set B₁ := ∑ k ∈ Finset.univ, |c₁ k|
  set B₂ := ∑ k ∈ Finset.univ, |c₂ k|
  set B₃ := ∑ k ∈ Finset.univ, |c₃ k|
  have hB₁ : 0 ≤ B₁ := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hB₂ : 0 ≤ B₂ := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hB₃ : 0 ≤ B₃ := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  refine ⟨B₁ + B₂ + B₃, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x 0 := hx.1
  have hxne : x ≠ 0 := ne_zero_of_mem_quadrant hx
  have habs : |x 0| = x 0 := abs_of_pos hx0
  have hq0 : 0 ≤ x 0 ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
  have hdec' : |decayWeight 0 x| ≤ x 0 ^ (-(1 / 2) : ℝ) * |A₁ x| + |A₂ x| + |A₃ x| := by
    rw [hdec, habs]
    calc |x 0 ^ (-(1 / 2) : ℝ) * A₁ x + A₂ x| ≤ |x 0 ^ (-(1 / 2) : ℝ) * A₁ x| + |A₂ x| :=
          abs_add_le _ _
      _ = x 0 ^ (-(1 / 2) : ℝ) * |A₁ x| + |A₂ x| := by rw [abs_mul, abs_of_nonneg hq0]
      _ ≤ _ := le_add_of_nonneg_right (abs_nonneg _)
  have hgrow' : |growWeight 0 x| ≤ x 0 ^ (-(1 / 2) : ℝ) * |A₁ x| + |A₂ x| + |A₃ x| := by
    rw [hgrow, habs]
    calc |x 0 ^ (-(1 / 2) : ℝ) * A₁ x + A₂ x + A₃ x|
        ≤ |x 0 ^ (-(1 / 2) : ℝ) * A₁ x| + |A₂ x| + |A₃ x| := abs_add_three _ _ _
      _ = x 0 ^ (-(1 / 2) : ℝ) * |A₁ x| + |A₂ x| + |A₃ x| := by
          rw [abs_mul, abs_of_nonneg hq0]
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · have h1 : |A₁ x| ≤ B₁ * ‖x‖ ^ (-(12 / 5) : ℝ) := by
      have h := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le Finset.univ c₁ e₁ (a := 12 / 5)
        (fun k _ ↦ (he₁ k).1) hxne hr
      simpa only [Real.one_rpow, mul_one] using h
    have h2 : |A₂ x| ≤ B₂ * ‖x‖ ^ (-(1 / 6) : ℝ) := by
      have h := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le Finset.univ c₂ e₂ (a := 1 / 6)
        (fun k _ ↦ (he₂ k).1) hxne hr
      simpa only [Real.one_rpow, mul_one] using h
    have h3 : |A₃ x| ≤ B₃ := by
      have h := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le Finset.univ c₃ e₃ (a := 0)
        (fun k _ ↦ by linarith [(he₃ k).1]) hxne hr
      simpa only [Real.one_rpow, mul_one, neg_zero, Real.rpow_zero] using h
    have hp1 : 0 ≤ ‖x‖ ^ (-(12 / 5) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hp2 : 0 ≤ ‖x‖ ^ (-(1 / 6) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have key : x 0 ^ (-(1 / 2) : ℝ) * |A₁ x| + |A₂ x| + |A₃ x| ≤
        (B₁ + B₂ + B₃) * (x 0 ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ) +
          ‖x‖ ^ (-(1 / 6) : ℝ) + 1) := by
      have e1 : x 0 ^ (-(1 / 2) : ℝ) * |A₁ x| ≤
          x 0 ^ (-(1 / 2) : ℝ) * (B₁ * ‖x‖ ^ (-(12 / 5) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hq0
      have hqq : 0 ≤ x 0 ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ) := mul_nonneg hq0 hp1
      nlinarith
    exact ⟨hdec'.trans key, hgrow'.trans key⟩
  · have h1 : |A₁ x| ≤ B₁ := by
      have h := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le_of_one_le Finset.univ c₁ e₁ (b := 0)
        (fun k _ ↦ (he₁ k).2) hr
      simpa only [Real.rpow_zero, mul_one] using h
    have h2 : |A₂ x| ≤ B₂ := by
      have h := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le_of_one_le Finset.univ c₂ e₂ (b := 0)
        (fun k _ ↦ (he₂ k).2) hr
      simpa only [Real.rpow_zero, mul_one] using h
    have h3 : |A₃ x| ≤ B₃ * ‖x‖ ^ (1 / 16 : ℝ) :=
      PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le_of_one_le Finset.univ c₃ e₃ (fun k _ ↦ (he₃ k).2)
        hr
    have hp : 1 ≤ ‖x‖ ^ (1 / 16 : ℝ) := Real.one_le_rpow hr (by norm_num)
    have key : x 0 ^ (-(1 / 2) : ℝ) * |A₁ x| + |A₂ x| + |A₃ x| ≤
        (B₁ + B₂ + B₃) * (x 0 ^ (-(1 / 2) : ℝ) + 1 + ‖x‖ ^ (1 / 16 : ℝ)) := by
      have e1 : x 0 ^ (-(1 / 2) : ℝ) * |A₁ x| ≤ x 0 ^ (-(1 / 2) : ℝ) * B₁ :=
        mul_le_mul_of_nonneg_left h1 hq0
      nlinarith
    exact ⟨hdec'.trans key, hgrow'.trans key⟩

/-- The near-origin envelope: `r² u (u^{-1/2} r^{-12/5} + r^{-1/6} + 1) ≤ 3` for
`0 < u ≤ r ≤ 1`. -/
private theorem near_bound {u r : ℝ} (hu : 0 < u) (hur : u ≤ r) (hr1 : r ≤ 1) :
    r ^ 2 * u * (u ^ (-(1 / 2) : ℝ) * r ^ (-(12 / 5) : ℝ) + r ^ (-(1 / 6) : ℝ) + 1) ≤ 3 := by
  obtain ⟨h1, h2, h3⟩ := near_aux hu hur hr1
  have e : r ^ 2 * u * (u ^ (-(1 / 2) : ℝ) * r ^ (-(12 / 5) : ℝ) + r ^ (-(1 / 6) : ℝ) + 1) =
      r ^ 2 * ((u * u ^ (-(1 / 2) : ℝ)) * r ^ (-(12 / 5) : ℝ)) +
        r ^ 2 * (u * r ^ (-(1 / 6) : ℝ)) + r ^ 2 * u := by ring
  rw [e, mul_rpow_neg_half hu]
  linarith

/-- The far-field envelope: `u ⟨r⟩^a (u^{-1/2} + 1 + r^{1/16}) ≤ 3` for `0 < u ≤ r` and
`a ≤ -17/16`. -/
private theorem far_bound {u r a : ℝ} (hu : 0 < u) (hur : u ≤ r) (ha : a ≤ -(17 / 16)) :
    u * (1 + r) ^ a * (u ^ (-(1 / 2) : ℝ) + 1 + r ^ (1 / 16 : ℝ)) ≤ 3 := by
  obtain ⟨h1, h2, h3⟩ := far_aux hu hur ha
  have e : u * (1 + r) ^ a * (u ^ (-(1 / 2) : ℝ) + 1 + r ^ (1 / 16 : ℝ)) =
      (u * u ^ (-(1 / 2) : ℝ)) * (1 + r) ^ a + u * (1 + r) ^ a +
        u * r ^ (1 / 16 : ℝ) * (1 + r) ^ a := by ring
  rw [e, mul_rpow_neg_half hu]
  linarith

/-- **The weighted sup norms of the truncated vorticity, uniformly in `ν ≥ 1`**:
`|ω̄₀(y)| ≤ M |y|` on the closed upper half-plane and `‖w₂ ω̄₀ φ₁‖_∞, ‖w₂ ω̄₀ φ_{g,1}‖_∞ ≤ M`
on the quadrant, `w₂(y) = |y|²/(1 + |y|²)`. -/
theorem exists_weightedNorm_truncatedProfile_le (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ M, 0 ≤ M ∧ ∀ ν, 1 ≤ ν →
      (∀ y : ℝ^2, 0 ≤ y 1 → |(truncatedProfile P χ ν).1 y| ≤ M * ‖y‖) ∧
      weightedNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (truncatedProfile P χ ν).1 x)
          (decayWeight 0) ≤ ENNReal.ofReal M ∧
      weightedNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (truncatedProfile P χ ν).1 x)
          (growWeight 0) ≤ ENNReal.ofReal M := by
  obtain ⟨K, hK0, hK⟩ := hP.exists_abs_vorticity_le
  obtain ⟨B, hB0, hB⟩ := exists_weight_envelope
  set a := P.farFieldExponent - 1 with ha
  have hαm := hP.farFieldExponent_mem
  have ha0 : a ≤ -(17 / 16) := by rw [ha]; linarith [hαm.2]
  refine ⟨max (3 * (K * B)) K, by positivity, fun ν hν ↦ ?_⟩
  set f := (truncatedProfile P χ ν).1 with hf
  -- the bound near the axis
  have hfa : ∀ x : ℝ^2, 0 < x 1 → |f x| ≤ K * |x 0| * (1 + ‖x‖) ^ a := fun x hx ↦
    (abs_truncatedProfile_fst_le hχ ν x).trans (hK x hx)
  have hlin : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ max (3 * (K * B)) K * ‖y‖ := by
    intro y hy
    have hcont : ContinuousOn (fun z ↦ |f z|) {z | 0 ≤ z 1} :=
      (continuousOn_truncatedProfile_fst hP hχ ν).abs
    refine le_of_forall_upper hcont hy (continuous_const.mul continuous_norm).continuousAt
      fun w hw ↦ ?_
    have h1 : (1 + ‖w‖) ^ a ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg w]) (by linarith)
    calc |f w| ≤ K * |w 0| * (1 + ‖w‖) ^ a := hfa w hw
      _ ≤ K * ‖w‖ * 1 := by
          gcongr
          exact abs_apply_le_norm w 0
      _ ≤ max (3 * (K * B)) K * ‖w‖ := by rw [mul_one]; gcongr; exact le_max_right _ _
  -- the weighted sup norms
  have hpt : ∀ x ∈ quadrant, ∀ φ : ℝ^2 → ℝ, (‖x‖ ≤ 1 → |φ x| ≤ B * (x 0 ^ (-(1 / 2) : ℝ) *
      ‖x‖ ^ (-(12 / 5) : ℝ) + ‖x‖ ^ (-(1 / 6) : ℝ) + 1)) →
      (1 ≤ ‖x‖ → |φ x| ≤ B * (x 0 ^ (-(1 / 2) : ℝ) + 1 + ‖x‖ ^ (1 / 16 : ℝ))) →
      |‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x * φ x| ≤ 3 * (K * B) := by
    intro x hx φ hnear hfar
    have hx0 : 0 < x 0 := hx.1
    have hxr : x 0 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 0)
    obtain ⟨hw0, hw2, hw1⟩ := weight_bounds x
    have hfx : |f x| ≤ K * x 0 * (1 + ‖x‖) ^ a := by
      have := hfa x hx.2; rwa [abs_of_pos hx0] at this
    have hpa : 0 ≤ (1 + ‖x‖) ^ a := Real.rpow_nonneg (by positivity) _
    rw [abs_mul, abs_mul, abs_of_nonneg hw0]
    by_cases hr : ‖x‖ ≤ 1
    · have h1 : (1 + ‖x‖) ^ a ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
      have hE : 0 ≤ x 0 ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ) + ‖x‖ ^ (-(1 / 6) : ℝ) + 1 := by
        positivity
      calc ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * |f x| * |φ x|
          ≤ ‖x‖ ^ 2 * (K * x 0 * 1) * (B * (x 0 ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ) +
              ‖x‖ ^ (-(1 / 6) : ℝ) + 1)) := by
            gcongr
            · exact hfx.trans (by gcongr)
            · exact hnear hr
        _ = K * B * (‖x‖ ^ 2 * x 0 * (x 0 ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ) +
              ‖x‖ ^ (-(1 / 6) : ℝ) + 1)) := by ring
        _ ≤ K * B * 3 := by gcongr; exact near_bound hx0 hxr hr
        _ = 3 * (K * B) := by ring
    · push Not at hr
      calc ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * |f x| * |φ x|
          ≤ 1 * (K * x 0 * (1 + ‖x‖) ^ a) * (B * (x 0 ^ (-(1 / 2) : ℝ) + 1 +
              ‖x‖ ^ (1 / 16 : ℝ))) := by
            gcongr
            exact hfar hr.le
        _ = K * B * (x 0 * (1 + ‖x‖) ^ a * (x 0 ^ (-(1 / 2) : ℝ) + 1 +
              ‖x‖ ^ (1 / 16 : ℝ))) := by ring
        _ ≤ K * B * 3 := by gcongr; exact far_bound hx0 hxr ha0
        _ = 3 * (K * B) := by ring
  have hM : 3 * (K * B) ≤ max (3 * (K * B)) K := le_max_left _ _
  refine ⟨hlin, ?_, ?_⟩
  · refine iSup₂_le fun x hx ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hpt x hx (decayWeight 0) (fun h ↦ ((hB x hx).1 h).1)
      (fun h ↦ ((hB x hx).2 h).1)).trans hM)
  · refine iSup₂_le fun x hx ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hpt x hx (growWeight 0) (fun h ↦ ((hB x hx).1 h).2)
      (fun h ↦ ((hB x hx).2 h).2)).trans hM)

/-- **The Hölder weight `ψ₁` near the origin and in the far field**: `|ψ₁(x)| ≤ B |x|⁻²`,
`|∇ψ₁(x)| ≤ B |x|⁻³` for `0 < |x| ≤ 1`, and `|ψ₁(x)| ≤ B`, `|∇ψ₁(x)| ≤ B |x|⁻¹` for `|x| ≥ 1`. -/
private theorem exists_holderWeight_zero_envelope : ∃ B, 0 ≤ B ∧ ∀ x : ℝ^2, x ≠ 0 →
    (‖x‖ ≤ 1 → |holderWeight 0 x| ≤ B / ‖x‖ ^ 2 ∧ ‖fderiv ℝ (holderWeight 0) x‖ ≤ B / ‖x‖ ^ 3) ∧
    (1 ≤ ‖x‖ → |holderWeight 0 x| ≤ B ∧ ‖fderiv ℝ (holderWeight 0) x‖ ≤ B / ‖x‖) := by
  set c : Fin 4 → ℝ := fun k ↦ (holderWeightCoeff 0 k : ℝ)
  set e : Fin 4 → ℝ := fun k ↦ (holderWeightExponent 0 k : ℝ)
  have he : ∀ k, -(2 : ℝ) ≤ e k ∧ e k ≤ 0 := by
    intro k; fin_cases k <;> norm_num [e, holderWeightExponent]
  have hψ : holderWeight 0 = fun y ↦ ∑ k ∈ Finset.univ, c k * ‖y‖ ^ e k := rfl
  set B₁ := ∑ k ∈ Finset.univ, |c k|
  set B₂ := ∑ k ∈ Finset.univ, |c k| * |e k|
  have hB₁ : 0 ≤ B₁ := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hB₂ : 0 ≤ B₂ := Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨B₁ + B₂, by positivity, fun x hx ↦ ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩⟩
  · have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le Finset.univ c e (a := 2)
      (fun k _ ↦ (he k).1) hx hr
    have h2 := PDE.Analysis.Radial.norm_fderiv_sum_mul_norm_rpow_le Finset.univ c e (a := 2)
      (fun k _ ↦ (he k).1) hx hr
    simp only [Real.one_rpow, mul_one] at h1 h2
    have e2 : ‖x‖ ^ (-(2 : ℝ)) = 1 / ‖x‖ ^ 2 := by
      rw [Real.rpow_neg hr0.le, Real.rpow_two, one_div]
    have e3 : ‖x‖ ^ (-(2 : ℝ) - 1) = 1 / ‖x‖ ^ 3 := by
      rw [show -(2 : ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le,
        Real.rpow_natCast, one_div]
    rw [e2] at h1
    rw [e3] at h2
    rw [hψ]
    constructor
    · refine h1.trans ?_
      rw [mul_one_div]; gcongr; linarith
    · refine h2.trans ?_
      rw [mul_one_div]; gcongr; linarith
  · have h1 := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le_of_one_le Finset.univ c e (b := 0)
      (fun k _ ↦ (he k).2) hr
    have h2 := PDE.Analysis.Radial.norm_fderiv_sum_mul_norm_rpow_le_of_one_le Finset.univ c e
      (b := 0) (fun k _ ↦ (he k).2) hr
    have hr0 : 0 < ‖x‖ := lt_of_lt_of_le one_pos hr
    rw [Real.rpow_zero, mul_one] at h1
    rw [zero_sub, Real.rpow_neg_one, ← div_eq_mul_inv] at h2
    rw [hψ]
    exact ⟨h1.trans (by linarith), h2.trans (by gcongr; linarith)⟩

/-- **The weighted Hölder seminorm of the truncated vorticity, uniformly in `ν ≥ 1`**:
`[w₂ ω̄₀ ψ₁]_{C^{1/2}_{g₁}} ≤ M`. The function `w₂ ω̄₀ ψ₁` is at most `A |x|^{1/2}` with gradient
at most `K |x|^{-1/2}` on the quadrant, uniformly in `ν`, and the gap weight satisfies
`g₁(h) |h|^{1/2} ≤ c`. -/
theorem exists_weightedHolder_truncatedProfile_le (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ M, 0 ≤ M ∧ ∀ ν, 1 ≤ ν →
      weightedHolder 0 (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (truncatedProfile P χ ν).1 x) ≤
        ENNReal.ofReal M := by
  obtain ⟨K, hK0, hK⟩ := hP.exists_abs_vorticity_le
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_fderiv_truncatedProfile_le hP hχ
  obtain ⟨Bψ, hBψ0, hBψ⟩ := exists_holderWeight_zero_envelope
  set a := P.farFieldExponent - 1 with ha
  have hαm := hP.farFieldExponent_mem
  have ha0 : a ≤ -(1 / 2) := by rw [ha]; linarith [hαm.2]
  set A := K * Bψ with hA
  set K' := K * Bψ + Bψ * C₁ + 2 * (K * Bψ) with hK'
  set c := 1 + holderGap 0 (EuclideanSpace.single 1 1) with hc
  refine ⟨max ((2 * 3 ^ (1 / 2 : ℝ) * A + K') * c) 0, le_max_right _ _, fun ν hν ↦ ?_⟩
  set f := (truncatedProfile P χ ν).1 with hf
  set W : ℝ^2 → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) with hW
  set H : ℝ^2 → ℝ := fun x ↦ W x * f x * holderWeight 0 x with hH
  have hfa : ∀ x ∈ quadrant, |f x| ≤ K * ‖x‖ * (1 + ‖x‖) ^ a := by
    intro x hx
    refine ((abs_truncatedProfile_fst_le hχ ν x).trans (hK x hx.2)).trans ?_
    gcongr
    exact abs_apply_le_norm x 0
  have hU : ∀ x ∈ quadrant, x ∈ upperHalfPlane := fun x hx ↦ hx.2
  have hderiv : ∀ x ∈ quadrant, HasFDerivAt H
      ((W x * f x) • fderiv ℝ (holderWeight 0) x +
        holderWeight 0 x • (W x • fderiv ℝ f x + f x • fderiv ℝ W x)) x := by
    intro x hx
    have hw := (weight_fderiv x).1.hasFDerivAt
    have hfd := ((hC₁ ν hν x (hU x hx)).1).hasFDerivAt
    have hψd := (differentiableAt_holderWeight 0 (ne_zero_of_mem_quadrant hx)).hasFDerivAt
    exact (hw.mul hfd).mul hψd
  have hbound : ∀ x ∈ quadrant, ‖H x‖ ≤ A * ‖x‖ ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ H x‖ ≤ K' * ‖x‖ ^ (1 / 2 - 1 : ℝ) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_zero_of_mem_quadrant hx
    have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    obtain ⟨hw0, hw2, hw1⟩ := weight_bounds x
    obtain ⟨-, hdw, hdw'⟩ := weight_fderiv x
    have hdw3 := hdw' hx0
    have hfx := hfa x hx
    have hfd := (hC₁ ν hν x (hU x hx)).2
    have hpa : 0 < (1 + ‖x‖) ^ a := Real.rpow_pos_of_pos (by positivity) _
    have hpa1 : (1 + ‖x‖) ^ a ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
    have hHn : ‖H x‖ = W x * |f x| * |holderWeight 0 x| := by
      rw [hH, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw0]
    have hDn : ‖fderiv ℝ H x‖ ≤ W x * |f x| * ‖fderiv ℝ (holderWeight 0) x‖ +
        |holderWeight 0 x| * (W x * ‖fderiv ℝ f x‖ + |f x| * ‖fderiv ℝ W x‖) := by
      rw [(hderiv x hx).fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw0]
    have hq : 0 < ‖x‖ ^ (1 / 2 - 1 : ℝ) := Real.rpow_pos_of_pos hr0 _
    by_cases hr : ‖x‖ ≤ 1
    · obtain ⟨hψ, hdψ⟩ := (hBψ x hx0).1 hr
      have hfr : |f x| ≤ K * ‖x‖ := hfx.trans (by
        calc K * ‖x‖ * (1 + ‖x‖) ^ a ≤ K * ‖x‖ * 1 := by gcongr
          _ = K * ‖x‖ := mul_one _)
      have hfd' : ‖fderiv ℝ f x‖ ≤ C₁ := hfd.trans (by
        calc C₁ * (1 + ‖x‖) ^ (P.farFieldExponent - 1) ≤ C₁ * 1 := by
              rw [← ha]; gcongr
          _ = C₁ := mul_one _)
      have hsq : ‖x‖ ≤ ‖x‖ ^ (1 / 2 : ℝ) := by
        calc ‖x‖ = ‖x‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ‖x‖ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr (by norm_num)
      have hinv : 1 ≤ ‖x‖ ^ (1 / 2 - 1 : ℝ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr (by norm_num)
      have hr2 : 0 < ‖x‖ ^ 2 := by positivity
      have hr3 : 0 < ‖x‖ ^ 3 := by positivity
      constructor
      · rw [hHn]
        calc W x * |f x| * |holderWeight 0 x| ≤ ‖x‖ ^ 2 * (K * ‖x‖) * (Bψ / ‖x‖ ^ 2) := by
              gcongr
          _ = A * ‖x‖ := by rw [hA]; field_simp
          _ ≤ A * ‖x‖ ^ (1 / 2 : ℝ) := by gcongr
      · refine hDn.trans ?_
        calc W x * |f x| * ‖fderiv ℝ (holderWeight 0) x‖ +
              |holderWeight 0 x| * (W x * ‖fderiv ℝ f x‖ + |f x| * ‖fderiv ℝ W x‖)
            ≤ ‖x‖ ^ 2 * (K * ‖x‖) * (Bψ / ‖x‖ ^ 3) +
              Bψ / ‖x‖ ^ 2 * (‖x‖ ^ 2 * C₁ + K * ‖x‖ * (2 * ‖x‖)) := by
              gcongr
          _ = K' := by rw [hK']; field_simp; ring
          _ ≤ K' * ‖x‖ ^ (1 / 2 - 1 : ℝ) := by
              have : 0 ≤ K' := by positivity
              nlinarith
    · push Not at hr
      obtain ⟨hψ, hdψ⟩ := (hBψ x hx0).2 hr.le
      have h1a : ‖x‖ * (1 + ‖x‖) ^ a ≤ 1 := by
        calc ‖x‖ * (1 + ‖x‖) ^ a ≤ (1 + ‖x‖) ^ (1 : ℝ) * (1 + ‖x‖) ^ a := by
              rw [Real.rpow_one]; gcongr; linarith
          _ = (1 + ‖x‖) ^ (1 + a) := (Real.rpow_add (by positivity) _ _).symm
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hαm.2])
      have hra : (1 + ‖x‖) ^ a ≤ ‖x‖ ^ (1 / 2 - 1 : ℝ) := by
        calc (1 + ‖x‖) ^ a ≤ ‖x‖ ^ a := Real.rpow_le_rpow_of_nonpos hr0 (by linarith)
              (by linarith)
          _ ≤ ‖x‖ ^ (1 / 2 - 1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr.le (by linarith)
      have hsq : 1 ≤ ‖x‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow hr.le (by norm_num)
      constructor
      · rw [hHn]
        calc W x * |f x| * |holderWeight 0 x| ≤ 1 * (K * ‖x‖ * (1 + ‖x‖) ^ a) * Bψ := by
              gcongr
          _ = A * (‖x‖ * (1 + ‖x‖) ^ a) := by rw [hA]; ring
          _ ≤ A * 1 := by gcongr
          _ ≤ A * ‖x‖ ^ (1 / 2 : ℝ) := by gcongr
      · refine hDn.trans ?_
        have hfd' : ‖fderiv ℝ f x‖ ≤ C₁ * (1 + ‖x‖) ^ a := by rw [ha]; exact hfd
        have hr2 : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ hr.le
        calc W x * |f x| * ‖fderiv ℝ (holderWeight 0) x‖ +
              |holderWeight 0 x| * (W x * ‖fderiv ℝ f x‖ + |f x| * ‖fderiv ℝ W x‖)
            ≤ 1 * (K * ‖x‖ * (1 + ‖x‖) ^ a) * (Bψ / ‖x‖) +
              Bψ * (1 * (C₁ * (1 + ‖x‖) ^ a) + K * ‖x‖ * (1 + ‖x‖) ^ a * (2 / ‖x‖ ^ 3)) := by
              gcongr
          _ = (1 + ‖x‖) ^ a * (K * Bψ + Bψ * C₁ + 2 * (K * Bψ) / ‖x‖ ^ 2) := by
              field_simp; ring
          _ ≤ (1 + ‖x‖) ^ a * K' := by
              rw [hK']
              gcongr
              exact div_le_self (by positivity) hr2
          _ ≤ ‖x‖ ^ (1 / 2 - 1 : ℝ) * K' := by
              have : 0 ≤ K' := by positivity
              gcongr
          _ = K' * ‖x‖ ^ (1 / 2 - 1 : ℝ) := mul_comm _ _
  have key := HolderSpace.weightedSeminorm_le_of_rpow_bounds (H := H) convex_quadrant
    (α := 1 / 2) (by norm_num) (by norm_num)
    (fun x hx ↦ (hderiv x hx).differentiableAt) (fun x hx ↦ (hbound x hx).1)
    (fun x hx _ ↦ (hbound x hx).2) (g := holderGap 0) (c := c)
    (fun h _ ↦ holderGap_mul_rpow_le 0 h)
  exact key.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- **The truncated vorticity in the weighted class, uniformly in `ν ≥ 1`**: with
`w₂(x) = |x|²/(1 + |x|²)`, `‖w₂ ω̄₀‖_{X₁} ≤ M` and `|ω̄₀(y)| ≤ M |y|` on the closed upper
half-plane, the hypotheses of the weighted 3D velocity estimates (`sourceNorm` of
`Velocity/SourceBounds.lean`, Part I, Lemmas 6.11-6.12 and (6.97)). Proof: the two weighted sup
norms are `exists_weightedNorm_truncatedProfile_le` and the weighted Hölder seminorm is
`exists_weightedHolder_truncatedProfile_le`. -/
theorem exists_sourceNorm_truncatedProfile_le (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ M, 0 ≤ M ∧ ∀ ν, 1 ≤ ν →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (truncatedProfile P χ ν).1 x) ≤
          ENNReal.ofReal M ∧
        ∀ y : ℝ^2, 0 ≤ y 1 → |(truncatedProfile P χ ν).1 y| ≤ M * ‖y‖ := by
  obtain ⟨M₁, hM₁, h₁⟩ := exists_weightedNorm_truncatedProfile_le hP hχ
  obtain ⟨M₂, hM₂, h₂⟩ := exists_weightedHolder_truncatedProfile_le hP hχ
  refine ⟨max M₁ M₂, le_max_of_le_left hM₁, fun ν hν ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · obtain ⟨-, hd, hg⟩ := h₁ ν hν
    have hm₁ : ENNReal.ofReal M₁ ≤ ENNReal.ofReal (max M₁ M₂) :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hm₂ : ENNReal.ofReal M₂ ≤ ENNReal.ofReal (max M₁ M₂) :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)
    exact max_le (max_le (hd.trans hm₁) (hg.trans hm₁)) ((h₂ ν hν).trans hm₂)
  · exact ((h₁ ν hν).1 y hy).trans (by gcongr; exact le_max_left _ _)

/-! ### The tail of the profile -/

/-- The tail `ω̄ - ω̄₀ = (1 - χ_ν) ω̄` vanishes on the disc of radius `ν`. -/
theorem vorticity_sub_truncatedProfile_eq_zero (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    {x : ℝ^2} (hx : ‖x‖ ≤ ν) : P.vorticity x - (truncatedProfile P χ ν).1 x = 0 := by
  simp only [truncatedProfile_fst, truncationCutoff_eq_one hχ hν hx, one_mul, sub_self]

/-- `r ⟨r⟩^a ≤ r^{1/2} ⟨r⟩^{-1/4}` and `⟨r⟩^a ≤ r^{-1/2} ⟨r⟩^{-1/4}` for `r ≥ 1` and
`a ≤ -21/16`. -/
private theorem tail_rpow_le {r a : ℝ} (hr : 1 ≤ r) (ha : a ≤ -(21 / 16)) :
    r * (1 + r) ^ a ≤ r ^ (1 / 2 : ℝ) * (1 + r) ^ (-(1 / 4) : ℝ) ∧
      (1 + r) ^ a ≤ r ^ (1 / 2 - 1 : ℝ) * (1 + r) ^ (-(1 / 4) : ℝ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1r : 0 < 1 + r := by linarith
  have hsplit : ∀ b : ℝ, (1 + r) ^ a = (1 + r) ^ (a - b) * (1 + r) ^ b := fun b ↦ by
    rw [← Real.rpow_add h1r]; congr 1; ring
  constructor
  · have hsq : r = r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hr0]; norm_num
    have e1 : r ^ (1 / 2 : ℝ) ≤ (1 + r) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hr0.le (by linarith) (by norm_num)
    have e2 : (1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ (a - -(1 / 4)) ≤ 1 := by
      rw [← Real.rpow_add h1r]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hp : 0 ≤ (1 + r) ^ (a - -(1 / 4)) := Real.rpow_nonneg h1r.le _
    have hq : 0 ≤ (1 + r) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg h1r.le _
    have hs : 0 ≤ r ^ (1 / 2 : ℝ) := Real.rpow_nonneg hr0.le _
    have e0 : r * (1 + r) ^ a = (r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) *
        ((1 + r) ^ (a - -(1 / 4)) * (1 + r) ^ (-(1 / 4) : ℝ)) := by
      rw [← hsq, ← hsplit]
    calc r * (1 + r) ^ a
        = r ^ (1 / 2 : ℝ) * (r ^ (1 / 2 : ℝ) * (1 + r) ^ (a - -(1 / 4))) *
            (1 + r) ^ (-(1 / 4) : ℝ) := by rw [e0]; ring
      _ ≤ r ^ (1 / 2 : ℝ) * ((1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ (a - -(1 / 4))) *
            (1 + r) ^ (-(1 / 4) : ℝ) := by gcongr
      _ ≤ r ^ (1 / 2 : ℝ) * 1 * (1 + r) ^ (-(1 / 4) : ℝ) := by gcongr
      _ = r ^ (1 / 2 : ℝ) * (1 + r) ^ (-(1 / 4) : ℝ) := by ring
  · have e1 : (1 + r) ^ (a - -(1 / 4)) ≤ r ^ (a - -(1 / 4)) :=
      Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
    have e2 : r ^ (a - -(1 / 4)) ≤ r ^ (1 / 2 - 1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    have hq : 0 ≤ (1 + r) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg h1r.le _
    rw [hsplit (-(1 / 4))]
    exact mul_le_mul_of_nonneg_right (e1.trans e2) hq

/-- **The tail of the profile in `X₁`**: for `ν ≥ 1`, `‖ω̄ - ω̄₀‖_{X₁} ≤ C ν^{-1/4}`. The tail
`(1 - χ_ν) ω̄` vanishes on `|x| ≤ ν`; beyond it `|ω̄(x)|, |ω̄₀(x)| ≤ K x₀ ⟨x⟩^{ᾱ₁ - 1}` and
`|∇ω̄(x)|, |∇ω̄₀(x)| ≲ ⟨x⟩^{ᾱ₁ - 1}` with `ᾱ₁ < -1/3`, so every weighted term of the norm carries a
factor `⟨x⟩^{-1/4} ≤ ν^{-1/4}`. -/
theorem exists_sourceNorm_vorticity_sub_truncatedProfile_le (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) : ∃ C, 0 ≤ C ∧ ∀ ν, 1 ≤ ν →
      sourceNorm (fun x ↦ P.vorticity x - (truncatedProfile P χ ν).1 x) ≤
        ENNReal.ofReal (C * ν ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := hP.exists_abs_vorticity_le
  obtain ⟨Cd, hCd0, hCd⟩ := hP.exists_vorticity_decay
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_fderiv_truncatedProfile_le hP hχ
  obtain ⟨B, hB0, hB⟩ := exists_weight_envelope
  obtain ⟨Bψ, hBψ0, hBψ⟩ := exists_holderWeight_zero_envelope
  set a := P.farFieldExponent - 1 with ha
  have hαm := hP.farFieldExponent_mem
  have ha' : a + 1 / 4 ≤ -(17 / 16) := by rw [ha]; linarith [hαm.2]
  have ha'' : a ≤ -(21 / 16) := by linarith
  set A := 2 * K * Bψ with hA
  set K' := Bψ * (2 * K + Cd + C₁) with hK'
  set c := 1 + holderGap 0 (EuclideanSpace.single 1 1) with hc
  set Cs := max (max (6 * (K * B)) ((2 * 3 ^ (1 / 2 : ℝ) * A + K') * c)) 0 with hCs
  refine ⟨Cs, le_max_right _ _, fun ν hν ↦ ?_⟩
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  have hνq : 0 ≤ ν ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hν0.le _
  set f : ℝ^2 → ℝ := fun x ↦ P.vorticity x - (truncatedProfile P χ ν).1 x with hf
  have hρν : ∀ x : ℝ^2, ν ≤ ‖x‖ → (1 + ‖x‖) ^ (-(1 / 4) : ℝ) ≤ ν ^ (-(1 / 4) : ℝ) :=
    fun x hx ↦ Real.rpow_le_rpow_of_nonpos hν0 (by linarith [norm_nonneg x]) (by norm_num)
  have hzero : ∀ x : ℝ^2, ‖x‖ ≤ ν → f x = 0 := fun x hx ↦
    vorticity_sub_truncatedProfile_eq_zero hχ hν0 hx
  have hfa : ∀ x : ℝ^2, 0 < x 1 → |f x| ≤ 2 * K * |x 0| * (1 + ‖x‖) ^ a := fun x hx ↦ by
    have h1 := hK x hx
    have h2 := (abs_truncatedProfile_fst_le hχ ν x).trans h1
    have h3 : |f x| ≤ |P.vorticity x| + |(truncatedProfile P χ ν).1 x| := by
      have h := abs_add_le (P.vorticity x) (-(truncatedProfile P χ ν).1 x)
      rwa [abs_neg, ← sub_eq_add_neg] at h
    linarith
  -- the weighted sup norms
  have hpt : ∀ x ∈ quadrant, ∀ φ : ℝ^2 → ℝ,
      (1 ≤ ‖x‖ → |φ x| ≤ B * (x 0 ^ (-(1 / 2) : ℝ) + 1 + ‖x‖ ^ (1 / 16 : ℝ))) →
      |f x * φ x| ≤ 6 * (K * B) * ν ^ (-(1 / 4) : ℝ) := by
    intro x hx φ hfar
    by_cases hr : ‖x‖ ≤ ν
    · rw [hzero x hr, zero_mul, abs_zero]; positivity
    push Not at hr
    have hx0 : 0 < x 0 := hx.1
    have hxr : x 0 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 0)
    have hfx : |f x| ≤ 2 * K * x 0 * (1 + ‖x‖) ^ a := by
      have := hfa x hx.2; rwa [abs_of_pos hx0] at this
    have h1x : 0 < 1 + ‖x‖ := by positivity
    have hsplit : (1 + ‖x‖) ^ a =
        (1 + ‖x‖) ^ (a + 1 / 4) * (1 + ‖x‖) ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_add h1x]; congr 1; ring
    have hfb := far_bound hx0 hxr ha'
    have hφ := hfar (hν.trans hr.le)
    have hq0 : 0 ≤ (1 + ‖x‖) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg h1x.le _
    have hE : 0 ≤ x 0 * (1 + ‖x‖) ^ (a + 1 / 4) *
        (x 0 ^ (-(1 / 2) : ℝ) + 1 + ‖x‖ ^ (1 / 16 : ℝ)) := by positivity
    calc |f x * φ x| = |f x| * |φ x| := abs_mul _ _
      _ ≤ (2 * K * x 0 * (1 + ‖x‖) ^ a) *
          (B * (x 0 ^ (-(1 / 2) : ℝ) + 1 + ‖x‖ ^ (1 / 16 : ℝ))) :=
          mul_le_mul hfx hφ (abs_nonneg _) (by positivity)
      _ = 2 * K * B * (x 0 * (1 + ‖x‖) ^ (a + 1 / 4) *
          (x 0 ^ (-(1 / 2) : ℝ) + 1 + ‖x‖ ^ (1 / 16 : ℝ))) * (1 + ‖x‖) ^ (-(1 / 4) : ℝ) := by
          rw [hsplit]; ring
      _ ≤ 2 * K * B * 3 * ν ^ (-(1 / 4) : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfb (by positivity)) (hρν x hr.le) hq0
            (by positivity)
      _ = 6 * (K * B) * ν ^ (-(1 / 4) : ℝ) := by ring
  have hsup : ∀ φ : ℝ^2 → ℝ, (∀ x ∈ quadrant, 1 ≤ ‖x‖ →
      |φ x| ≤ B * (x 0 ^ (-(1 / 2) : ℝ) + 1 + ‖x‖ ^ (1 / 16 : ℝ))) →
      weightedNorm f φ ≤ ENNReal.ofReal (6 * (K * B) * ν ^ (-(1 / 4) : ℝ)) := by
    intro φ hφ
    refine iSup₂_le fun x hx ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hpt x hx φ (hφ x hx))
  -- the weighted Hölder seminorm
  set H : ℝ^2 → ℝ := fun x ↦ f x * holderWeight 0 x with hH
  have hU : ∀ x ∈ quadrant, x ∈ upperHalfPlane := fun x hx ↦ hx.2
  have hfd : ∀ x ∈ upperHalfPlane, HasFDerivAt f
      (fderiv ℝ P.vorticity x - fderiv ℝ (truncatedProfile P χ ν).1 x) x := fun x hx ↦
    ((hCd x hx).1.hasFDerivAt).sub ((hC₁ ν hν x hx).1.hasFDerivAt)
  have hderiv : ∀ x ∈ quadrant, HasFDerivAt H
      (f x • fderiv ℝ (holderWeight 0) x + holderWeight 0 x •
        (fderiv ℝ P.vorticity x - fderiv ℝ (truncatedProfile P χ ν).1 x)) x := by
    intro x hx
    have hψd := (differentiableAt_holderWeight 0 (ne_zero_of_mem_quadrant hx)).hasFDerivAt
    exact (hfd x (hU x hx)).mul hψd
  have hbound : ∀ x ∈ quadrant, ‖H x‖ ≤ A * ν ^ (-(1 / 4) : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ H x‖ ≤ K' * ν ^ (-(1 / 4) : ℝ) * ‖x‖ ^ (1 / 2 - 1 : ℝ) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_zero_of_mem_quadrant hx
    have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hs0 : 0 ≤ ‖x‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hr0.le _
    have hs1 : 0 ≤ ‖x‖ ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg hr0.le _
    by_cases hr : ‖x‖ < ν
    · have hev : H =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hr] with y hy
        simp only [hH, hzero y (le_of_lt hy), zero_mul]
      have hHx : H x = 0 := hev.self_of_nhds
      rw [hev.fderiv_eq, hHx, fderiv_const_apply, norm_zero, norm_zero]
      exact ⟨by positivity, by positivity⟩
    push Not at hr
    have h1 : 1 ≤ ‖x‖ := hν.trans hr
    obtain ⟨hψ, hdψ⟩ := (hBψ x hx0).2 h1
    obtain ⟨e1, e2⟩ := tail_rpow_le h1 ha''
    have hpa : 0 ≤ (1 + ‖x‖) ^ a := Real.rpow_nonneg (by positivity) _
    have hfx : |f x| ≤ 2 * K * (‖x‖ * (1 + ‖x‖) ^ a) := by
      calc |f x| ≤ 2 * K * |x 0| * (1 + ‖x‖) ^ a := hfa x hx.2
        _ ≤ 2 * K * ‖x‖ * (1 + ‖x‖) ^ a := by gcongr; exact abs_apply_le_norm x 0
        _ = 2 * K * (‖x‖ * (1 + ‖x‖) ^ a) := by ring
    have hfdx : ‖fderiv ℝ P.vorticity x - fderiv ℝ (truncatedProfile P χ ν).1 x‖ ≤
        (Cd + C₁) * (1 + ‖x‖) ^ a := by
      have h₁ := (hCd x (hU x hx)).2.2
      have h₂ := (hC₁ ν hν x (hU x hx)).2
      calc _ ≤ ‖fderiv ℝ P.vorticity x‖ + ‖fderiv ℝ (truncatedProfile P χ ν).1 x‖ :=
            norm_sub_le _ _
        _ ≤ Cd * (1 + ‖x‖) ^ a + C₁ * (1 + ‖x‖) ^ a := add_le_add h₁ h₂
        _ = (Cd + C₁) * (1 + ‖x‖) ^ a := by ring
    have hρ := hρν x hr
    have hq0 : 0 ≤ (1 + ‖x‖) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (by positivity) _
    constructor
    · have hHn : ‖H x‖ = |f x| * |holderWeight 0 x| := by
        rw [hH, Real.norm_eq_abs, abs_mul]
      rw [hHn]
      calc |f x| * |holderWeight 0 x| ≤ 2 * K * (‖x‖ * (1 + ‖x‖) ^ a) * Bψ :=
            mul_le_mul hfx hψ (abs_nonneg _) (by positivity)
        _ ≤ 2 * K * (‖x‖ ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (-(1 / 4) : ℝ)) * Bψ := by gcongr
        _ = A * (1 + ‖x‖) ^ (-(1 / 4) : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by rw [hA]; ring
        _ ≤ A * ν ^ (-(1 / 4) : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by gcongr
    · rw [(hderiv x hx).fderiv]
      have hD : ‖f x • fderiv ℝ (holderWeight 0) x + holderWeight 0 x •
          (fderiv ℝ P.vorticity x - fderiv ℝ (truncatedProfile P χ ν).1 x)‖ ≤
          |f x| * ‖fderiv ℝ (holderWeight 0) x‖ + |holderWeight 0 x| *
            ‖fderiv ℝ P.vorticity x - fderiv ℝ (truncatedProfile P χ ν).1 x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine hD.trans ?_
      have hdψ' : |f x| * ‖fderiv ℝ (holderWeight 0) x‖ ≤
          2 * K * (‖x‖ * (1 + ‖x‖) ^ a) * (Bψ / ‖x‖) :=
        mul_le_mul hfx hdψ (norm_nonneg _) (by positivity)
      have hψ' : |holderWeight 0 x| *
          ‖fderiv ℝ P.vorticity x - fderiv ℝ (truncatedProfile P χ ν).1 x‖ ≤
          Bψ * ((Cd + C₁) * (1 + ‖x‖) ^ a) :=
        mul_le_mul hψ hfdx (norm_nonneg _) hBψ0
      have he : 2 * K * (‖x‖ * (1 + ‖x‖) ^ a) * (Bψ / ‖x‖) + Bψ * ((Cd + C₁) * (1 + ‖x‖) ^ a) =
          K' * (1 + ‖x‖) ^ a := by
        rw [hK']; field_simp; ring
      have hK'0 : 0 ≤ K' := by rw [hK']; positivity
      calc _ ≤ 2 * K * (‖x‖ * (1 + ‖x‖) ^ a) * (Bψ / ‖x‖) +
            Bψ * ((Cd + C₁) * (1 + ‖x‖) ^ a) := add_le_add hdψ' hψ'
        _ = K' * (1 + ‖x‖) ^ a := he
        _ ≤ K' * (‖x‖ ^ (1 / 2 - 1 : ℝ) * (1 + ‖x‖) ^ (-(1 / 4) : ℝ)) :=
            mul_le_mul_of_nonneg_left e2 hK'0
        _ ≤ K' * (‖x‖ ^ (1 / 2 - 1 : ℝ) * ν ^ (-(1 / 4) : ℝ)) := by gcongr
        _ = K' * ν ^ (-(1 / 4) : ℝ) * ‖x‖ ^ (1 / 2 - 1 : ℝ) := by ring
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  have key := HolderSpace.weightedSeminorm_le_of_rpow_bounds (H := H) convex_quadrant
    (α := 1 / 2) (by norm_num) (by norm_num)
    (fun x hx ↦ (hderiv x hx).differentiableAt) (fun x hx ↦ (hbound x hx).1)
    (fun x hx _ ↦ (hbound x hx).2) (g := holderGap 0) (c := c)
    (fun h _ ↦ holderGap_mul_rpow_le 0 h)
  have hH' : weightedHolder 0 f ≤
      ENNReal.ofReal ((2 * 3 ^ (1 / 2 : ℝ) * A + K') * c * ν ^ (-(1 / 4) : ℝ)) := by
    refine key.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    ring
  have hm₁ : 6 * (K * B) * ν ^ (-(1 / 4) : ℝ) ≤ Cs * ν ^ (-(1 / 4) : ℝ) :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hνq
  have hm₂ : (2 * 3 ^ (1 / 2 : ℝ) * A + K') * c * ν ^ (-(1 / 4) : ℝ) ≤
      Cs * ν ^ (-(1 / 4) : ℝ) :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hνq
  refine max_le (max_le ?_ ?_) (hH'.trans (ENNReal.ofReal_le_ofReal hm₂))
  · exact (hsup (decayWeight 0) fun x hx h ↦ ((hB x hx).2 h).1).trans
      (ENNReal.ofReal_le_ofReal hm₁)
  · exact (hsup (growWeight 0) fun x hx h ↦ ((hB x hx).2 h).2).trans
      (ENNReal.ofReal_le_ofReal hm₁)

end Euler.BoundaryBlowup
