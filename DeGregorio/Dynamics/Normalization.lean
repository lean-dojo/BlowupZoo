/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import DeGregorio.Profiles.Approximation.Error
public import DeGregorio.Stability.EvolvedSpatial.ResidualPairing
public import DeGregorio.Stability.TimeDerivative.Trajectory
public import PDE.Fluid.DeGregorio.DynamicRescaling.PrincipalValue
import DeGregorio.Certificates.Residual.Normalization
import CAS.ExactTactic

/-!
# Negative endpoint-normalization rates

The exact reference rate is below `-69/100`. The canonical paper energy bounds
the perturbation of the endpoint velocity, giving a rate at most `-67/100` for
stable compact odd slices.

For classical solutions, origin normalization identifies the spectral velocity
with its principal-value representation. The same bound therefore applies to
their spatial and vorticity rates and passes to a convergent limiting rate.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Equation (4.2), the normalization `c_l = c_ω = -u(L)/L`, and Section 4.4.1, the bound
  `c̄_ω < -0.69` for the reference rate.
-/

@[expose] public section

noncomputable section

open PDE.Analysis

namespace DeGregorio.Profiles.Approximation

/-- The absolute candidate certificate and the slope-transfer error make the
exact canonical normalization strictly less than `-0.69`. -/
private theorem normalization_exactSlopes_lt_neg :
    normalization exactSlopes < (-69 / 100 : ℝ) := by
  have hcandidate := Certificates.Residual.candidateNormalization_mem.2
  change normalization GlobalReplay.candidateSlopes ≤
    (-699137110468372 / 10 ^ 15 : ℝ) at hcandidate
  have htransfer := (abs_le.mp abs_normalization_error_le).2
  have hmargin :
      (-699137110468372 / 10 ^ 15 : ℝ) + 3 * GlobalReplay.slopeError < -69 / 100 := by
    norm_num [GlobalReplay.slopeError, GlobalReplay.residualBudget, GlobalReplay.denominator]
  linarith only [hcandidate, htransfer, hmargin]

end DeGregorio.Profiles.Approximation

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio.LinearStability Profiles TimeDerivative.Coercivity

local notation "f₀" => interpolatedProfile exactSlopes

/-- The endpoint-normalized rate differs from the exact canonical rate
by at most `36 E`, using the finite canonical paper energy of the perturbation. -/
private theorem abs_actualRate_sub_normalization_le
    {g : ℝ → ℝ → ℝ} {t E : ℝ}
    (hg : ContDiff ℝ 2 (fun x ↦ g x t))
    (hgodd : Function.Odd (fun x ↦ g x t))
    (hgsupport : ∀ x, 10 ≤ x → g x t = 0)
    (hE : 0 ≤ E)
    (hspatial : WeightedEnergyIntegrable originCutoff rightCutoff f₀
      (fun x ↦ g x t - f₀ x))
    (hbackground : weightedEnergySquared originCutoff rightCutoff f₀
      (fun x ↦ g x t - f₀ x) ≤ E ^ 2) :
    |actualRate g t - Approximation.normalization exactSlopes| ≤ 36 * E := by
  have hgc := hasCompactSupport_of_odd hgodd hgsupport
  have hg1 : ContDiff ℝ 1 (fun x ↦ g x t) := hg.of_le (by norm_num)
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical hg1 hgc
  have hcompact := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hu := contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport hK hcompact
  have hrate : |-hilbertPVVelocity (fun x ↦ g x t - f₀ x) 10 / 10| ≤ 36 * E := by
    apply abs_rate_le_of_normalized_velocity (L := 10)
      (u := hilbertPVVelocity (fun x ↦ g x t - f₀ x)) (by norm_num)
      (fun x ↦ (hu.differentiable one_ne_zero x).hasDerivAt)
      (fun x _ ↦ abs_deriv_hilbertPVVelocity_sub_canonical_le
        hg1 hgodd hgsupport hE hspatial hbackground x)
      (hilbertPVVelocity_zero _)
    cas
  simpa only [actualRate_eq_add hg hgc, Approximation.normalization,
    add_sub_cancel_left] using hrate

/-- Canonical paper energy amplitude at most `1/2000` gives the negative rate required by the
physical clock, without a separate normalization assumption. -/
theorem actualRate_le_neg_of_weightedEnergySquared
    {g : ℝ → ℝ → ℝ} {t E : ℝ}
    (hg : ContDiff ℝ 2 (fun x ↦ g x t))
    (hgodd : Function.Odd (fun x ↦ g x t))
    (hgsupport : ∀ x, 10 ≤ x → g x t = 0)
    (hE : 0 ≤ E) (hEsmall : E ≤ Certificates.energyThreshold)
    (hspatial : WeightedEnergyIntegrable originCutoff rightCutoff f₀
      (fun x ↦ g x t - f₀ x))
    (hbackground : weightedEnergySquared originCutoff rightCutoff f₀
      (fun x ↦ g x t - f₀ x) ≤ E ^ 2) :
    actualRate g t ≤ -67 / 100 := by
  have hrate := (abs_le.mp (abs_actualRate_sub_normalization_le
    hg hgodd hgsupport hE hspatial hbackground)).2
  have hreference := Approximation.normalization_exactSlopes_lt_neg
  norm_num [Certificates.energyThreshold] at hEsmall
  linarith only [hrate, hreference, hEsmall]

end DeGregorio.Stability.EvolvedSpatial

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio

open DeGregorio DeGregorio.Stability
open DeGregorio.Stability.TimeDerivative EvolvedSpatial

/-- A stable canonical slice gives the same negative rate for a classical
solution as for its principal-value formulation. -/
private theorem IsClassicalRescaledSolutionOn.normalizedRate_le_neg
    {fields : Fields} {cl cw : ℝ → ℝ} {times : Set ℝ}
    (hsol : IsClassicalRescaledSolutionOn 1 fields cl cw times)
    {t : ℝ} (ht : t ∈ times)
    (hnormalized : fields.velocity 0 t = 0)
    (hcl : cl t = -fields.velocity 10 t / 10)
    (slice : SpatialSlice fields.vorticity t) :
    cl t ≤ -67 / 100 := by
  have hvelocity := hsol.velocity_eq_hilbertPVVelocity ht
    (slice.regular.of_le (by norm_num)) slice.hasCompactSupport hnormalized
  have hrate : cl t = actualRate fields.vorticity t := by
    rw [hcl, actualRate, actualFields]
    exact congrArg (fun u : ℝ → ℝ ↦ -u 10 / 10) hvelocity
  rw [hrate]
  exact actualRate_le_neg_of_weightedEnergySquared slice.regular slice.odd slice.support
    (by norm_num [Certificates.energyThreshold]) le_rfl
    slice.spatial_energy slice.energy_bound

/-- Equal endpoint normalization rates give the same certified negative bound
for the vorticity rate that drives the physical clock. -/
theorem IsClassicalRescaledSolutionOn.normalizedVorticityRate_le_neg
    {fields : Fields} {cl cw : ℝ → ℝ} {times : Set ℝ}
    (hsol : IsClassicalRescaledSolutionOn 1 fields cl cw times)
    {t : ℝ} (ht : t ∈ times)
    (hnormalized : fields.velocity 0 t = 0)
    (hcl : cl t = -fields.velocity 10 t / 10) (hcw : cw t = cl t)
    (slice : SpatialSlice fields.vorticity t) :
    cw t ≤ -67 / 100 := by
  rw [hcw]
  exact hsol.normalizedRate_le_neg ht hnormalized hcl slice

/-- A convergent endpoint-normalized rate retains the certified negative
margin. Stability is needed only eventually along the sampling filter. -/
theorem IsClassicalRescaledSolutionOn.limitRate_le_neg
    {fields : Fields} {cl cw : ℝ → ℝ} {times : Set ℝ}
    (hsol : IsClassicalRescaledSolutionOn 1 fields cl cw times)
    {ι : Type*} {l : Filter ι} [l.NeBot] {τ : ι → ℝ} {c : ℝ}
    (hτ : ∀ᶠ n in l, τ n ∈ times)
    (hnormalized : ∀ᶠ n in l, fields.velocity 0 (τ n) = 0)
    (hcl : ∀ᶠ n in l, cl (τ n) = -fields.velocity 10 (τ n) / 10)
    (slice : ∀ᶠ n in l, SpatialSlice fields.vorticity (τ n))
    (hlimit : Tendsto (cl ∘ τ) l (𝓝 c)) :
    c ≤ -67 / 100 := by
  apply le_of_tendsto hlimit
  filter_upwards [hτ, hnormalized, hcl, slice] with n ht hn hc hs
  exact hsol.normalizedRate_le_neg ht hn hc hs

end DeGregorio
