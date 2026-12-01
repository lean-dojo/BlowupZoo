/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Phi
public import PDE.Analysis.Complex.Definitions

/-!
# The whole-space source operator is continuous in time

For every `A` in `L²` on `ℝ³`, the map `τ ↦ Freq.heatDivFree τ A` into `Freq.X` is continuous on
`(0, ∞)`. This is `Breakdown.Periodic.heatDivFree_continuousOn`, under the hypothesis
`Freq.FieldOpRealized`: the operator applies the multiplier `2π|ξ| e^(-4π²τ|ξ|²)` to the Fourier
transform of `A` and then a fixed bounded projection, so dominated convergence gives the continuity.
`NavierStokes.Unforced.Torus.Main` passes it to `Breakdown.Periodic.r3ChainEq` and
`Breakdown.Periodic.operatorNormBounds`, and `NavierStokes.Unforced.Cert.GradInvSpec` uses
`Breakdown.Periodic.HeatDivFreeCont.Internal.phiOp_continuousOn`.

## Motivation

The convolution operators of the linearized problem on `ℝ³` need the map
`τ ↦ Freq.heatDivFree τ A` to be continuous on `(0, ∞)` for every `A` in `L²`. This module
proves it. In the torus chain (question `unforced`) it serves the factorization through shell
data and the operator bounds. The multiplier operator `phiOp` of this module is also used in
the certificate chain, by `NavierStokes.Unforced.Cert.GradInvSpec`.

## The idea

`heatDivFree τ A` is a fixed bounded projection applied to the multiplier
`m_τ(ξ) = 2π|ξ| e^(-4π²τ|ξ|²)` acting on the Fourier transform of `A`. For `g` in `L²`,
`‖(m_τ - m_{τ₀}) g‖² = ∫ (m_τ(ξ) - m_{τ₀}(ξ))² |g(ξ)|² dξ`. The integrand tends to zero
pointwise as `τ → τ₀` and is dominated by `(6/τ₀) |g|²` for `τ > τ₀/2`, because
`m_τ² ≤ 1/τ`. Dominated convergence gives the continuity at every `τ₀ > 0`.

## Main results

* **all** `Breakdown.Periodic.heatDivFree_continuousOn`: for every `A` in `L²` the map
  `τ ↦ heatDivFree τ A` into `Freq.X` is continuous on `(0, ∞)`. Hypothesis:
  `Freq.FieldOpRealized`.
* **definition** `Breakdown.Periodic.HeatDivFreeCont.Internal.phiOp`: the multiplier operator
  of `phiFactor τ` on `L²(ℝ³; ℂ³)`.
* **general lemma** `Breakdown.Periodic.HeatDivFreeCont.Internal.phiOp_continuousOn`: for every `g`
  in `L²` the map `τ ↦ phiOp τ g` is continuous on `(0, ∞)`.
* **general lemma** `Breakdown.Periodic.HeatDivFreeCont.Internal.phiOp_ae`: for `τ > 0` the operator
  `phiOp τ` multiplies by `phiFactor τ ξ` almost everywhere.
* **general lemma** `Breakdown.Periodic.HeatDivFreeCont.Internal.sub_sq_phiFactor_le`: for
  `τ > τ₀/2 > 0`, `(phiFactor τ ξ - phiFactor τ₀ ξ)² ≤ 6/τ₀`.
* **general lemma** `Breakdown.Periodic.HeatDivFreeCont.Internal.continuous_phiFactor_time`: for
  fixed `ξ` the multiplier is continuous in `τ`.

## Relations

The proof uses the bounds of the multiplier in `NavierStokes.Unforced.FreqTr.Phi`.
`NavierStokes.Unforced.Torus.Main` passes the result to `Breakdown.Periodic.r3ChainEq` and
`Breakdown.Periodic.operatorNormBounds`. The module
`NavierStokes.Unforced.Torus.CompareHeatDivFree` proves the same continuity from the semigroup
law, as `Breakdown.Periodic.heatDivFreeContinuous`.

## What stays open

Nothing inside the module: the continuity holds for every `A`, given the property
`Freq.FieldOpRealized` of the whole-space realization.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace HeatDivFreeCont.Internal

open Breakdown.Freq Breakdown.Freq.Internal.Phi

/-- The multiplier operator of `phiFactor τ` on `L²(ℝ³; ℂ³)`. -/
def phiOp (τ : ℝ) : L2C →L[ℝ] L2C :=
  fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef)

/-- For fixed `ξ` the multiplier `phiFactor τ ξ` is continuous in `τ`. -/
theorem continuous_phiFactor_time (ξ : Space) : Continuous (fun τ => phiFactor τ ξ) := by
  unfold phiFactor
  fun_prop

/-- If `FieldOpRealized` holds, then for `τ > 0` and `g` in `L²` the function `phiOp τ g` equals
`ξ ↦ phiFactor τ ξ • g ξ` almost everywhere. -/
theorem phiOp_ae (h : FieldOpRealized) {τ : ℝ} (hτ : 0 < τ) (g : L2C) :
    (phiOp τ g : Space → Coef) =ᵐ[volume] fun ξ => phiFactor τ ξ • (g : Space → Coef) ξ :=
  Freq.scalar_ae h (Freq.continuous_phiFactor τ) (phiFactor_le hτ) g

/-- For `τ > τ₀/2 > 0`, `(phiFactor τ ξ - phiFactor τ₀ ξ)² ≤ 6/τ₀`. -/
theorem sub_sq_phiFactor_le {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : τ₀ / 2 < τ) (ξ : Space) :
    (phiFactor τ ξ - phiFactor τ₀ ξ) ^ 2 ≤ 6 / τ₀ := by
  have hpos : 0 < τ := by linarith
  have h1 : phiFactor τ ξ ^ 2 ≤ τ⁻¹ := phiFactor_sq_le hpos ξ
  have h2 : phiFactor τ₀ ξ ^ 2 ≤ τ₀⁻¹ := phiFactor_sq_le hτ₀ ξ
  have h3 : τ⁻¹ ≤ 2 / τ₀ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hpos hτ₀]
    linarith
  have h4 : τ₀⁻¹ = 1 / τ₀ := inv_eq_one_div τ₀
  have h5 : 6 / τ₀ = 2 * (2 / τ₀) + 2 * (1 / τ₀) := by ring
  rw [h5]
  nlinarith [sq_nonneg (phiFactor τ ξ + phiFactor τ₀ ξ)]

/-- If `FieldOpRealized` holds, then for every `g` in `L²` the map `τ ↦ phiOp τ g` is continuous on
`(0, ∞)`. -/
theorem phiOp_continuousOn (h : FieldOpRealized) (g : L2C) :
    ContinuousOn (fun τ => phiOp τ g) (Ioi 0) := by
  intro τ₀ hτ₀
  have hτ₀' : (0 : ℝ) < τ₀ := hτ₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have heq : ∀ τ, 0 < τ → ‖phiOp τ g - phiOp τ₀ g‖ ^ 2 =
      ∫ ξ, (phiFactor τ ξ - phiFactor τ₀ ξ) ^ 2 * ‖(g : Space → Coef) ξ‖ ^ 2 := by
    intro τ hτ
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (phiOp τ g) (phiOp τ₀ g), phiOp_ae h hτ g, phiOp_ae h hτ₀' g]
      with ξ hs ha hb
    rw [hs, Pi.sub_apply, ha, hb, ← sub_smul, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have hint : Integrable (fun ξ => ‖(g : Space → Coef) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hev : ∀ᶠ τ in 𝓝[Ioi 0] τ₀, τ₀ / 2 < τ :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
  have hlim : Tendsto (fun τ => ∫ ξ, (phiFactor τ ξ - phiFactor τ₀ ξ) ^ 2 *
      ‖(g : Space → Coef) ξ‖ ^ 2) (𝓝[Ioi 0] τ₀)
      (𝓝 (∫ ξ, (phiFactor τ₀ ξ - phiFactor τ₀ ξ) ^ 2 * ‖(g : Space → Coef) ξ‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => 6 / τ₀ * ‖(g : Space → Coef) ξ‖ ^ 2) ?_ ?_ (hint.const_mul _) ?_
    · refine Eventually.of_forall fun τ => ?_
      exact ((((Freq.continuous_phiFactor τ).sub (Freq.continuous_phiFactor τ₀)).pow 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable g).norm.pow 2))
    · filter_upwards [hev] with τ hτ
      refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (sub_sq_phiFactor_le hτ₀' hτ ξ) (by positivity)
    · refine Eventually.of_forall fun ξ => ?_
      have hc : Continuous (fun τ => (phiFactor τ ξ - phiFactor τ₀ ξ) ^ 2 *
          ‖(g : Space → Coef) ξ‖ ^ 2) :=
        (((continuous_phiFactor_time ξ).sub continuous_const).pow 2).mul continuous_const
      exact (hc.tendsto τ₀).mono_left nhdsWithin_le_nhds
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    integral_zero] at hlim
  have hsq : Tendsto (fun τ => ‖phiOp τ g - phiOp τ₀ g‖ ^ 2) (𝓝[Ioi 0] τ₀) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (heq τ hτ).symm
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

end HeatDivFreeCont.Internal

open HeatDivFreeCont.Internal in
/-- If `Freq.FieldOpRealized` holds, then for every `A` in `L²` the map `τ ↦ Freq.heatDivFree τ A`
into `Freq.X` is continuous on `(0, ∞)`. -/
theorem heatDivFree_continuousOn (h : Freq.FieldOpRealized) :
    ∀ A : Freq.L2R, ContinuousOn (fun τ => Freq.heatDivFree τ A) (Ioi 0) := by
  intro A
  exact Freq.projX.continuous.comp_continuousOn
    (phiOp_continuousOn h (Freq.freqTrR (Freq.complexify A)))

end Breakdown.Periodic
