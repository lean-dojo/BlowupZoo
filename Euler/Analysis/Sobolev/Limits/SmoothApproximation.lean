/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Heat.Semigroup
public import Euler.Analysis.Cylinder.Sobolev.Density
public import Euler.Analysis.Sobolev.Compatibility.Restriction

/-!
# Smooth approximation in cylinder Sobolev spaces

Some identities for Sobolev fields are proved first for smooth fields, using these approximations:
heat smoothing at a variance tending to zero, iterated three times so that the approximation has
three extra strong derivatives, followed by mollification to obtain a `C^∞` representative. At the
original order the approximations have norm at most that of the field and converge to it.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSobolevSpace

open MeasureTheory Euler.LiftedGradientSpace Euler.MetricTransport Euler.CylinderMollifier
  Euler.MollifierRepresentative Euler.SobolevHeat Euler.GaussianCylinderHeat
  Euler.NoncompactTransport
open scoped Topology ContDiff NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Iterating heat smoothing gains any prescribed number of derivatives. -/
@[expose] def heatGainIterate (q r : ℕ) (v : ℝ≥0) (hv : 0 < v) :
    SobolevSpace period q →L[ℝ] SobolevSpace period (q+r) :=
  Nat.rec (motive := fun j ↦ SobolevSpace period q →L[ℝ] SobolevSpace period (q+j))
    (ContinuousLinearMap.id ℝ (SobolevSpace period q))
    (fun j G ↦ (heatGain period (q+j) v hv).comp G) r

/-- The gained derivatives correspond to heat evolution with the accumulated variance. -/
theorem heatGainIterate_value {q : ℕ} (r : ℕ) (v : ℝ≥0) (hv : 0 < v)
    (u : SobolevSpace period q) :
    value period (heatGainIterate period q r v hv u) =
      cylinderHeat period (r • v) (value period u) := by
  induction r with
  | zero =>
    change value period u = cylinderHeat period ((0 : ℕ) • v) (value period u)
    rw [zero_nsmul, cylinderHeat_zero]
  | succ r ih =>
    change value period (heatGain period (q+r) v hv (heatGainIterate period q r v hv u)) =
      cylinderHeat period ((r+1) • v) (value period u)
    rw [heatGain_value, ih, cylinderHeat_semigroup]
    simp only [add_nsmul, one_nsmul, add_comm]

/-- Restricting to the original order recovers the contractive heat operator. -/
theorem restrict_heatGainIterate {q : ℕ} (r : ℕ) (v : ℝ≥0) (hv : 0 < v)
    (u : SobolevSpace period q) :
    restrictOperator period (by omega : q ≤ q+r) (heatGainIterate period q r v hv u) =
      heatOperator period q (r • v) u := by
  apply value_injective period
  rw [value_restrictOperator, heatGainIterate_value, heatOperator_value]

/-- A positive Gaussian scale tending to zero. -/
def smoothingVariance (n : ℕ) : ℝ≥0 := (cutoffScale n).toNNReal

/-- The smoothing variance is positive. -/
theorem smoothingVariance_pos (n : ℕ) : 0 < smoothingVariance n :=
    Real.toNNReal_pos.mpr (cutoffScale_pos n)

/-- The smoothing variance tends to zero. -/
theorem smoothingVariance_tendsto : Filter.Tendsto smoothingVariance Filter.atTop (𝓝 0) := by
  change Filter.Tendsto (fun n ↦ (cutoffScale n).toNNReal) Filter.atTop (𝓝 (0 : ℝ≥0))
  have h := continuous_real_toNNReal.continuousAt.tendsto.comp cutoffScale_tendsto
  simpa only [Real.toNNReal_zero, Function.comp_def, smoothingVariance] using h

/-- An approximation having three extra strong derivatives and a `C^∞` representative. -/
@[expose] def smoothApprox (q n : ℕ) : SobolevSpace period q →L[ℝ] SobolevSpace period (q+3) :=
  (sobolevMollifier period (q+3) n).comp
    (heatGainIterate period q 3 (smoothingVariance n) (smoothingVariance_pos n))

/-- Exact description of the approximation in its original Sobolev topology. -/
theorem restrict_smoothApprox {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u) =
      sobolevMollifier period q n (heatOperator period q
        (smoothingVariance n+(smoothingVariance n+smoothingVariance n)) u) := by
  apply value_injective period
  change mollify period n (value period
    (heatGainIterate period q 3 (smoothingVariance n) (smoothingVariance_pos n) u)) = _
  rw [heatGainIterate_value]
  have hv : (3 : ℕ) • smoothingVariance n =
      smoothingVariance n+(smoothingVariance n+smoothingVariance n) := by ring
  rw [hv]
  rfl

/-- The approximations are contractive at the original Sobolev order. -/
theorem smoothApprox_bound {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    ‖restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u)‖ ≤ ‖u‖ := by
  rw [restrict_smoothApprox]
  exact (sobolevMollifier_bound period n _).trans (heatOperator_bound period _ u)

/-- For an operator `M` with `‖M z‖ ≤ ‖z‖`, `dist(M H, u) ≤ dist(H, u) + dist(M u, u)`. -/
private theorem contractive_comp_dist {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] X) (hM : ∀ z, ‖M z‖ ≤ ‖z‖) (H u : X) :
    dist (M H) u ≤ dist H u + dist (M u) u := by
  have hd : dist (M H) (M u) ≤ dist H u := by
    simpa only [map_sub, ← dist_eq_norm] using hM (H-u)
  exact (dist_triangle (M H) (M u) u).trans (add_le_add hd (le_refl (dist (M u) u)))

/-- The distance from the approximation to the field splits into a heat part and a
mollification part. -/
private theorem smoothApprox_dist {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    dist (restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u)) u ≤
      dist
        (heatOperator period q (smoothingVariance n + (smoothingVariance n + smoothingVariance n))
          u) u +
        dist (sobolevMollifier period q n u) u := by
  rw [restrict_smoothApprox]
  exact contractive_comp_dist (sobolevMollifier period q n) (sobolevMollifier_bound period n)
    (heatOperator period q (smoothingVariance n+(smoothingVariance n+smoothingVariance n)) u) u

/-- The smooth high-regularity approximations converge in the complete original Sobolev norm. -/
theorem smoothApprox_tendsto {q : ℕ} (u : SobolevSpace period q) :
    Filter.Tendsto
      (fun n ↦ restrictOperator period (by omega : q ≤ q + 3) (smoothApprox period q n u))
      Filter.atTop (𝓝 u) := by
  have hv : Filter.Tendsto (fun n ↦ smoothingVariance n+(smoothingVariance n+smoothingVariance n))
      Filter.atTop (𝓝 0) := by
    simpa only [add_zero] using smoothingVariance_tendsto.add
        (smoothingVariance_tendsto.add smoothingVariance_tendsto)
  have hh := (heatOperator_continuous period u).continuousAt.tendsto.comp hv
  rw [heatOperator_zero] at hh
  have hm := sobolevMollifier_tendsto period u
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ smoothApprox_dist period n u)
  have hc : Filter.Tendsto (fun _n : ℕ ↦ u) Filter.atTop (𝓝 u) := tendsto_const_nhds
  have hh' : Filter.Tendsto (fun n ↦ dist (heatOperator period q
      (smoothingVariance n+(smoothingVariance n+smoothingVariance n)) u) u) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_apply, dist_self] using hh.dist hc
  have hm' : Filter.Tendsto (fun n ↦ dist (sobolevMollifier period q n u) u) Filter.atTop (𝓝 0) :=
      by
    simpa only [dist_self] using hm.dist hc
  simpa only [add_zero] using hh'.add hm'

/-- Each high-regularity approximation has a smooth cylinder representative. -/
theorem smoothApprox_representative {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    ∃ f : LiftDomain period → ℝ^3,
      (value period (smoothApprox period q n u) : LiftDomain period → ℝ^3)
        =ᵐ[liftMeasure period] f ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period f x) := by
  let U := heatGainIterate period q 3 (smoothingVariance n) (smoothingVariance_pos n) u
  exact ⟨smoothMollifier period n (value period U), sobolevMollifier_representative period n U,
    smoothMollifier_smooth period n (value period U)⟩

end Euler.CylinderSobolevSpace
