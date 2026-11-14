/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Continuation.GradientControl

/-!
# Vorticity norms and their time integrals

The second criterion of Theorem 1.1 concerns `∫₀^T ‖curl u(t)‖_∞ dt`. The vorticity `ω = curl u` of
a smooth `L²` field, its supremum norm, the continuous path `t ↦ ‖ω(t)‖_∞` along an Euler evolution
and its time integral are the quantities of the vorticity continuation argument in §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3 and Theorem 1.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerMeanSobolevBoundedField EulerMeanBoundary EulerMeanCutoffCurl Euler.VolterraConvolution
  Euler.ContinuousTimeIntegral
open scoped ContDiff Topology

/-- The vorticity `curl A` of a smooth `L²` velocity field. -/
def vorticityField (A : SmoothL2Field ℝ^3) : SmoothL2Field ℝ^3 :=
  mapField Core.SpatialCurl.curlLinear A.derivative

/-- The vorticity field is the pointwise curl. -/
theorem vorticityField_apply (A : SmoothL2Field ℝ^3) (x : ℝ^3) :
    (vorticityField A).field x = vectorCurl A.field x :=
  (vectorCurl_eq_matrix A.field x (A.smooth.differentiable (by simp) x)).symm

/-- The vorticity jets depend continuously on the parameter when the velocity jets do. -/
private theorem vorticityField_continuous {K : Type*} [TopologicalSpace K]
    (A : K → SmoothL2Field ℝ^3) (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (vorticityField (A t)).jetLp n) :=
  continuous_jetLp_mapField Core.SpatialCurl.curlLinear (fun t ↦ (A t).derivative)
    (continuous_jetLp_derivative A hA) n

/-- The supremum norm `‖curl A‖_∞`. -/
@[expose] def vorticityNorm (A : SmoothL2Field ℝ^3) : ℝ := ‖finiteField (vorticityField A)‖

/-- The vorticity norm is nonnegative. -/
theorem vorticityNorm_nonneg (A : SmoothL2Field ℝ^3) : 0 ≤ vorticityNorm A := norm_nonneg _

/-- The vorticity norm is at most `K` exactly when the pointwise curl is. -/
private theorem vorticityNorm_le_iff (A : SmoothL2Field ℝ^3) (K : ℝ) :
    vorticityNorm A ≤ K ↔ ∀ x, ‖vectorCurl A.field x‖ ≤ K := by
  unfold vorticityNorm
  rw [BoundedContinuousFunction.norm_le_of_nonempty]
  simp only [finiteField_apply, vorticityField_apply]

/-- The vorticity norm depends continuously on the parameter when the velocity jets do. -/
private theorem vorticityNorm_continuous {K : Type*} [TopologicalSpace K]
    (A : K → SmoothL2Field ℝ^3) (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) :
    Continuous (fun t ↦ vorticityNorm (A t)) :=
  (continuous_finiteField (fun t ↦ vorticityField (A t)) (vorticityField_continuous A hA)).norm

namespace Evolution

variable {T : ℝ} {hT : 0 ≤ T} (U : Evolution T hT)

/-- The continuous path `t ↦ ‖ω(t)‖_∞` of an Euler evolution. -/
@[expose] def vorticityNormPath : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ vorticityNorm (U.velocity t), by
    exact vorticityNorm_continuous U.velocity U.velocity_continuous⟩

/-- The vorticity norm path is nonnegative. -/
theorem vorticityNormPath_nonneg (t : Icc (0 : ℝ) T) : 0 ≤ U.vorticityNormPath t :=
  vorticityNorm_nonneg _

/-- The vorticity norm path is at most `K` exactly when the pointwise curl is. -/
private theorem vorticityNormPath_le_iff (t : Icc (0 : ℝ) T) (K : ℝ) :
    U.vorticityNormPath t ≤ K ↔ ∀ x, ‖vectorCurl (U.velocity t).field x‖ ≤ K :=
  vorticityNorm_le_iff _ K

/-- The pointwise curl is bounded by the vorticity norm path. -/
theorem pointwise_vorticity_le (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ‖vectorCurl (U.velocity t).field x‖ ≤ U.vorticityNormPath t :=
  (U.vorticityNormPath_le_iff t _).mp le_rfl x

/-- The vorticity integral `∫₀ᵗ ‖ω(s)‖_∞ ds`. -/
@[expose] def vorticityIntegral (t : Icc (0 : ℝ) T) : ℝ := realIntegral T hT U.vorticityNormPath t

/-- The vorticity integral is monotone in time. -/
theorem vorticityIntegral_mono (s t : Icc (0 : ℝ) T) (hst : (s : ℝ) ≤ t) :
    U.vorticityIntegral s ≤ U.vorticityIntegral t :=
  intervalIntegral.integral_mono_interval le_rfl s.property.1 hst
    (Eventually.of_forall (fun r ↦ U.vorticityNormPath_nonneg (projIcc 0 T hT r)))
    ((extendPath_continuous T hT U.vorticityNormPath).intervalIntegrable 0 t)

/-- A uniform vorticity bound `K` gives `∫₀ᵗ ‖ω‖_∞ ≤ K t`. -/
theorem vorticityIntegral_le_const (K : ℝ)
    (hK : ∀ t x, ‖vectorCurl (U.velocity t).field x‖ ≤ K) (t : Icc (0 : ℝ) T) :
    U.vorticityIntegral t ≤ K * (t : ℝ) := by
  have hc := extendPath_continuous T hT U.vorticityNormPath
  calc
    _ ≤ ∫ _r in (0 : ℝ)..(t : ℝ), K :=
      intervalIntegral.integral_mono_on t.property.1 (hc.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) (fun r _ ↦
          (U.vorticityNormPath_le_iff (projIcc 0 T hT r) K).mpr (hK _))
    _ = _ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

end Evolution
end EulerOrdinarySobolev
