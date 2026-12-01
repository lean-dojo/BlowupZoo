/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Transport.L2.Base
public import Euler.Original.Analysis.Transport.L2.Bilinear
import Euler.Analysis.Smooth.InequalityTransfer

/-!
# The base transport commutator

The energy estimate in §3.6 needs the commutator `[∂^w, b · ∇] e` of a derivative word `w` of length
at most `6` with transport. On `H⁷` fields it is an `L²` field that agrees with the classical
commutator on smooth representatives, and `baseCommutator_bound` gives
`‖[∂^w, b · ∇] e‖_{L²} ≤ C ‖b‖_{H⁶} ‖e‖_{H⁶}`, first for smooth fields from the mixed-product
estimates, then for all `H⁷` fields by approximation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevBaseCommutator

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.MetricTransport Euler.SobolevL2Product Euler.SobolevTransport Euler.FunctionalVelocity
  Euler.SobolevTransportCommutator Euler.SobolevWordLevel Euler.TransportL2Bilinear
  Euler.BaseTransportL2 Euler.SmoothInequalityTransfer Euler.ExternalTransportCommutator
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The base derivative commutator, evaluated in L² on its H⁷ domain. -/
@[expose] def baseCommutator (r : ℕ) (hr : r ≤ 6) (w : Fin r → Fin 4)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    SobolevSpace period 7 →L[ℝ] SobolevSpace period 7 →L[ℝ] LiftL2 period :=
  ((ContinuousLinearMap.compL ℝ (SobolevSpace period 7) (SobolevSpace period 6) (LiftL2 period)
    ((valueOperator period 0).comp (wordAtLevel period 0 r w (by omega : r+0 ≤ 6)))).comp
      (transportBilinear period (by norm_num : 6 ≤ 6) L hL)) -
  (transportL2Bilinear period (by norm_num : 3 ≤ 7) L).bilinearComp
    (ContinuousLinearMap.id ℝ (SobolevSpace period 7))
        (wordAtLevel period 1 r w (by omega : r + 1 ≤ 7))

/-- The operands of the finite-Sobolev base commutator. -/
theorem baseCommutator_apply (r : ℕ) (hr : r ≤ 6) (w : Fin r → Fin 4)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period 7) :
    baseCommutator period r hr w L hL u v =
      value period
        (wordAtLevel period 0 r w (by omega : r + 0 ≤ 6)
          (transportBilinear period (by norm_num : 6 ≤ 6) L hL u v)) -
        transportL2Bilinear period (by norm_num : 3 ≤ 7) L u
          (wordAtLevel period 1 r w (by omega : r + 1 ≤ 7) v) := by rfl

/-- Its L² representative is the classical base derivative commutator. -/
private theorem baseCommutator_ae (r : ℕ) (hr : r ≤ 6) (w : Fin r → Fin 4)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period 7) (f g : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (baseCommutator period r hr w L hL u v : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      transportCommutator period w (velocityMap L ∘ f) g := by
  have hw := wordAtLevel_ae period 1 r w (by omega : r+1 ≤ 7) v g hv hg
  have hsecond := transportL2Bilinear_ae period (by norm_num : 3 ≤ 7) L u
    (wordAtLevel period 1 r w (by omega) v) f (iteratedFieldDerivative period w g) hu hw
    (iteratedFieldDerivative_smooth period w g hg)
  rw [baseCommutator_apply]
  exact transportCommutator_ae_of_terms period 0 r w (by omega)
    (transportBilinear period (by norm_num : 6 ≤ 6) L hL u v) _ (velocityMap L ∘ f) g
    (Euler.VectorCylinder.postcomp_smooth period (velocityMap L) f hf) hg
    (transport_ae_velocityMap period (by norm_num : 6 ≤ 6) L hL u v f g hu hv hg) hsecond

/-- On smooth representatives, the base commutator has the H⁶-only norm bound. -/
private theorem baseCommutator_smooth_bound (r : ℕ) (hr : r ≤ 6) (w : Fin r → Fin 4)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period 7) (f g : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ a : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period a f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ a : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period a g) 2 (liftMeasure period)) :
    ‖baseCommutator period r hr w L hL u v‖ ≤ baseTransportConstant period *
      sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) u) *
        sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) v) := by
  have heq : ‖baseCommutator period r hr w L hL u v‖ =
      (eLpNorm (transportCommutator period w (velocityMap L ∘ f) g) 2
            (liftMeasure period)).toReal := by
    simpa only [Lp.norm_def] using congrArg ENNReal.toReal
      (eLpNorm_congr_ae (p := (2 : ℝ≥0∞))
            (baseCommutator_ae period r hr w L hL u v f g hu hv hf hg))
  have h := (transport_base_L2 period hr w L hL f g hf hg hfL hgL).2
  rw [heq]
  conv_rhs =>
      rw [sumNorm_eq_classical period (restrictOperator period (by norm_num : 6 ≤ 7) u) f hu hf,
    sumNorm_eq_classical period (restrictOperator period (by norm_num : 6 ≤ 7) v) g hv hg]
  exact h

/-- The finite-Sobolev base commutator satisfies the same `H⁶`-only estimate, with no
smoothness hypothesis. -/
theorem baseCommutator_bound (r : ℕ) (hr : r ≤ 6) (w : Fin r → Fin 4)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period 7) :
    ‖baseCommutator period r hr w L hL u v‖ ≤ baseTransportConstant period *
      sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) u) *
        sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) v) := by
  have hS : Continuous
      (fun u : SobolevSpace period 7 ↦
        sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) u)) :=
    (continuous_sumNorm period 6).comp (restrictOperator period (by norm_num : 6 ≤ 7)).continuous
  exact binary_le_of_smooth period
    (fun p ↦ ‖baseCommutator period r hr w L hL p.1 p.2‖)
    (fun p ↦ baseTransportConstant period *
          sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) p.1) *
      sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) p.2))
    (baseCommutator period r hr w L hL).continuous₂.norm
    (((hS.comp continuous_fst).const_mul (baseTransportConstant period)).mul
          (hS.comp continuous_snd))
    (fun a b f g ha hb hf hg hfL hgL ↦
          baseCommutator_smooth_bound period r hr w L hL a b f g ha hb hf hg hfL hgL) u v

end Euler.SobolevBaseCommutator
