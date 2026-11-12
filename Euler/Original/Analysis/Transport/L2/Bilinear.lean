/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Embedding.StrongSmoothJet

public import Euler.Original.Analysis.Sobolev.Transport.Commutator
public import Euler.Analysis.Sobolev.Transport.Metric

/-!
# Transport as a bounded bilinear map into `L²`

The transport `(u, e) ↦ ∑ᵢ Lᵢ(u) ∂ᵢ e` as a bounded bilinear map `H^q × H¹ → L²` on the lifted
cylinder, for `q ≥ 3`. With the lifted velocity coefficients it is the operator of the metric
transport cancellation, and almost everywhere it agrees with the classical transport of smooth
representatives.

## Main definitions

* `Euler.TransportL2Bilinear.transportL2Bilinear`: the bilinear map `H^q × H¹ → L²`.

## Main results

* `Euler.TransportL2Bilinear.transportL2Bilinear_eq_metric`: agreement with
  `transportOperator`.
* `Euler.TransportL2Bilinear.transportL2Bilinear_ae`: agreement with `transportField`
  almost everywhere.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TransportL2Bilinear

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.MetricTransport Euler.TransportDerivatives Euler.SobolevL2Product Euler.SobolevTransport
  Euler.FunctionalVelocity Euler.H6Nonlinear Euler.SobolevMetricTransport
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The transport `(u, e) ↦ ∑ᵢ Lᵢ(u) ∂ᵢ e` of an `H¹` field by an `H^q` velocity, in `L²`. -/
@[expose] def transportL2Bilinear {q : ℕ} (hq : 3 ≤ q) (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) :
    SobolevSpace period q →L[ℝ] SobolevSpace period 1 →L[ℝ] LiftL2 period :=
  ∑ i : Fin 4, (scalarProductBilinear period hq (L i)).bilinearComp
    (ContinuousLinearMap.id ℝ (SobolevSpace period q))
        ((valueOperator period 0).comp (derivativeOperator period 0 i))

/-- Transport is the sum of its four scalar-times-derivative `L²` products. -/
private theorem transportL2Bilinear_apply {q : ℕ} (hq : 3 ≤ q) (L : Fin 4 → ℝ^3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) (e : SobolevSpace period 1) :
    transportL2Bilinear period hq L u e = ∑ i : Fin 4,
      scalarProduct period hq (L i) u (value period (derivativeOperator period 0 i e)) := by rfl

/-- With the lifted velocity coefficients, this is the operator `transportOperator` of the
metric transport cancellation. -/
theorem transportL2Bilinear_eq_metric {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : ℝ^3)
    (u : SobolevSpace period q) (e : SobolevSpace period 1) :
    transportL2Bilinear period hq (velocityComponents κ m) u e =
      transportOperator period hq κ m u e := by rfl

/-- The bilinear `L²` transport agrees almost everywhere with the classical transport of smooth
representatives. -/
theorem transportL2Bilinear_ae {q : ℕ} (hq : 3 ≤ q) (L : Fin 4 → ℝ^3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) (e : SobolevSpace period 1) (f g : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (he : (value period e : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (transportL2Bilinear period hq L u e : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      transportField period 3 (velocityMap L ∘ f) g := by
  rw [transportL2Bilinear_apply]
  have hi (i : Fin 4) :
      (scalarProduct period hq (L i) u (value period (derivativeOperator period 0 i e)) :
          LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
        (fun x ↦ L i (f x) • fieldDerivative period (standardDirection i) g x) := by
    have hd := Euler.StrongSmoothJet.translation_derivative_ae period (standardDirection i)
      (value period e) (value period (derivativeOperator period 0 i e)) g he hg
      (derivativeOperator_hasDerivAt period i e)
    filter_upwards [scalarProduct_ae period hq (L i) u
          (value period (derivativeOperator period 0 i e)), hu, hd]
      with x hx hux hdx
    exact hx.trans (by rw [hux,hdx])
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 4 ↦
    scalarProduct period hq (L i) u (value period (derivativeOperator period 0 i e))),
        ae_all_iff.mpr hi]
    with x hx hall
  simp only [Finset.sum_apply] at hx
  change _ = ∑ i : Fin 4, L i (f x) • fieldDerivative period (standardDirection i) g x
  exact hx.trans (Finset.sum_congr rfl (fun i _ ↦ hall i))

end Euler.TransportL2Bilinear
