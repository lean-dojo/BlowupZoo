/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Embedding.StrongSmoothJet

import Mathlib.Analysis.Fourier.Notation
public import Euler.Analysis.Sobolev.Products.Basic

/-!
# Nonlinear transport on cylinder Sobolev spaces

The transport term `b · ∇_{y,θ} e` of (3.51) in §3.6 loses one derivative. It is a bounded bilinear
map `H^q × H^{q+1} → H^q`, the sum over the four cylinder coordinates of the Sobolev product of a
velocity component with a coordinate derivative. On smooth representatives it is the classical
differential operator.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevTransport

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolev Euler.CylinderSobolevSpace
  Euler.SobolevL2Product Euler.MetricTransport Euler.TransportDerivatives
open scoped Topology ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The transport bilinear map, with one coordinate derivative on its second input. -/
@[expose] def transportBilinear {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q :=
  ∑ i : Fin 4, (productHqBilinear period hq (L i) (hL i)).bilinearComp
    (truncateOperator period q) (derivativeOperator period q i)

/-- Transport is the finite sum of the Sobolev products and strong coordinate derivatives. -/
theorem transportBilinear_apply {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (q + 1)) :
    transportBilinear period hq L hL u v = ∑ i : Fin 4,
      productHq period hq (L i) (hL i) (truncateOperator period q u)
        (derivativeOperator period q i v) := by rfl

/-- Transport is bounded by the `H^q` norm of the transporting field and the `H^{q+1}` norm of the
transported one: `‖b(u) · ∇v‖_{H^q} ≤ 4 C_q ‖u‖_{H^q} ‖v‖_{H^{q+1}}`. -/
theorem transportBilinear_norm_le {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (q + 1)) :
    ‖transportBilinear period hq L hL u v‖ ≤
      4 * sobolevProductConstant period q * ‖truncateOperator period q u‖ * ‖v‖ := by
  rw [transportBilinear_apply]
  calc ‖∑ i : Fin 4, productHq period hq (L i) (hL i) (truncateOperator period q u)
        (derivativeOperator period q i v)‖
      ≤ ∑ i : Fin 4, ‖productHq period hq (L i) (hL i) (truncateOperator period q u)
        (derivativeOperator period q i v)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, sobolevProductConstant period q * ‖truncateOperator period q u‖ * ‖v‖ :=
        Finset.sum_le_sum fun i _ ↦ (productHq_norm period hq (L i) (hL i) _ _).trans
          (mul_le_mul_of_nonneg_left (derivativeOperator_bound period i v)
            (mul_nonneg (sobolevProductConstant_nonneg period q) (norm_nonneg _)))
    _ = 4 * sobolevProductConstant period q * ‖truncateOperator period q u‖ * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring

/-- The transport is represented by the sum of pointwise directional products. -/
theorem transportBilinear_value {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (q + 1)) :
    value period (transportBilinear period hq L hL u v) =
      ∑ i : Fin 4, scalarProduct period (by omega : 3 ≤ q) (L i)
        (truncateOperator period q u) (value period (derivativeOperator period q i v)) := by
  rw [transportBilinear_apply]
  change (valueOperator period q) (∑ i : Fin 4, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact productHq_value period hq (L i) (hL i) _ _

/-- On smooth representatives the nonlinear transport is the classical cylinder differential
operator. -/
theorem transportBilinear_ae {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (q + 1)) (f g : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (value period (transportBilinear period hq L hL u v) : LiftDomain period → ℝ^3)
      =ᵐ[liftMeasure period]
      (fun x ↦ ∑ i : Fin 4, L i (f x) • fieldDerivative period (standardDirection i) g x) := by
  rw [transportBilinear_value]
  have hprod (i : Fin 4) :
      (scalarProduct period (by omega : 3 ≤ q) (L i) (truncateOperator period q u)
        (value period (derivativeOperator period q i v)) : LiftDomain period → ℝ^3)
            =ᵐ[liftMeasure period]
        (fun x ↦ L i (f x) • fieldDerivative period (standardDirection i) g x) := by
    have hd := Euler.StrongSmoothJet.translation_derivative_ae period (standardDirection i)
      (value period v) (value period (derivativeOperator period q i v)) g hv hg
      (derivativeOperator_hasDerivAt period i v)
    filter_upwards [scalarProduct_ae period (by omega : 3 ≤ q) (L i) (truncateOperator period q u)
      (value period (derivativeOperator period q i v)), hu, hd] with x h1 h2 h3
    exact h1.trans (by rw [value_truncateOperator, h2, h3])
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 4 ↦
    scalarProduct period (by omega : 3 ≤ q) (L i) (truncateOperator period q u)
      (value period (derivativeOperator period q i v))), ae_all_iff.mpr hprod] with x hx hall
  simp only [Finset.sum_apply] at hx
  exact hx.trans (Finset.sum_congr rfl (fun i _ ↦ hall i))

end Euler.SobolevTransport
