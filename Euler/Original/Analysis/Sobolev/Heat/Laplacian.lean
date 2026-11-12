/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Lifted.Curl
import Euler.Analysis.Mollification.Mollifier.Representative
public import Euler.Analysis.Sobolev.Heat.Generator
import Euler.Analysis.Cylinder.Sobolev.Density

/-!
# Coordinate derivatives and the Laplacian on the Sobolev scale

The four strong coordinate derivatives on `ℝ³ × 𝕋` commute on every finite-order Sobolev
field: first on fields with a smooth representative, where they are classical
derivatives, then everywhere by density of smooth fields. The Laplacian is then a bounded
map `H^{q+2} → H^q` that commutes with each coordinate derivative. This is the fact
`[Dᵢ, Δ] = 0` used in §3.6 to show that the heat flow preserves `div_D e = 0`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevLaplacian

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.CylinderSobolev Euler.CylinderSobolevSpace Euler.SobolevHeatGenerator
  Euler.MollifierRepresentative Euler.TransportDerivatives
open scoped Topology ContDiff ENNReal NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- A Sobolev coordinate derivative agrees with the classical derivative of every smooth
representative. -/
private theorem derivative_value_ae {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q + 1))
    (g : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (value period (derivativeOperator period q i u) : LiftDomain period → ℝ^3)
      =ᵐ[liftMeasure period]
      fieldDerivative period (standardDirection i) g :=
  Euler.StrongSmoothJet.translation_derivative_ae period (standardDirection i)
    (value period u) (value period (derivativeOperator period q i u)) g hu hg
    (derivativeOperator_hasDerivAt period i u)

/-- Coordinate derivatives commute on every smooth represented Sobolev field. -/
private theorem derivative_commute_smooth {q : ℕ} (i j : Fin 4) (u : SobolevSpace period (q + 2))
    (g : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    derivativeOperator period q i (derivativeOperator period (q+1) j u) =
      derivativeOperator period q j (derivativeOperator period (q+1) i u) := by
  apply value_injective period
  apply Lp.ext
  have hi := derivative_value_ae period i (derivativeOperator period (q+1) j u)
    (fieldDerivative period (standardDirection j) g) (derivative_value_ae period j u g hu hg)
    (fieldDerivative_smooth period (standardDirection j) g hg)
  have hj := derivative_value_ae period j (derivativeOperator period (q+1) i u)
    (fieldDerivative period (standardDirection i) g) (derivative_value_ae period i u g hu hg)
    (fieldDerivative_smooth period (standardDirection i) g hg)
  filter_upwards [hi, hj] with x hix hjx
  rw [hix, hjx]
  exact Euler.LiftedCurl.fieldDerivatives_commute period (standardDirection i)
      (standardDirection j) g hg x

/-- Strong coordinate derivatives commute for every finite Sobolev field, by smooth density. -/
private theorem derivative_commute {q : ℕ} (i j : Fin 4) (u : SobolevSpace period (q + 2)) :
    derivativeOperator period q i (derivativeOperator period (q+1) j u) =
      derivativeOperator period q j (derivativeOperator period (q+1) i u) := by
  let A := (derivativeOperator period q i).comp (derivativeOperator period (q+1) j)
  let B := (derivativeOperator period q j).comp (derivativeOperator period (q+1) i)
  have hA := A.continuous.continuousAt.tendsto.comp (sobolevMollifier_tendsto period u)
  have hB := B.continuous.continuousAt.tendsto.comp (sobolevMollifier_tendsto period u)
  have he : (fun n ↦ A (sobolevMollifier period (q+2) n u)) =
      fun n ↦ B (sobolevMollifier period (q+2) n u) := by
    funext n
    exact derivative_commute_smooth period i j (sobolevMollifier period (q+2) n u)
      (smoothMollifier period n (value period u)) (sobolevMollifier_representative period n u)
      (smoothMollifier_smooth period n (value period u))
  change Filter.Tendsto (fun n ↦ A (sobolevMollifier period (q + 2) n u))
      Filter.atTop (𝓝 (A u)) at hA
  rw [he] at hA
  exact tendsto_nhds_unique hA hB

/-- The Laplacian as a bounded map `H^{q+2} → H^q`. -/
@[expose] def laplacianOperator (q : ℕ) : SobolevSpace period (q+2) →L[ℝ] SobolevSpace period q :=
  ∑ i : Fin 4, (derivativeOperator period q i).comp (derivativeOperator period (q+1) i)

/-- The bounded Laplacian is the sum of the pure second derivatives. -/
theorem laplacianOperator_apply {q : ℕ} (u : SobolevSpace period (q + 2)) :
    laplacianOperator period q u = ∑ i : Fin 4,
      derivativeOperator period q i (derivativeOperator period (q+1) i u) := by rfl

/-- Its `L²` field is the Laplacian evaluation. -/
theorem laplacianOperator_value {q : ℕ} (u : SobolevSpace period (q + 2)) :
    value period (laplacianOperator period q u) = laplacianEvaluation period (q + 2) (by omega) u :=
      by
  rw [laplacianOperator_apply, laplacianEvaluation_apply]
  change (valueOperator period q) (∑ i : Fin 4, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change u.val ⟨⟨2, _⟩, Fin.snoc (Fin.snoc Fin.elim0 i) i⟩ = u.val ⟨⟨2, _⟩, fun _ ↦ i⟩
  have hw : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin 4) i) i = (fun _ : Fin 2 ↦ i) := by
    funext j
    fin_cases j <;> rfl
  rw [hw]

/-- The Laplacian commutes with every coordinate derivative. -/
theorem laplacian_derivative {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q + 3)) :
    laplacianOperator period q (derivativeOperator period (q+2) i u) =
      derivativeOperator period q i (laplacianOperator period (q+1) u) := by
  rw [laplacianOperator_apply, laplacianOperator_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [derivative_commute period j i u,
    derivative_commute period j i (derivativeOperator period (q+2) j u)]

end Euler.SobolevLaplacian
