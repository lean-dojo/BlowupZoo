/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.AllOrder.Drift.Finite
public import Euler.Correction.Assembly.Parity
public import Euler.Correction.Assembly.Reconstruction

/-!
# The correction pressure and its scalar potential

The signed pressures of the drift-aware family define one common L² pressure in the closed gradient
space, with realizations at every Sobolev order. Its canonical representative is jointly continuous
and spatially smooth. On the physical phase graph the pressure gradient has a smooth potential,
normalized to vanish at the origin by radial integration; this is the scalar `qₑ` of Lemma 3.3, and
it is the only such normalized potential. Odd data give an odd gradient and an even potential.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 10.
-/

public section

noncomputable section

namespace Euler.AllOrderDriftCorrection

open MeasureTheory Set Euler.LiftedGradientSpace Euler.AllOrderCorrectionData
  Euler.CorrectionAssembly Euler.GraphPressurePotential Euler.MetricTransport
  Euler.CorrectionOperators
open scoped ContDiff Gradient

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The signed L² pressure of the family constructed from drift-aware budgets. -/
@[expose] def Budget.commonPressure (B : Budget period hT A) :
    C(Icc (0 : ℝ) T, LiftL2 period) :=
  (B.family period).commonPressure period

/-- Continuous Sobolev realizations at every order of the same constructed pressure. -/
@[expose] def Budget.pressureTower (B : Budget period hT A) : FieldTower period T :=
  (B.family period).pressureTower period (B.comparisonData period)

/-- Evaluating the finite-order pressure solver on the constructed correction
gives the corresponding realization of the common pressure tower. -/
theorem Budget.pressure_eq_realization (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    (A.atOrder period q).pressure period hq t (B.solution period q hq t) =
      (B.pressureTower period).realization q t :=
  congrArg (fun f ↦ f t)
    ((B.family period).signedPressurePath_eq_realization period (B.comparisonData period) q hq)

/-- Bounded Sobolev evaluation fixes a canonical pointwise representative of the pressure. -/
@[expose] def Budget.pointPressure (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) : ℝ^3 :=
  (B.family period).pointPressure period t x

/-- The canonical representative agrees almost everywhere with the constructed pressure. -/
theorem Budget.pointPressure_ae (B : Budget period hT A) (t : Icc (0 : ℝ) T) :
    (B.commonPressure period t : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      B.pointPressure period t :=
  (B.family period).pointPressure_ae period t

/-- The selected pressure representative is jointly continuous, including endpoint times. -/
theorem Budget.pointPressure_joint_continuous (B : Budget period hT A) :
    Continuous (B.pointPressure period).uncurry :=
  (B.family period).pointPressure_joint_continuous period

/-- The pressure representative is smooth in all cylinder coordinates at every time. -/
theorem Budget.pointPressure_smooth (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (B.pointPressure period t) x) :=
  (B.family period).pointPressure_smooth period (B.comparisonData period) t x

/-- The scalar graph pressure constructed by radial integration, with its additive gauge fixed at
zero. -/
def Budget.normalizedGraphPotential (B : Budget period hT A) (k : ℝ)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) : ℝ :=
  (B.family period).normalizedGraphPotential period k t x

/-- The normalized scalar pressure is spatially smooth on each time slice. -/
theorem Budget.normalizedGraphPotential_smooth (B : Budget period hT A)
    (k : ℝ) (hk : k * A.κ = 1) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (B.normalizedGraphPotential period k t) :=
  (B.family period).normalizedGraphPotential_smooth period (B.comparisonData period) k hk t

/-- The gradient of the scalar pressure is the signed pressure of the correction. -/
theorem Budget.normalizedGraphPotential_gradient (B : Budget period hT A)
    (k : ℝ) (hk : k * A.κ = 1) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ∇ (B.normalizedGraphPotential period k t) x =
      A.κ • B.pointPressure period t (cylinderGraph period k A.direction x) :=
  (B.family period).normalizedGraphPotential_gradient period (B.comparisonData period) k hk t x

end Euler.AllOrderDriftCorrection
