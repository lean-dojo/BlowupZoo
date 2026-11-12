/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Mollification.Mollifier.Representative
public import Euler.Analysis.Cylinder.Sobolev.Operators

/-!
# Density of mollifications in cylinder Sobolev spaces

The smooth mollifiers of `Lp/` commute with translations, so they act coordinatewise on the
closed-graph Sobolev space `SobolevSpace period q`. The lifted mollifier is a contraction, converges
strongly to the identity, and has the smooth convolution as an almost-everywhere representative with
the classical word derivatives.

## Main definitions

* `sobolevMollifier`: smooth convolution acting on each derivative coordinate of a Sobolev array

## Main results

* `sobolevMollifier_bound`: the smooth convolution is contractive in every complete Sobolev norm
* `sobolevMollifier_tendsto`: the mollifications converge to the identity in the Sobolev topology
* `sobolevMollifier_representative`: every Sobolev mollification has the smooth convolution as an
  almost-everywhere representative
* `sobolevMollifier_word_ae`: the derivative coordinates of a Sobolev mollification are almost
  everywhere the classical word derivatives of the smooth convolution

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSobolevSpace

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolev Euler.CylinderMollifier
  Euler.MollifierRepresentative
open scoped Topology ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- Smooth convolution acting on each derivative coordinate of a Sobolev array. -/
@[expose] def sobolevMollifier (q n : ℕ) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  liftOperator period q (mollifierOperator period n)
    (fun a f ↦ (mollify_translation period n a f).symm)

/-- Every derivative coordinate is mollified by the same convolution. -/
@[simp]
theorem sobolevMollifier_apply {q : ℕ} (n : ℕ) (u : SobolevSpace period q) (w : SobolevWord q) :
    (sobolevMollifier period q n u).val w = mollify period n (u.val w) := by rfl

/-- The smooth convolution is contractive in every complete Sobolev norm. -/
theorem sobolevMollifier_bound {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    ‖sobolevMollifier period q n u‖ ≤ ‖u‖ := by
  exact (liftOperator_bound period (mollifierOperator period n) _ u).trans
    ((mul_le_mul_of_nonneg_right (mollifierOperator_norm_le period n) (norm_nonneg u)).trans_eq
        (one_mul _))

/-- The mollifications converge to the identity in the Sobolev topology. -/
theorem sobolevMollifier_tendsto {q : ℕ} (u : SobolevSpace period q) :
    Filter.Tendsto (fun n ↦ sobolevMollifier period q n u) Filter.atTop (𝓝 u) := by
  rw [tendsto_subtype_rng]
  apply tendsto_pi_nhds.mpr
  intro w
  exact mollify_tendsto period (u.val w)

/-- Every Sobolev mollification has the smooth convolution as an almost-everywhere representative.
-/
theorem sobolevMollifier_representative {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    (value period (sobolevMollifier period q n u) : LiftDomain period → ℝ^3)
      =ᵐ[liftMeasure period]
      smoothMollifier period n (value period u) :=
  mollify_ae_smoothMollifier period n (value period u)

/-- The derivative coordinates of a Sobolev mollification are almost everywhere the classical word
derivatives of the smooth convolution. -/
theorem sobolevMollifier_word_ae {q k : ℕ} (hk : k ≤ q) (n : ℕ) (u : SobolevSpace period q)
    (w : Fin k → Fin 4) :
    (word period (sobolevMollifier period q n u) hk w : LiftDomain period → ℝ^3)
      =ᵐ[liftMeasure period]
      iteratedFieldDerivative period w (smoothMollifier period n (value period u)) := by
  have h := smoothMollifier_word_ae period hk (value period u) (toJet period u) n w
  rw [toJet_word period u hk] at h
  exact h

end Euler.CylinderSobolevSpace
