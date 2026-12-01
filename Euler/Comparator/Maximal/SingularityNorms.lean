/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Comparator.Definitions
import Euler.Breakdown.C1Limsup
import Euler.Breakdown.FiniteLifespan
import Euler.LocalTheory.Continuation.BKM.Basic
import Euler.LocalTheory.Continuation.Existence

/-!
# The challenge's spatial suprema as bounded-function norms

The Comparator statement measures blowup by the extended suprema `Euler.velocityC1Norm`, the
supremum of `‖v(x)‖` plus that of `‖Dv(x)‖`, and `Euler.vorticityNorm`, the supremum of
`‖Euler.vorticity v x‖`. On a smooth `L²` field they are `ENNReal.ofReal` of the bounded-function
norms of the field, its derivative and its curl, in which the local theory states the
continuation criteria of Theorem 1.1. `Euler.Comparator.Maximal.Fields` uses these identities to
transfer the criteria to the maximal fields.

## Main results

* `Euler.ComparatorBridge.vorticity_eq_vectorCurl`: the challenge's vorticity is the curl of the
  development
* `Euler.ComparatorBridge.velocityC1Norm_eq`
* `Euler.ComparatorBridge.vorticityNorm_eq`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section

open Set MeasureTheory EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSobolevBoundedField
  EulerMeanBoundary EulerMeanCutoffCurl
open scoped ENNReal Topology ContDiff BoundedContinuousFunction

namespace Euler.ComparatorBridge

/-- For a smooth field the challenge's vorticity is the curl used in the development. -/
private theorem vorticity_eq_vectorCurl (u : Space → Space) (hu : ContDiff ℝ ∞ u) :
    Euler.vorticity u = vectorCurl u := by
  funext x
  rw [vectorCurl_eq_matrix u x (hu.differentiable (by simp) x)]
  ext i
  rw [Core.SpatialCurl.curlLinear_apply]
  rfl

/-- The supremum of the pointwise norms of a bounded continuous function is its sup norm. -/
private theorem iSup_ofReal_norm_boundedContinuousFunction
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    (f : X →ᵇ V) :
    (⨆ x, ENNReal.ofReal ‖f x‖) = ENNReal.ofReal ‖f‖ := by
  simpa only [ofReal_norm] using f.eNorm_eq_iSup_eNorm.symm

/-- The spatial supremum of `‖Dv(x)‖` over ℝ³, as an extended real, is the
bounded-continuous-function norm of the derivative field. -/
theorem iSup_ofReal_norm_fderiv_eq (A : SmoothL2Field Space) :
    (⨆ x, ENNReal.ofReal ‖fderiv ℝ A.field x‖) =
      ENNReal.ofReal ‖finiteField A.derivative‖ := by
  simpa only [finiteField_apply, SmoothL2Field.derivative] using
    iSup_ofReal_norm_boundedContinuousFunction (finiteField A.derivative)

/-- The challenge's C¹ norm of a smooth L² field is the sum of the sup norms of the field
and its derivative. -/
theorem velocityC1Norm_eq (A : SmoothL2Field Space) :
    Euler.velocityC1Norm A.field =
      ENNReal.ofReal (‖finiteField A‖ + ‖finiteField A.derivative‖) := by
  unfold Euler.velocityC1Norm
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), iSup_ofReal_norm_fderiv_eq]
  congr 1
  simpa only [finiteField_apply] using
    iSup_ofReal_norm_boundedContinuousFunction (finiteField A)

/-- The challenge's vorticity supremum of a smooth L² field is the ordinary vorticity norm. -/
theorem vorticityNorm_eq (A : SmoothL2Field Space) :
    Euler.vorticityNorm A.field = ENNReal.ofReal (EulerOrdinarySobolev.vorticityNorm A) := by
  unfold Euler.vorticityNorm EulerOrdinarySobolev.vorticityNorm
  rw [vorticity_eq_vectorCurl A.field A.smooth]
  simpa only [finiteField_apply, EulerOrdinarySobolev.vorticityField_apply] using
    iSup_ofReal_norm_boundedContinuousFunction
      (finiteField (EulerOrdinarySobolev.vorticityField A))

end Euler.ComparatorBridge
