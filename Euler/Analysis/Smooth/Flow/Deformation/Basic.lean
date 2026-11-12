/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.Flow.Derivatives.CoefficientPaths
public import Euler.Analysis.Smooth.TimeField.Calculus.Composition
public import Euler.Analysis.Smooth.TimeField.Bilinear
public import Euler.Analysis.Smooth.TimeField.Algebra

/-!
# Acceleration and deformation coefficients

The material acceleration `x ↦ a(t, x)` and the deformation gradient `x ↦ DΦ(t, x)` of the flow are
packaged as smooth bounded coefficient paths. Currying their jets costs no constant, and the bounds
are uniform in time and label.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

open scoped BoundedContinuousFunction

universe u

namespace SmoothTimeField

variable {K E V : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] V))) :=
    inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] V))) := inferInstance

end SmoothTimeField

end

section

/-! Deformation, first time derivative, and second time derivative
as smooth bounded coefficient paths. Every spatial jet is continuous in
the sup norm; no third time derivative is used for the acceleration. -/

open scoped ContDiff BoundedContinuousFunction

namespace Euler.SmoothBanachFlow

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] E)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] (E →L[ℝ] E)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] (E →L[ℝ] E)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] E))) :=
    inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] E))) := inferInstance

variable (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B * R * T ≤ 1 / 8)
  (hb : ∀ n,
    letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] E)) := inferInstance
    ‖A.jet n‖ ≤ B * R ^ n * (n.factorial : ℝ) ^ 2)
  (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)

/-- The material acceleration as a smooth bounded coefficient path. -/
@[expose] def accelerationCoefficient : SmoothTimeField (Icc (0 : ℝ) T) E E :=
  (A₁.add
      (SmoothTimeField.bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) A.derivative
      A)).compDisplacement
    (displacementCoefficient T hT A B R hB hR hsmall hb)

/-- The acceleration coefficient evaluates to the acceleration family. -/
@[simp] theorem accelerationCoefficient_apply (t : Icc (0 : ℝ) T) (x : E) :
    (accelerationCoefficient T hT A B R hB hR hsmall hb A₁).field t x =
      accelerationFamily T hT A A₁ x t := by
  change A₁.field t (x + (displacementCoefficient T hT A B R hB hR hsmall hb).field t x) +
    A.derivative.field t (x + (displacementCoefficient T hT A B R hB hR hsmall hb).field t x)
      (A.field t (x + (displacementCoefficient T hT A B R hB hR hsmall hb).field t x)) = _
  rw [displacementCoefficient_apply]
  have he : x + ((flowData T hT A).forward t x - x) = (flowData T hT A).forward t x := by abel
  rw [he]
  change A₁.field t ((flowData T hT A).forward t x) +
    A.derivativeField t ((flowData T hT A).forward t x)
      (A.field t ((flowData T hT A).forward t x)) = _
  rw [A.derivativeField_eq]
  exact (accelerationFamily_apply T hT A A₁ x t).symm

/-- The deformation gradient `DΦ(t, ·)` as a smooth bounded coefficient path. -/
@[expose] def deformationCoefficient : SmoothTimeField (Icc (0 : ℝ) T) E (E →L[ℝ] E) :=
  (SmoothTimeField.constant (ContinuousLinearMap.id ℝ E)).add
    (displacementCoefficient T hT A B R hB hR hsmall hb).derivative

/-- The deformation coefficient evaluates to the derivative of the flow. -/
@[simp] theorem deformationCoefficient_apply (t : Icc (0 : ℝ) T) (x : E) :
    (deformationCoefficient T hT A B R hB hR hsmall hb).field t x =
      fderiv ℝ (fun y ↦ (flowData T hT A).forward t y) x := by
  change ContinuousLinearMap.id ℝ E +
    (displacementCoefficient T hT A B R hB hR hsmall hb).derivativeField t x = _
  rw [SmoothTimeField.derivativeField_eq]
  have he : ((displacementCoefficient T hT A B R hB hR hsmall hb).field t : E → E) =
      fun y ↦ (flowData T hT A).forward t y - y :=
    funext (fun y ↦ displacementCoefficient_apply T hT A B R hB hR hsmall hb t y)
  rw [he]
  have hd : fderiv ℝ (fun y ↦ (flowData T hT A).forward t y - y) x =
      fderiv ℝ (fun y ↦ (flowData T hT A).forward t y) x - ContinuousLinearMap.id ℝ E := by
    simpa only [Pi.sub_def, id_eq, fderiv_id] using
      (fderiv_sub (𝕜 := ℝ) (f := fun y ↦ (flowData T hT A).forward t y) (g := id)
        ((forward_contDiff T hT A t).differentiable (by simp) x) differentiableAt_id)
  rw [hd]
  abel

variable (htime : SmoothTimeField.TimeDerivative T hT A A₁)
  (B₁ R₁ : ℝ) (hB₁ : 0 ≤ B₁) (hR₁ : 0 ≤ R₁)
  (hb₁ : ∀ n, ‖A₁.jet n‖ ≤ B₁ * R₁ ^ n * (n.factorial : ℝ) ^ 2)

end Euler.SmoothBanachFlow

end
