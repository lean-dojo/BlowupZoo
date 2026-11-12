/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Fields.Tower.Physical.L2
import Euler.Analysis.Cylinder.Jets.PhysicalTensor.Difference

/-!
# Continuity of physical derivative tensors

Each derivative tensor of the physical field of a field tower is a continuous path in `L²(ℝ³)`. The
difference at two times is controlled, up to the factor `λⁿ`, by the differences of the canonical
graph word paths, which are continuous.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

open Set MeasureTheory Filter Euler.CylinderPhysicalTensor
open scoped Topology

variable {P T : ℝ} [Fact (0 < P)] (A : Euler.AllOrderCorrectionData.FieldTower P T)
  (k : ℝ) (m : ℝ^3)

/-- `‖∇ⁿ f(t) − ∇ⁿ f(s)‖_{L²} ≤ λⁿ Σ_w ‖g_w(t) − g_w(s)‖_{L²}`, with `g_w` the canonical graph word
paths. -/
private theorem physicalTensorValue_sub_norm_le (n : ℕ) (t s : Icc (0 : ℝ) T) :
    ‖A.physicalTensorValue k m n t-A.physicalTensorValue k m n s‖ ≤
      frequencyFactor k m^n * ∑ w : Fin n → Fin 4,
        ‖A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w t-
          A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w s‖ :=
  physicalTensor_difference_norm_le P k m (A.pointField t) (A.pointField s)
    (A.pointField_smooth t) (A.pointField_smooth s) n
    (fun w ↦ A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)
    (fun w ↦ A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w s)
    (fun w ↦
          A.canonicalGraphWordPath_ae (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)
    (fun w ↦
          A.canonicalGraphWordPath_ae (physicalPhase P k m) (physicalPhase_continuous P k m) n w s)
    (A.physicalTensorValue k m n t) (A.physicalTensorValue k m n s)
    (A.physicalTensorValue_ae k m n t) (A.physicalTensorValue_ae k m n s)

/-- The `n`-th physical derivative tensor is continuous in time as an `L²` path. -/
theorem physicalTensorValue_continuous (n : ℕ) :
    Continuous (A.physicalTensorValue k m n) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s ↦ norm_nonneg _)
    (fun s ↦ A.physicalTensorValue_sub_norm_le k m n s t) ?_
  have hc : Continuous (fun s : Icc (0 : ℝ) T ↦ frequencyFactor k m^n * ∑ w : Fin n → Fin 4,
      ‖A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w s-
        A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w t‖) :=
    continuous_const.mul (continuous_finsetSum _ (fun w _ ↦
      ((A.canonicalGraphWordPath (physicalPhase P k m)
        (physicalPhase_continuous P k m) n w).continuous.sub continuous_const).norm))
  simpa only [sub_self,norm_zero,Finset.sum_const_zero,mul_zero] using hc.tendsto t

/-- The `n`-th physical derivative tensor, as a continuous path in `L²(ℝ³)`. -/
@[expose] def physicalTensorPath (n : ℕ) :
    C(Icc (0 : ℝ) T, Lp (ℝ^3 [×n]→L[ℝ] ℝ^3) 2 (volume : Measure (ℝ^3))) :=
  ⟨A.physicalTensorValue k m n,A.physicalTensorValue_continuous k m n⟩

/-- The physical tensor path is a.e. the `n`-th derivative of the physical field. -/
theorem physicalTensorPath_ae (n : ℕ) (t : Icc (0 : ℝ) T) :
    (A.physicalTensorPath k m n t : ℝ^3 → (ℝ^3 [×n]→L[ℝ] ℝ^3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (A.physicalPointField k m t) :=
  A.physicalTensorValue_ae k m n t

end Euler.AllOrderCorrectionData.FieldTower
