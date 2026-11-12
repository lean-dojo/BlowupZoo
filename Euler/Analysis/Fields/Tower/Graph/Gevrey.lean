/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Energy.Coordinates.GraphPullback
public import Euler.Analysis.Fields.Tower.JetLp
public import Euler.Analysis.Fields.Tower.Physical.Continuity
public import Euler.Analysis.Physical.Graph.Gevrey
public import Euler.Analysis.Smooth.TimeField.Calculus.Precomp
import Euler.Analysis.Cylinder.Lifted.Smooth.TimeField

/-!
# The zero-angle slice of a field tower

Restricting a field tower to the zero-angle graph `θ = 0` gives a smooth `L²` field on `ℝ³` with all
derivative tensors in `L²`, and a bounded smooth coefficient path. If the weighted `H⁶` norms are
bounded by `C` at all levels, the slice has Gevrey jet bounds with amplitude
`√(2/P + 2P) C (1 + ‖Φ⁻¹‖ ρ⁻¹)` and rate `4 ‖Φ⁻¹‖ ρ⁻¹`: restriction costs a fixed enlargement of the
radius, independent of the derivative order.

## Main definitions

* `Euler.AllOrderCorrectionData.FieldTower.zeroGraphField`
* `Euler.AllOrderCorrectionData.FieldTower.zeroGraphCoefficient`

## Main results

* `Euler.AllOrderCorrectionData.FieldTower.zeroGraphCoefficient_bound`
* `Euler.AllOrderCorrectionData.FieldTower.zeroGraphField_bound`

## Implementation notes

The `private local instance` lines only speed up instance search.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

open Set MeasureTheory Euler.LiftedGradientSpace EulerLpTranslation Euler.SobolevGevreyOperators
  Euler.CylinderCoordinates Euler.CylinderJetLp Euler.CylinderGraphGevrey Euler.GraphPullback
  Euler.CylinderSobolevSpace
open scoped ContDiff BoundedContinuousFunction

variable {P T : ℝ} [Fact (0 < P)] (A : FieldTower P T)

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance
private local instance : NormedAddCommGroup LiftTangent := inferInstance
private local instance : NormedSpace ℝ LiftTangent := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) :=
    inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    C(Icc (0 : ℝ) T, LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (ℝ^3 [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (ℝ^3 [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) :=
    inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    C(Icc (0 : ℝ) T, ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) := inferInstance

/-- The zero-angle slice `x ↦ A.pointField(t, x, 0)` as a smooth `L²` field on `ℝ³`. -/
@[expose] def zeroGraphField (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 where
  field := A.physicalPointField 1 0 t
  smooth := A.physicalPointField_smooth 1 0 t
  integrable n := A.physicalTensor_memLp 1 0 n t

/-- The zero-angle slice as a smooth time field, obtained by precomposing the cover field with the
inclusion `ℝ³ → ℝ³ × ℝ`. -/
@[expose] def zeroGraphCoefficient : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3 :=
  A.toSmoothTimeField.precompLinear (ContinuousLinearMap.inl ℝ ℝ^3 ℝ)

/-- Evaluation of the zero-angle slice. -/
@[simp] theorem zeroGraphField_apply (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (A.zeroGraphField t).field x=A.pointField t (coveringMap P (x,0)) := by
  simp only [zeroGraphField,physicalPointField,Euler.CylinderPhysicalTensor.physicalField,
    Euler.GraphPressurePotential.cylinderGraph,coveringMap,inner_zero_left,mul_zero]

/-- The coefficient path and the `L²` slice have the same values. -/
@[simp] theorem zeroGraphCoefficient_apply (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    A.zeroGraphCoefficient.field t x=(A.zeroGraphField t).field x := by
  rw [zeroGraphField_apply]
  rfl

/-- The `L²` jets of the slice are the physical tensor paths at frequency `1` and phase normal
`0`. -/
private theorem zeroGraphField_jetLp (n : ℕ) (t : Icc (0 : ℝ) T) :
    (A.zeroGraphField t).jetLp n=A.physicalTensorPath 1 0 n t := by rfl

/-- The `L²` jets of the slice are continuous in time. -/
theorem zeroGraphField_jetLp_continuous (n : ℕ) :
    Continuous (fun t ↦ (A.zeroGraphField t).jetLp n) := by
  simp only [zeroGraphField_jetLp]
  exact (A.physicalTensorPath 1 0 n).continuous

variable (ρ C : ℝ) (hρ : 0 < ρ) (hC : 0 ≤ C)
  (hb : ∀ n (t : Icc (0 : ℝ) T), weightedNorm P 6 n ρ (A.realization (n + 6) t) ≤ C)

include hρ hC hb in
/-- Gevrey bound for the coefficient jets: `‖jet n‖ ≤ C_S C (‖Φ⁻¹‖ ρ⁻¹)ⁿ (n!)²`. -/
theorem zeroGraphCoefficient_bound (n : ℕ) :
    letI : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) := inferInstance
    ‖A.zeroGraphCoefficient.jet n‖ ≤ (sobolevEmbeddingConstant P 3*C)*
      (‖coordinateEquiv.symm.toContinuousLinearMap‖*ρ⁻¹)^n*(n.factorial : ℝ)^2 := by
  have h := A.toSmoothTimeField.precompLinear_jet_norm_le
    (ContinuousLinearMap.inl ℝ ℝ^3 ℝ) n
  have hL := pow_le_pow_left₀ (norm_nonneg (ContinuousLinearMap.inl ℝ ℝ^3 ℝ))
    Euler.LiftedSmoothTimeField.spatialInjection_norm n
  have hh := h.trans (mul_le_mul_of_nonneg_left hL (norm_nonneg (A.toSmoothTimeField.jet n)))
  simp only [one_pow,mul_one] at hh
  exact hh.trans (A.toSmoothTimeField_jet_weighted n ρ C hρ hC (hb n))

include hρ hb in
/-- `L²` Gevrey bound for the slice, with amplitude `√(2/P + 2P) C (1 + ‖Φ⁻¹‖ ρ⁻¹)` and rate
`4 ‖Φ⁻¹‖ ρ⁻¹`. -/
theorem zeroGraphField_bound (t : Icc (0 : ℝ) T) :
    (A.zeroGraphField t).HasJetBound
      (Real.sqrt (2/P+2*P)*C*(1+‖coordinateEquiv.symm.toContinuousLinearMap‖*ρ⁻¹))
      (4*(‖coordinateEquiv.symm.toContinuousLinearMap‖*ρ⁻¹)) := by
  let f : LiftTangent → ℝ^3 := A.toSmoothTimeField.field t
  have he : (A.zeroGraphField t).field = f ∘ graphMap 1 (0 : ℝ^3) := by rfl
  apply (SmoothL2Field.hasJetBound_iff _ _ _).mpr
  intro n
  have hh := (graph_Lp_bound P f (cover_periodic P (A.pointField t))
    (A.toSmoothTimeField.smooth t) 1 0 C (‖coordinateEquiv.symm.toContinuousLinearMap‖*ρ⁻¹)
    (fun j ↦ A.coverTensor_memLp j t)
    (fun j ↦ A.coverTensor_weighted j ρ C hρ t (hb j t)) n).2
  rw [he]
  simpa only [graphFactor,norm_zero,mul_zero,add_zero,mul_one] using hh

end Euler.AllOrderCorrectionData.FieldTower
