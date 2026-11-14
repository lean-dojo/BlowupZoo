/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.Divergence
public import Euler.Packets.Primary.Bounds.NormalDriftBounds

/-!
# The lifted transport velocity and its jets

The transport map `v ↦ (κ v, ⟪m, v⟫)` sends a spatial velocity to a vector on the cover `ℝ³ × ℝ`.
For a lifted solenoidal field the resulting four-dimensional velocity has zero trace of its
derivative on the cover (`coverVelocity_trace_zero`). The second half lifts smooth time fields
through the transport map and bounds their jets by `|κ|` times the spatial jet plus the jet of the
normal component.

## Main definitions

* `transportLinear`: the transport map `v ↦ (κ v, ⟪m, v⟫)` from spatial velocities to the cover
* `coverVelocity`: the four-dimensional transport velocity of a field `g` read on the cover
* `Euler.LiftedSmoothTimeField.angularInjection`: the injection of the scalar projection into the
  angular coordinate of the cover
* `Euler.LiftedSmoothTimeField.lift`: lift a smooth time field through the transport map

## Main results

* `trace_transportLinear`: the trace of the transport map composed with `L` is the sum of the
  diagonal entries along the coordinate directions
* `coverVelocity_trace`: the trace of the derivative of the cover velocity is the lifted divergence
  of `g`
* `Euler.LiftedSmoothTimeField.angularInjection_norm`: the angular injection has norm at most one
* `Euler.LiftedSmoothTimeField.spatialInjection_norm`: the spatial injection has norm at most one
* `Euler.LiftedSmoothTimeField.transportLinear_split`: the transport map is `κ` times the spatial
  injection plus the angular injection of the normal component
* `Euler.LiftedSmoothTimeField.transport_tensor_norm`: norm of a transported multilinear map:
  `|κ| ‖A‖` plus the norm of its normal component
* `Euler.LiftedSmoothTimeField.lift_jet_norm_le_full`: cruder jet bound by `(|κ| + ‖m‖)` times the
  spatial jets

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

section

noncomputable section

namespace Euler.LiftedTransportTrace

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.TransportDerivatives EulerSmoothLimit Euler.ClassicalDivergence
open scoped ContDiff

/-- The transport map `v ↦ (κ v, ⟪m, v⟫)` from spatial velocities to the cover. -/
@[expose] def transportLinear (κ : ℝ) (m : ℝ^3) : ℝ^3 →L[ℝ] LiftTangent :=
  (κ • ContinuousLinearMap.id ℝ (ℝ^3)).prod (toDual ℝ (ℝ^3) m)

/-- The transport map applied to `v` is the transport direction. -/
@[simp] theorem transportLinear_apply (κ : ℝ) (m v : ℝ^3) :
    transportLinear κ m v = transportDirection κ m v := by rfl

/-- The transport map sends a basis vector to the corresponding coordinate direction. -/
private theorem transportLinear_single (κ : ℝ) (m : ℝ^3) (i : Fin 3) :
    transportLinear κ m (EuclideanSpace.single i 1) = coordinateDirection κ m i := by
  apply Prod.ext
  · rfl
  · simp [transportLinear,coordinateDirection,EuclideanSpace.inner_single_right]

/-- The trace of the transport map composed with `L` is the sum of the diagonal entries along the
coordinate directions. -/
private theorem trace_transportLinear (κ : ℝ) (m : ℝ^3) (L : LiftTangent →L[ℝ] ℝ^3) :
    LinearMap.trace ℝ LiftTangent ((transportLinear κ m).comp L).toLinearMap =
      ∑ i : Fin 3, (L (coordinateDirection κ m i)) i := by
  change LinearMap.trace ℝ LiftTangent ((transportLinear κ m).toLinearMap ∘ₗ L.toLinearMap) = _
  rw [LinearMap.trace_comp_comm']
  change LinearMap.trace ℝ (ℝ^3) (L.comp (transportLinear κ m)).toLinearMap = _
  rw [← coordinateTrace_eq_linearTrace]
  simp only [coordinateTrace,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,transportLinear_single]
  rfl

variable (P κ : ℝ) (m : ℝ^3) (g : LiftDomain P → ℝ^3)

/-- The four-dimensional transport velocity of a field `g` read on the cover. -/
@[expose] def coverVelocity (z : LiftTangent) : LiftTangent :=
  transportDirection κ m (g (coveringMap P z))

/-- The trace of the derivative of the cover velocity is the lifted divergence of `g`. -/
private theorem coverVelocity_trace
    (hg : ∀ q, ContDiff ℝ ∞ (localFieldLift P g q)) (z : LiftTangent) :
    LinearMap.trace ℝ LiftTangent (fderiv ℝ (coverVelocity P κ m g) z).toLinearMap =
      ∑ i : Fin 3, (fieldDerivative P (coordinateDirection κ m i) g (coveringMap P z)) i := by
  have he : g ∘ coveringMap P = localFieldLift P g 0 := by
    funext w
    simp [localFieldLift,coveringMap]
  have hdg : Differentiable ℝ (g ∘ coveringMap P) := by
    rw [he]
    exact (hg 0).differentiable (by simp)
  have hd := (transportLinear κ m).hasFDerivAt.comp z (hdg z).hasFDerivAt
  change HasFDerivAt (coverVelocity P κ m g)
      ((transportLinear κ m).comp (fderiv ℝ (g ∘ coveringMap P) z)) z at hd
  rw [hd.fderiv,trace_transportLinear,he]
  apply Finset.sum_congr rfl
  intro i _
  simp only [fieldDerivative,fderiv_localFieldLift_cover]

variable [Fact (0 < P)]

/-- The cover velocity of a smooth representative of a lifted solenoidal field has zero trace. -/
theorem coverVelocity_trace_zero (u : LiftL2 P)
    (hu : u ∈ divergenceFreeSpace P κ m)
    (hrep : (u : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] g)
    (hg : ∀ q, ContDiff ℝ ∞ (localFieldLift P g q)) (z : LiftTangent) :
    LinearMap.trace ℝ LiftTangent (fderiv ℝ (coverVelocity P κ m g) z).toLinearMap = 0 := by
  rw [coverVelocity_trace P κ m g hg]
  exact sum_fieldDerivative_eq_zero_of_mem_divergenceFreeSpace P κ m u hu g hrep hg _

end Euler.LiftedTransportTrace

end

end

section

/-! The lifted velocity retains the small normal component in its
coefficient estimates. No division by the packet amplitude is used. -/

noncomputable section

namespace Euler.LiftedSmoothTimeField

open InnerProductSpace ContinuousLinearMap EulerSmoothLimit Euler.LiftedGradientSpace
  Euler.MetricTransport Euler.LiftedTransportTrace Euler.PacketCylinderField
      Euler.CylinderScalarPrimitive
open scoped ContDiff BoundedContinuousFunction

/-- The injection of the scalar projection into the angular coordinate of the cover. -/
@[expose] def angularInjection : ℝ^3 →L[ℝ] LiftTangent :=
  (ContinuousLinearMap.inr ℝ ℝ^3 ℝ).comp scalarProject

/-- The angular injection has norm at most one. -/
theorem angularInjection_norm : ‖angularInjection‖ ≤ 1 := by
  grw [angularInjection, opNorm_comp_le, norm_inr_le_one, scalarProject_norm, one_mul]

/-- The spatial injection has norm at most one. -/
theorem spatialInjection_norm : ‖ContinuousLinearMap.inl ℝ ℝ^3 ℝ‖ ≤ 1 := norm_inl_le_one ℝ ℝ^3 ℝ

/-- The transport map is `κ` times the spatial injection plus the angular injection of the normal
component. -/
theorem transportLinear_split (κ : ℝ) (m : ℝ^3) :
    transportLinear κ m = κ • ContinuousLinearMap.inl ℝ ℝ^3 ℝ +
      angularInjection.comp (normalComponentMap m) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · simp [transportLinear, angularInjection]
  · simp [transportLinear, angularInjection]

/-- Norm of a transported multilinear map: `|κ| ‖A‖` plus the norm of its normal component. -/
private theorem transport_tensor_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : ℝ) (m : ℝ^3) {n : ℕ} (A : E [×n]→L[ℝ] ℝ^3) :
    ‖(transportLinear κ m).compContinuousMultilinearMap A‖ ≤
      |κ| * ‖A‖ + ‖(normalComponentMap m).compContinuousMultilinearMap A‖ := by
  have he : (transportLinear κ m).compContinuousMultilinearMap A =
      κ • (ContinuousLinearMap.inl ℝ ℝ^3 ℝ).compContinuousMultilinearMap A +
        angularInjection.compContinuousMultilinearMap
          ((normalComponentMap m).compContinuousMultilinearMap A) := by
    apply ContinuousMultilinearMap.ext
    intro v
    exact congrArg (fun L : ℝ^3 →L[ℝ] LiftTangent ↦ L (A v)) (transportLinear_split κ m)
  rw [he]
  calc
    _ ≤ ‖κ • (ContinuousLinearMap.inl ℝ ℝ^3 ℝ).compContinuousMultilinearMap A‖ +
        ‖angularInjection.compContinuousMultilinearMap
          ((normalComponentMap m).compContinuousMultilinearMap A)‖ := norm_add_le _ _
    _ ≤ |κ| * (1 * ‖A‖) +
        1 * ‖(normalComponentMap m).compContinuousMultilinearMap A‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).norm_compContinuousMultilinearMap_le A).trans
            (mul_le_mul_of_nonneg_right spatialInjection_norm (norm_nonneg A))) (abs_nonneg κ)
      · exact (angularInjection.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_right angularInjection_norm (norm_nonneg _))
    _ = _ := by rw [one_mul, one_mul]

variable {K E : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] LiftTangent) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] LiftTangent) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) :=
  inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) := inferInstance

/-- Lift a smooth time field through the transport map. -/
@[expose]
def lift (A : SmoothTimeField K E ℝ^3) (κ : ℝ) (m : ℝ^3) : SmoothTimeField K E LiftTangent :=
  A.map (transportLinear κ m)

/-- Pointwise formula for the lifted time field. -/
@[simp] theorem lift_apply (A : SmoothTimeField K E ℝ^3) (κ : ℝ) (m : ℝ^3) (t : K) (x : E) :
    (lift A κ m).field t x = (κ • A.field t x, inner ℝ m (A.field t x)) := by rfl

/-- The jets of the lifted field are bounded by `|κ|` times the spatial jets plus the normal jets.
-/
theorem lift_jet_norm_le (A : SmoothTimeField K E ℝ^3) (κ : ℝ) (m : ℝ^3) (n : ℕ) :
    letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
    letI : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
    letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) := inferInstance
    letI : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) := inferInstance
    ‖(lift A κ m).jet n‖ ≤ |κ| * ‖A.jet n‖ + ‖(A.map (normalComponentMap m)).jet n‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  change ‖(transportLinear κ m).compContinuousMultilinearMap (A.jet n t x)‖ ≤ _
  exact (transport_tensor_norm κ m _).trans
    (add_le_add
      (mul_le_mul_of_nonneg_left
        (((A.jet n t).norm_coe_le_norm x).trans ((A.jet n).norm_coe_le_norm t)) (abs_nonneg κ))
      ((((A.map (normalComponentMap m)).jet n t).norm_coe_le_norm x).trans
        (((A.map (normalComponentMap m)).jet n).norm_coe_le_norm t)))

/-- Cruder jet bound by `(|κ| + ‖m‖)` times the spatial jets. -/
theorem lift_jet_norm_le_full (A : SmoothTimeField K E ℝ^3) (κ : ℝ) (m : ℝ^3) (n : ℕ) :
    letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
    letI : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
    letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) := inferInstance
    letI : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) := inferInstance
    ‖(lift A κ m).jet n‖ ≤ (|κ| + ‖m‖) * ‖A.jet n‖ := by
  apply (lift_jet_norm_le A κ m n).trans
  have hm := ((A.map_jet_norm_le (normalComponentMap m) n).trans
    (mul_le_mul_of_nonneg_right (normalComponentMap_norm_le m) (norm_nonneg (A.jet n))))
  simpa only [add_mul] using add_le_add (le_refl (|κ| * ‖A.jet n‖)) hm

end Euler.LiftedSmoothTimeField

end

end
