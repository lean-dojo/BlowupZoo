/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Regularized.SmoothingOperator
import Euler.LocalTheory.Limits.Advection
import Euler.Analysis.Hilbert.QuadraticFlow

/-!
# The regularized Euler equation

For a smoothing operator `S` the regularized Euler right side is
`-S((Su·∇)Su)`, a bounded bilinear map on `L²`. The smoothed field is
divergence free, so the transport term is skew and the `L²` energy of `u` is conserved. A
bounded bilinear vector field with conserved norm has a global solution, which gives a
global regularized flow for every `L²` datum. This is the approximation scheme for the local
existence of §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal
  EulerMeanClassical Finset
open scoped ContDiff Topology

/-- Advection is additive in the transporting field. -/
private theorem advection_add_left (A B C : SmoothL2Field ℝ^3) :
    advectionField (addField A B) C = addField (advectionField A C) (advectionField B C) := by
  apply field_ext
  exact funext (fun x ↦ by simp only [advectionField_field, addField_field, map_add])

/-- Advection is additive in the transported field. -/
private theorem advection_add_right (A B C : SmoothL2Field ℝ^3) :
    advectionField A (addField B C) = addField (advectionField A B) (advectionField A C) := by
  apply field_ext
  funext x
  have he : (addField B C).field = B.field + C.field := rfl
  simp only [advectionField_field, addField_field, he,
    fderiv_add (B.smooth.differentiable (by simp) x) (C.smooth.differentiable (by simp) x),
        add_apply]

/-- Advection is homogeneous in the transporting field. -/
private theorem advection_smul_left (c : ℝ) (A B : SmoothL2Field ℝ^3) :
    advectionField (scaleField c A) B = scaleField c (advectionField A B) := by
  apply field_ext
  exact funext (fun x ↦ by simp only [advectionField_field, scaleField_field, map_smul])

/-- Advection is homogeneous in the transported field. -/
private theorem advection_smul_right (c : ℝ) (A B : SmoothL2Field ℝ^3) :
    advectionField A (scaleField c B) = scaleField c (advectionField A B) := by
  apply field_ext
  exact funext (fun x ↦ by
    simp only [advectionField_field, scaleField_field, scaleField_fderiv, smul_apply])

namespace SmoothingOperator

variable (S : SmoothingOperator)

/-- The smoothed advection `(Su·∇)Sv` as a bilinear map on `L²`. -/
@[expose] def advectionLinear : L2 →ₗ[ℝ] L2 →ₗ[ℝ] L2 where
  toFun u :=
    { toFun v := (advectionField (S.field u) (S.field v)).toLp
      map_add' v w := by rw [S.field_add, advection_add_right, toLp_addField]
      map_smul' c v := by rw [S.field_smul, advection_smul_right, scaleField_toLp]; rfl }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change (advectionField (S.field (u + v)) (S.field w)).toLp =
      (advectionField (S.field u) (S.field w)).toLp +
        (advectionField (S.field v) (S.field w)).toLp
    rw [S.field_add, advection_add_left, toLp_addField]
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    change (advectionField (S.field (c • u)) (S.field v)).toLp =
      c • (advectionField (S.field u) (S.field v)).toLp
    rw [S.field_smul, advection_smul_left, scaleField_toLp]

/-- The bilinear bound of the smoothed advection. -/
def advectionCost : ℝ := S.pointwiseCost * ‖S.jetMap 1‖

/-- `‖(Su·∇)Sv‖₂ ≤ advectionCost·‖u‖₂·‖v‖₂`. -/
theorem advectionLinear_bound (u v : L2) :
    ‖S.advectionLinear u v‖ ≤ S.advectionCost * ‖u‖ * ‖v‖ := by
  change ‖(advectionField (S.field u) (S.field v)).toLp‖ ≤ _
  apply (advection_norm_velocity (S.field u) (S.field v) _ (S.field_pointwise u)).trans
  rw [← (S.field v).derivative.norm_jetLp_zero, (S.field v).norm_derivative_jetLp]
  apply (mul_le_mul_of_nonneg_left (S.field_jet_norm v 1)
    (mul_nonneg S.pointwiseCost_nonneg (norm_nonneg u))).trans_eq
  dsimp [advectionCost]
  ring

/-- The smoothed advection as a continuous bilinear map. -/
@[expose] def advection : L2 →L[ℝ] L2 →L[ℝ] L2 :=
  S.advectionLinear.mkContinuous₂ S.advectionCost S.advectionLinear_bound

/-- Evaluation of the smoothed advection. -/
@[simp] theorem advection_apply (u v : L2) :
    S.advection u v = (advectionField (S.field u) (S.field v)).toLp := by rfl

/-- The regularized Euler right side `-S((Su·∇)Sv)` as a continuous bilinear map. -/
@[expose] def quadratic : L2 →L[ℝ] L2 →L[ℝ] L2 :=
  (ContinuousLinearMap.compL ℝ L2 L2 L2 (-S.op)).comp S.advection

/-- Evaluation of the regularized right side. -/
@[simp] theorem quadratic_apply (u v : L2) :
    S.quadratic u v= -S.op (advectionField (S.field u) (S.field v)).toLp := by rfl

/-- The smoothed field is divergence free. -/
theorem field_divergence (u : L2) (x : ℝ^3) : EulerSmoothLimit.divergence (S.field u).field x = 0 :=
  solenoidal_representative_divergence _ (S.solenoidal u) _ (S.field u).smooth
    (by simpa only [field_toLp] using (S.field u).toLp_ae) x

/-- The regularized right side is orthogonal to `u`: `⟪u, Q(u,u)⟫ = 0`. -/
private theorem quadratic_energy (u : L2) : ⟪u, S.quadratic u u⟫_ℝ=0 := by
  rw [quadratic_apply, inner_neg_right, ← S.symmetric, ← field_toLp]
  rw [real_inner_comm, advection_inner_zero (S.field u) (S.field u) (S.field_divergence u),
      neg_zero]

/-- Every `L²` datum has a global regularized flow with conserved `L²` norm. -/
theorem exists_global (u₀ : L2) :
    ∃ u : ℝ → L2, u 0 = u₀ ∧ (∀ t, HasDerivAt u (S.quadratic (u t) (u t)) t) ∧
      ∀ t, ‖u t‖ = ‖u₀‖ :=
  Euler.HilbertQuadraticFlow.exists_global_quadratic S.quadratic S.quadratic_energy u₀

end SmoothingOperator
end EulerOrdinarySobolev
