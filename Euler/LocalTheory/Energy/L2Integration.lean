/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

public import Euler.Analysis.Lp.Smooth.Field.Algebra
public import Euler.Mean.Solenoidal.VectorIdentities
import Euler.LocalTheory.Sobolev.L4

/-!
# Integration by parts for smooth `L²` fields

For smooth fields whose derivatives lie in `L²`, `∫ ⟨∂ᵥA, B⟩ = -∫ ⟨A, ∂ᵥB⟩`. No compact
support is needed, since all three pairings in Mathlib's integration by parts theorem are
integrable. As consequences, a smooth `L²` field with zero derivative, or with zero
Laplacian, vanishes. These identities underlie the energy cancellations of §5.1.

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

open MeasureTheory InnerProductSpace ContinuousLinearMap EulerLpTranslation
  EulerLpTranslation.SmoothL2Field Laplacian
open scoped ContDiff ENNReal
open PDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The pointwise inner product of two smooth `L²` fields is integrable. -/
private theorem field_inner_integrable (A B : SmoothL2Field V) :
    Integrable (fun x ↦ ⟪A.field x, B.field x⟫_ℝ) := by
  apply (MeasureTheory.L2.integrable_inner A.toLp B.toLp).congr
  filter_upwards [A.toLp_ae, B.toLp_ae] with x ha hb
  rw [ha, hb]

/-- The `L²` inner product is the integral of the pointwise inner product. -/
theorem field_inner (A B : SmoothL2Field V) :
    ⟪A.toLp, B.toLp⟫_ℝ=∫ x, ⟪A.field x, B.field x⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.toLp_ae, B.toLp_ae] with x ha hb
  rw [ha, hb]

/-- Integration by parts in a direction `v`. -/
private theorem field_directional_ibp (A B : SmoothL2Field V) (v : ℝ^3) :
    (∫ x, ⟪fderiv ℝ A.field x v, B.field x⟫_ℝ) =
      -∫ x, ⟪A.field x, fderiv ℝ B.field x v⟫_ℝ := by
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure ℝ^3)) (B := innerSL ℝ) (v := v)
    (field_inner_integrable (A.directionalField v) B)
    (field_inner_integrable A (B.directionalField v)) (field_inner_integrable A B)
    (fun x _ ↦ A.smooth.differentiable (by simp) x)
    (fun x _ ↦ B.smooth.differentiable (by simp) x)
  change (∫ x, ⟪A.field x, fderiv ℝ B.field x v⟫_ℝ) =
    -∫ x, ⟪fderiv ℝ A.field x v, B.field x⟫_ℝ at h
  linarith

/-- The directional derivative is skew-adjoint in `L²`. -/
theorem field_directional_inner (A B : SmoothL2Field V) (v : ℝ^3) :
    ⟪(A.directionalField v).toLp, B.toLp⟫_ℝ =
      -⟪A.toLp, (B.directionalField v).toLp⟫_ℝ := by
  rw [field_inner, field_inner]
  exact field_directional_ibp A B v

/-- A smooth field that is zero in `L²` is zero everywhere. -/
private theorem field_zero_of_toLp_zero (A : SmoothL2Field V) (h : A.toLp = 0) : A.field = 0 := by
  have hae : A.field=ᵐ[volume] 0 := A.toLp_ae.symm.trans (by rw [h]; exact Lp.coeFn_zero V 2 volume)
  exact Measure.eq_of_ae_eq hae A.smooth.continuous continuous_const

/-- A smooth `L²` field with zero derivative is zero. -/
private theorem field_zero_of_derivative_zero (A : SmoothL2Field ℝ^3)
    (hD : ∀ x, fderiv ℝ A.field x = 0) : A.field = 0 := by
  have hb := eLpNorm_six_le A.field A.smooth A.memLp
  have hz : eLpNorm (fderiv ℝ A.field) 2 (volume : Measure ℝ^3) = 0 := by
    calc
      _ = eLpNorm (0 : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) 2 (volume : Measure ℝ^3) :=
        eLpNorm_congr_ae (Filter.Eventually.of_forall hD)
      _ = 0 := eLpNorm_zero (α := ℝ^3) (ε := ℝ^3 →L[ℝ] ℝ^3)
        (p := 2) (μ := (volume : Measure ℝ^3))
  have hb0 : eLpNorm A.field 6 (volume : Measure ℝ^3) ≤ 0 := by
    exact hb.trans_eq (by rw [hz, mul_zero])
  have hae : A.field=ᵐ[volume] 0 := (eLpNorm_eq_zero_iff
    (by norm_num : (6 : ℝ≥0∞) ≠ 0)).mp (le_antisymm hb0 bot_le)
  exact Measure.eq_of_ae_eq hae A.smooth.continuous continuous_const

/-- A smooth `L²` field with zero Laplacian is zero. -/
theorem field_zero_of_laplacian_zero (A : SmoothL2Field ℝ^3)
    (hΔ : ∀ x, Δ A.field x = 0) : A.field = 0 := by
  let d := fun i : Fin 3 ↦ A.directionalField (EuclideanSpace.single i 1)
  have hb (i : Fin 3) : ⟪A.toLp, (d i).directionalField (EuclideanSpace.single i 1) |>.toLp⟫_ℝ =
      -‖(d i).toLp‖ ^ 2 := by
    have h := field_directional_inner A (d i) (EuclideanSpace.single i 1)
    rw [real_inner_self_eq_norm_sq] at h
    linarith
  have hi : (∑ i : Fin 3, ⟪A.toLp, ((d i).directionalField (EuclideanSpace.single i 1)).toLp⟫_ℝ) =
      0 := by
    simp_rw [field_inner]
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ field_inner_integrable A
      ((d i).directionalField (EuclideanSpace.single i 1)))]
    have he : (fun x ↦ ∑ i : Fin 3, ⟪A.field x,
        ((d i).directionalField (EuclideanSpace.single i 1)).field x⟫_ℝ) = 0 := by
      funext x
      rw [← inner_sum]
      change ⟪A.field x, PDE.laplacian A.field x⟫_ℝ = 0
      rw [(A.smooth.contDiffAt.of_le (by simp)).coordinate_laplacian_eq_laplacian, hΔ,
        inner_zero_right]
    rw [he]
    change (∫ _x : ℝ^3, (0 : ℝ)) = 0
    exact integral_zero ℝ^3 ℝ
  have hs : ∑ i : Fin 3, ‖(d i).toLp‖ ^ 2 = 0 := by
    simp_rw [hb] at hi
    rw [Finset.sum_neg_distrib] at hi
    linarith
  have hd (i : Fin 3) : (d i).field = 0 := by
    have hh : ‖(d i).toLp‖ ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sq_nonneg ‖(d j).toLp‖)).mp hs i (Finset.mem_univ i)
    exact field_zero_of_toLp_zero _ (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))
  apply field_zero_of_derivative_zero A
  intro x
  apply ContinuousLinearMap.ext
  intro v
  have hz (i : Fin 3) : ∂[i] A.field x = 0 := congrFun (hd i) x
  simp only [fderiv_apply_eq_sum_smul_partialDeriv, hz, smul_zero, Finset.sum_const_zero,
    zero_apply]

end EulerOrdinarySobolev
