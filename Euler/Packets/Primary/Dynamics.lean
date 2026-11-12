/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Primary.Construction.Factorization
import Euler.Transverse.Fixed.Endpoint.Classical
import Euler.Transverse.Packets.Data.Time

/-!
# Nonvanishing of the primary velocity

The primary velocity coefficient `v` solves the forward equation (3.9),
`v_t = -Mv + 2m (m · Mv)/D_m`, and stays orthogonal to the transported normal `m = F^{-T} m₀`.
This equation is linear and homogeneous, so a zero at one time propagates to every time
(`Euler.LinearDuhamel.Evolution.homogeneous_zero_at`). On the history interval `v = FR⊥ξ_t` comes
from the stationary displacement of §3.2 with `ξ(0) = 0` and `ξ(t₀) = ξ_T`. A nonzero endpoint
`ξ_T` therefore makes `v` nonzero at some time
(`Euler.CylinderDirichlet.Coefficients.labelVelocity_exists_ne_zero`), and hence at every time.
Nonvanishing is derived from the terminal datum and is not assumed of the solved velocity. The
clamped normal solves `m_t = -Mᵀm` (`Euler.PacketPrimaryFactorization.canonicalNormal_equation`).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.LinearDuhamel.Evolution

open Set ContinuousLinearMap Euler.VolterraConvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ} {hT : 0 ≤ T} {G : C(Icc (0 : ℝ) T, E →L[ℝ] E)}

/-- A zero of a solution of a linear homogeneous evolution propagates in either time direction. -/
theorem homogeneous_zero_at (U : Evolution T hT G) (f : ℝ → E)
    (hf : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt f (G t (f t)) (Icc (0 : ℝ) T) t)
    (s t : Icc (0 : ℝ) T) (hs : f s = 0) : f t = 0 := by
  let q : ℝ → E := fun r ↦ extendPath T hT U.backward r (f r)
  have hq : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt q 0 (Icc (0 : ℝ) T) r := by
    intro r hr
    have hd := (U.backward_derivative ⟨r, hr⟩).clm_apply (hf ⟨r, hr⟩)
    convert! hd using 1
    · simp only [neg_apply, comp_apply, extendPath, projIcc_of_mem hT hr]
      abel
  have he : q t = q s := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hq
      (fun r _ ↦ by simp) (convex_Icc (0 : ℝ) T) s.property t.property
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h
  have hqs : q s = 0 := by simp only [q, hs, map_zero]
  have ht : U.backward t (f t) = 0 := by
    simpa only [q, extendPath, projIcc_of_mem hT t.property] using he.trans hqs
  have h := congrArg (U.forward t) ht
  change ((U.forward t).comp (U.backward t)) (f t) = U.forward t 0 at h
  simpa only [U.forward_backward, id_apply, map_zero] using h

end Euler.LinearDuhamel.Evolution

namespace Euler.CylinderDirichlet.Coefficients

open Set ContinuousLinearMap InnerProductSpace Euler.VolterraConvolution
  Euler.FixedEndpointClassical

variable {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

/-- A nonzero terminal coordinate forces the physical history velocity to be nonzero at some
time. -/
theorem labelVelocity_exists_ne_zero (x : ℝ^3) (ξ : U) (hξ : ξ ≠ 0) :
    ∃ t : Icc (0 : ℝ) T, D.labelVelocity x ξ t ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  have hv : ∀ t : Icc (0 : ℝ) T, D.labelCoordinate x ξ t = 0 := by
    intro t
    have h := D.labelFrame_lower x t (D.labelCoordinate x ξ t)
    change D.lower*‖D.labelCoordinate x ξ t‖^2 ≤ ‖D.labelVelocity x ξ t‖^2 at h
    rw [hn t, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    have hs : ‖D.labelCoordinate x ξ t‖^2 ≤ 0 := nonpos_of_mul_nonpos_right h D.lower_pos
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (D.labelCoordinate x ξ t)])
  let z :=
      Euler.FixedEndpointClassical.displacement T D.time_pos.le (D.labelFrame x)
          (D.labelFrameDerivative x)
    (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x) (D.labelFrame_derivative x)
    D.potential D.potential_nonneg (D.labelHessian_upper x) D.small ξ
  have hd : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T D.time_pos.le z) 0 (Icc (0 : ℝ) T) t := by
    intro t ht
    have h :=
        Euler.FixedEndpointClassical.displacement_hasDerivWithinAt T D.time_pos.le (D.labelFrame x)
      (D.labelFrameDerivative x) (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x)
      (D.labelFrame_derivative x) D.potential D.potential_nonneg (D.labelHessian_upper x) D.small
      (D.labelFrameSecond x) D.time_pos (D.labelFrame_second_derivative x) (D.labelFrame_equation x)
      ξ ⟨t, ht⟩
    change HasDerivWithinAt (extendPath T D.time_pos.le z) (D.labelCoordinate x ξ ⟨t, ht⟩)
      (Icc (0 : ℝ) T) t at h
    rwa [hv] at h
  have he : extendPath T D.time_pos.le z T = extendPath T D.time_pos.le z 0 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun r _ ↦ by simp) (convex_Icc (0 : ℝ) T)
      (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, D.time_pos.le⟩)
      (show T ∈ Icc (0 : ℝ) T from ⟨D.time_pos.le, le_rfl⟩)
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h
  have hz0 : extendPath T D.time_pos.le z 0 = 0 := by
    rw [extendPath,
        projIcc_of_mem D.time_pos.le (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, D.time_pos.le⟩)]
    exact Euler.FixedEndpointClassical.displacement_initial T D.time_pos.le (D.labelFrame x)
        (D.labelFrameDerivative x)
      (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x) (D.labelFrame_derivative x)
      D.potential D.potential_nonneg (D.labelHessian_upper x) D.small ξ
  have hzT : extendPath T D.time_pos.le z T = ξ := by
    rw [extendPath,
        projIcc_of_mem D.time_pos.le (show T ∈ Icc (0 : ℝ) T from ⟨D.time_pos.le, le_rfl⟩)]
    exact Euler.FixedEndpointClassical.displacement_terminal T D.time_pos.le (D.labelFrame x)
        (D.labelFrameDerivative x)
      (D.labelHessian x) D.lower D.lower_pos (D.labelFrame_lower x) (D.labelFrame_derivative x)
      D.potential D.potential_nonneg (D.labelHessian_upper x) D.small D.time_pos ξ
  exact hξ (hzT.symm.trans (he.trans hz0))

end Euler.CylinderDirichlet.Coefficients

namespace Euler.PacketPrimaryFactorization

open Set InnerProductSpace Euler.TransversePacketProvider Euler.SpatialCutoffs Euler.LinearDuhamel
  Euler.VolterraConvolution

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)

omit [CompleteSpace U] in
/-- The clamped transported normal solves `m_t = -Mᵀm` on `[0,T]`. -/
theorem canonicalNormal_equation (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    HasDerivWithinAt (fun s ↦ D.normal.field (D.clamp s) x)
      (-(D.M.field t x).adjoint (D.normal.field t x)) (Icc (0 : ℝ) D.T) t := by
  simpa only [extendPath, Data.clamp, projIcc_of_mem D.T_pos.le t.property,
    Data.normalDerivative_apply] using D.normal_hasDerivWithinAt t t.property x

end Euler.PacketPrimaryFactorization
