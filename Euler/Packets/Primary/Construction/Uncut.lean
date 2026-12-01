/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Strong.NormalResidual

public import Euler.Packets.Primary.Dynamics
public import Euler.Packets.Source.Propagator
public import Euler.Transverse.Fixed.Endpoint.Classical

/-!
# The uncut primary

The uncut primary evolves the initial coordinate of the stationary history under the physical
equation (3.9), without the spatial cutoff. It agrees with the history velocity on `[0,τ]`, stays
tangent to the normal, and never vanishes for a nonzero endpoint. By ODE uniqueness the canonical
velocity of the compact packet equals the cutoff times the uncut primary at all times.

## Main definitions

* `Euler.PacketPrimaryFactorization.uncutVelocity`: the physical evolution of the history's
  initial coordinate, without cutoff.

## Main results

* `Euler.PacketPrimaryFactorization.uncutVelocity_history`: on `[0,τ]` it is the history velocity.
* `Euler.PacketPrimaryFactorization.uncutVelocity_tangent`: it is orthogonal to the transported
  normal.
* `Euler.PacketPrimaryFactorization.canonicalVelocity_eq_cutoff_uncut`: the canonical velocity is
  the cutoff times the uncut primary.
* `Euler.PacketPrimaryFactorization.uncutVelocity_ne_zero`: for a nonzero endpoint the uncut
  primary never vanishes.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketPrimaryFactorization

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketSourcePropagator Euler.LinearDuhamel Euler.VolterraConvolution
  Euler.TransverseGramInverse Euler.TransverseNormalResidual Euler.FixedEndpointClassical
  Euler.TimeIntervalRestriction
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The extended history velocity solves (3.9) on `[0,T]`. -/
private theorem historyVelocity_homogeneous {D : Data U} (B : HistoryData D)
    (ξ : U) (x : ℝ^3) (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (B.coefficients.labelVelocity x ξ))
      (physicalGenerator D x t (B.coefficients.labelVelocity x ξ t))
      (Icc (0 : ℝ) D.T) t := by
  let C := B.coefficients
  let a := C.labelCoordinate x ξ t
  let b := acceleration D.T D.T_pos.le (C.labelFrame x) (C.labelFrameDerivative x)
    (C.labelHessian x) C.lower C.lower_pos (C.labelFrame_lower x) (C.labelFrame_derivative x)
    C.potential C.potential_nonneg (C.labelHessian_upper x) C.small ξ t
  have hda := velocity_hasDerivWithinAt D.T D.T_pos.le (C.labelFrame x) (C.labelFrameDerivative x)
    (C.labelHessian x) C.lower C.lower_pos (C.labelFrame_lower x) (C.labelFrame_derivative x)
    C.potential C.potential_nonneg (C.labelHessian_upper x) C.small
    (C.labelFrameSecond x) C.time_pos (C.labelFrame_second_derivative x)
    (C.labelFrame_equation x) ξ t
  have hd := (C.labelFrame_derivative x t).clm_apply hda
  have hnormal : D.normal.field t x ≠ 0 := HistoryData.normal_ne_zero t x
  have he : gram (D.frame.field t x) b =
      (D.frame.field t x).adjoint (0-(2 : ℝ) • D.frameDerivative.field t x a) := by
    have hp := projected_equation D.T D.T_pos.le
      (C.labelFrame x) (C.labelFrameDerivative x) (C.labelHessian x) C.lower C.lower_pos
      (C.labelFrame_lower x) (C.labelFrame_derivative x) C.potential C.potential_nonneg
      (C.labelHessian_upper x) C.small ξ t
    simp only [zero_sub, neg_smul] at hp ⊢
    convert! hp using 3
  have hb := physical_velocity_balance (D.frame.field t x) (D.frameDerivative.field t x)
    (D.M.field t x) (D.normal.field t x) hnormal (D.frame_tangent t x) (D.frame_range t x)
    (D.frame_strain t x) a b 0 he
  have hd' : HasDerivWithinAt (extendPath D.T D.T_pos.le (C.labelVelocity x ξ))
      (D.frameDerivative.field t x a+D.frame.field t x b) (Icc (0 : ℝ) D.T) t := by
    convert! hd using 1
    simp only [extendPath, projIcc_of_mem D.T_pos.le t.property]
    rfl
  apply hd'.congr_deriv
  rw [physicalGenerator_apply]
  change D.frameDerivative.field t x a+D.frame.field t x b =
    -D.M.field t x (D.frame.field t x a)+
      (2*⟪D.normal.field t x, D.M.field t x (D.frame.field t x a)⟫_ℝ/
        ‖D.normal.field t x‖^2) • D.normal.field t x
  simp only [inner_zero_right, zero_sub, neg_div, neg_smul] at hb
  linear_combination (norm := module) hb

variable {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (ξ : U)

/-- The physical evolution of the history's initial coordinate, without cutoff. -/
@[expose] def uncutVelocity (t : ℝ) (x : ℝ^3) : ℝ^3 :=
  physical D ⟨0, le_rfl, D.T_pos.le⟩ x
    (B.coefficients.labelCoordinate x ξ ⟨0, le_rfl, hτ.le⟩) t

/-- The uncut primary starts at the history velocity at time zero. -/
theorem uncutVelocity_initial (x : ℝ^3) :
    uncutVelocity τ hτ hτT B ξ 0 x =
      B.coefficients.labelVelocity x ξ ⟨0, le_rfl, hτ.le⟩ := by
  change physical D ⟨0, le_rfl, D.T_pos.le⟩ x _ ((⟨0, le_rfl, D.T_pos.le⟩ : Icc (0 : ℝ) D.T) : ℝ) =
      _
  rw [physical_at, propagator_self]
  rfl

/-- The uncut primary solves (3.9). -/
theorem uncutVelocity_equation (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    HasDerivWithinAt (fun s ↦ uncutVelocity τ hτ hτT B ξ s x)
      (physicalGenerator D x t (uncutVelocity τ hτ hτT B ξ t x)) (Icc (0 : ℝ) D.T) t := by
  rw [physicalGenerator_apply]
  exact physical_hasDerivWithinAt D ⟨0, le_rfl, D.T_pos.le⟩ t x _

/-- The uncut primary is orthogonal to the transported normal. -/
theorem uncutVelocity_tangent (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ⟪D.normal.field t x, uncutVelocity τ hτ hτT B ξ t x⟫_ℝ = 0 :=
  physical_tangent D ⟨0, le_rfl, D.T_pos.le⟩ t x _

/-- On the history interval the uncut primary is the history velocity. -/
theorem uncutVelocity_history (t : Icc (0 : ℝ) τ) (x : ℝ^3) :
    uncutVelocity τ hτ hτT B ξ t x = B.coefficients.labelVelocity x ξ t := by
  have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) D.T := fun _ hs ↦ ⟨hs.1, hs.2.trans hτT.le⟩
  have hu (s : Icc (0 : ℝ) τ) :
      HasDerivWithinAt (fun r ↦ uncutVelocity τ hτ hτT B ξ r x)
        (physicalGenerator (D.initial τ hτ hτT.le) x s (uncutVelocity τ hτ hτT B ξ s x))
        (Icc (0 : ℝ) τ) s :=
    (uncutVelocity_equation τ hτ hτT B ξ (initialInclusion D.T τ hτT.le s) x).mono hsub
  have hh (s : Icc (0 : ℝ) τ) :
      HasDerivWithinAt (extendPath τ hτ.le (B.coefficients.labelVelocity x ξ))
        (physicalGenerator (D.initial τ hτ hτT.le) x s
          (extendPath τ hτ.le (B.coefficients.labelVelocity x ξ) s)) (Icc (0 : ℝ) τ) s := by
    apply (historyVelocity_homogeneous B ξ x s).congr_deriv
    dsimp only [extendPath]
    rw [projIcc_of_mem hτ.le s.property]
    rfl
  have h0 : uncutVelocity τ hτ hτT B ξ 0 x =
      extendPath τ hτ.le (B.coefficients.labelVelocity x ξ) 0 := by
    rw [uncutVelocity_initial]
    dsimp only [extendPath]
    rw [projIcc_of_mem hτ.le (show (0 : ℝ) ∈ Icc 0 τ from ⟨le_rfl, hτ.le⟩)]
    rfl
  have he := homogeneous_unique τ hτ.le (physicalGenerator (D.initial τ hτ hτT.le) x)
    (fun s ↦ uncutVelocity τ hτ hτT B ξ s x)
    (extendPath τ hτ.le (B.coefficients.labelVelocity x ξ)) hu hh h0 t
  calc
    _ = extendPath τ hτ.le (B.coefficients.labelVelocity x ξ) t := he
    _ = _ := by
      dsimp only [extendPath]
      rw [projIcc_of_mem hτ.le t.property]
      rfl

/-- The canonical velocity is the cutoff times the uncut primary. -/
theorem canonicalVelocity_eq_cutoff_uncut (hs : tsupport innerCutoff ⊆ D.support)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    canonicalVelocity τ hτ hτT B ξ hs t x = innerCutoff x • uncutVelocity τ hτ hτT B ξ t x := by
  apply homogeneous_unique D.T D.T_pos.le (physicalGenerator D x)
    (fun s ↦ canonicalVelocity τ hτ hτT B ξ hs s x)
    (fun s ↦ innerCutoff x • uncutVelocity τ hτ hτT B ξ s x)
    (fun s ↦ canonicalVelocity_homogeneous_time τ hτ hτT B ξ hs s x) _ _ t
  · intro s
    rw [map_smul]
    exact (uncutVelocity_equation τ hτ hτT B ξ s x).const_smul (innerCutoff x)
  · rw [uncutVelocity_initial]
    exact canonicalVelocity_history τ hτ hτT B ξ hs ⟨0, le_rfl, hτ.le⟩ x

/-- For a nonzero endpoint the uncut primary never vanishes. -/
theorem uncutVelocity_ne_zero (hξ : ξ ≠ 0) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    uncutVelocity τ hτ hτT B ξ t x ≠ 0 := by
  intro ht
  obtain ⟨s, hs⟩ := B.coefficients.labelVelocity_exists_ne_zero x ξ hξ
  have hz := (constructedEvolution D.T D.T_pos.le (physicalGenerator D x)).homogeneous_zero_at
    (fun r ↦ uncutVelocity τ hτ hτT B ξ r x)
    (fun r ↦ uncutVelocity_equation τ hτ hτT B ξ r x) t
    (initialInclusion D.T τ hτT.le s) ht
  change uncutVelocity τ hτ hτT B ξ s x = 0 at hz
  erw [uncutVelocity_history] at hz
  exact hs hz

end Euler.PacketPrimaryFactorization
