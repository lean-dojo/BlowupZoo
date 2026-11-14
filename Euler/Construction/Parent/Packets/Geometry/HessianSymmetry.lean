/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Calculus.Gradient

public import Euler.Packets.Parent.Data.PhysicalCoefficients
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symmetric curvature from a scalar pressure

When the parent acceleration is minus the gradient of a smooth scalar pressure along the flow, the
Jacobi curvature is the pressure Hessian conjugated by the frame. A Hessian is symmetric, so the
curvature operator is symmetric at every point. Symmetry of the history Hessian of the transverse
provider, and of its restriction to an initial interval, is then a theorem about the parent rather
than a separate hypothesis.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set InnerProductSpace ContinuousLinearMap Euler.TransverseFrameCoordinates
  Euler.TimeIntervalRestriction
open scoped ContDiff Gradient

/-- The Hessian of a `C²` scalar function is symmetric. -/
theorem hessian_isSymmetric (p : ℝ^3 → ℝ) (hp : ContDiff ℝ 2 p) (x : ℝ^3) :
    (fderiv ℝ (∇ p) x).IsSymmetric := by
  have hd : DifferentiableAt ℝ (fderiv ℝ p) x :=
    ((hp.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  have hg : fderiv ℝ (∇ p) x =
      (toDual ℝ ℝ^3).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ p) x) :=
    ((toDual ℝ ℝ^3).symm.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  intro v w
  change ⟪fderiv ℝ (∇ p) x v,w⟫_ℝ = ⟪v,fderiv ℝ (∇ p) x w⟫_ℝ
  rw [hg]
  change ⟪(toDual ℝ ℝ^3).symm (fderiv ℝ (fderiv ℝ p) x v),w⟫_ℝ =
    ⟪v,(toDual ℝ ℝ^3).symm (fderiv ℝ (fderiv ℝ p) x w)⟫_ℝ
  calc
    _ = fderiv ℝ (fderiv ℝ p) x v w := toDual_symm_apply
    _ = fderiv ℝ (fderiv ℝ p) x w v := (hp.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
    _ = ⟪(toDual ℝ ℝ^3).symm (fderiv ℝ (fderiv ℝ p) x w),v⟫_ℝ := toDual_symm_apply.symm
    _ = _ := real_inner_comm _ _

namespace Parent

variable (G : Parent) (p : Icc (0 : ℝ) G.T → ℝ^3 → ℝ)
  (hp : ∀ t, ContDiff ℝ ∞ (p t))
  (hacceleration : ∀ t x, G.acceleration.field t x = -(∇ (p t) (G.position t x)))

include hp hacceleration

/-- Under a pressure-driven acceleration the parent curvature is symmetric. -/
theorem curvature_symmetric (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    (G.curvature.field t x).IsSymmetric := by
  rw [G.curvature_physical (fun t ↦ ∇ (p t))
    (fun t x ↦ ((PDE.Analysis.contDiff_top_gradient (hp t)).differentiable (by simp) x))
    hacceleration]
  exact hessian_isSymmetric (p t) ((hp t).of_le (by simp)) _

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (H : LowBounds G)

/-- The history Hessian restricted to `[0,τ]` is symmetric. -/
theorem initial_history_symmetric (τ : ℝ) (hτ : 0 < τ) (hτT : τ ≤ G.T)
    (t : Icc (0 : ℝ) τ) (x : ℝ^3) :
    (((G.historyData m hm R S hS H).initial τ hτ hτT).H.field t x).IsSymmetric :=
  G.curvature_symmetric p hp hacceleration (initialInclusion G.T τ hτT t) x

end Parent
end Euler.ParentPacketFrames
