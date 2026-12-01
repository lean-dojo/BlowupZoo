/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Physical.Fields.EulerTransform

/-!
# Spatial rescaling of Euler solutions

For `ℓ ≠ 0` the map `u ↦ ℓ u(t, x/ℓ)`, `p ↦ ℓ² p(t, x/ℓ)` sends solutions of the unforced Euler
equations to solutions, with time unchanged. The main identity is `momentumResidual_eq`: the
momentum residual `∂ₜu + (u·∇)u + ∇p` of the rescaled pair is `ℓ` times the original residual at the
rescaled point. The parent flow is normalized with `ℓ = ell⁻¹` in
`Euler.Construction.Parent.Evolution.Normalized`, which is how a packet over a parent of spatial
scale `ℓ` is studied on the unit scale (paper §3.2).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.SpatialRescaling

open ContinuousLinearMap InnerProductSpace Euler.Lagrangian
open scoped Gradient

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The space-time change of variables `(t, x) ↦ (t, ℓ⁻¹ x)`. -/
@[expose] def coordinates (ell : ℝ) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (fst ℝ ℝ E).prod ((ell⁻¹ • ContinuousLinearMap.id ℝ E).comp (snd ℝ ℝ E))

omit [CompleteSpace E] in
/-- The spatial rescaling sends `(t, x)` to `(t, ℓ⁻¹ x)`. -/
@[simp] theorem coordinates_apply (ell : ℝ) (q : ℝ × E) :
    coordinates ell q=(q.1,ell⁻¹ • q.2) := by rfl

/-- The rescaled velocity `x ↦ ℓ u(t, ℓ⁻¹ x)`. -/
@[expose] def velocity (ell : ℝ) (u : ℝ × E → E) (q : ℝ × E) : E :=
  ell • u (coordinates ell q)

/-- The rescaled pressure `x ↦ ℓ² p(t, ℓ⁻¹ x)`. -/
@[expose] def pressure (ell : ℝ) (p : ℝ × E → ℝ) (q : ℝ × E) : ℝ :=
  ell^2*p (coordinates ell q)

omit [CompleteSpace E] in
/-- Chain rule for the rescaled velocity: its space-time derivative at `q` is `ℓ Du(q') ∘ Φ`, where
`Φ` is `coordinates ℓ` and `q' = Φ q`. -/
theorem velocity_hasFDerivAt (ell : ℝ) (u : ℝ × E → E) (q : ℝ × E)
    (hu : DifferentiableAt ℝ u (coordinates ell q)) :
    HasFDerivAt (velocity ell u)
      (ell • (fderiv ℝ u (coordinates ell q)).comp (coordinates ell)) q := by
  have hc : HasFDerivAt (coordinates ell : ℝ × E → ℝ × E) (coordinates ell) q :=
    (coordinates (E := E) ell).hasFDerivAt
  exact (hu.hasFDerivAt.comp q hc).const_smul ell

/-- The spatial gradient of the rescaled pressure is `ℓ (∇p)(t, ℓ⁻¹ x)`. -/
theorem pressure_gradient (ell : ℝ) (hell : ell ≠ 0) (p : ℝ × E → ℝ) (q : ℝ × E)
    (hp : DifferentiableAt ℝ (fun y ↦ p (q.1, y)) (ell⁻¹ • q.2)) :
    ∇ (fun y ↦ pressure ell p (q.1,y)) q.2 =
      ell • ∇ (fun y ↦ p (q.1,y)) (ell⁻¹ • q.2) := by
  have hs :=
      (hp.hasFDerivAt.comp q.2 (ell⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt).const_smul
      (ell ^ 2)
  change HasFDerivAt (fun y ↦ ell^2 • p (q.1,ell⁻¹ • y)) _ q.2 at hs
  apply ext_inner_right ℝ
  intro v
  change inner ℝ (∇ (fun y ↦ ell^2 • p (q.1,ell⁻¹ • y)) q.2) v = _
  rw [inner_gradient_left,real_inner_smul_left,inner_gradient_left,hs.fderiv]
  simp only [smul_apply,comp_apply,id_apply,map_smul,smul_eq_mul]
  field_simp [hell]

/-- The Euler momentum residual transforms by the factor `ℓ`: `R[ℓ u(·, ·/ℓ), ℓ² p(·, ·/ℓ)](t, x) =
ℓ R[u, p](t, x/ℓ)`. -/
theorem momentumResidual_eq (ell : ℝ) (hell : ell ≠ 0)
    (u : ℝ × E → E) (p : ℝ × E → ℝ) (q : ℝ × E)
    (hu : DifferentiableAt ℝ u (coordinates ell q))
    (hp : DifferentiableAt ℝ (fun y ↦ p (q.1, y)) (ell⁻¹ • q.2)) :
    momentumResidual (velocity ell u) (pressure ell p) q =
      ell • momentumResidual u p (coordinates ell q) := by
  unfold momentumResidual
  rw [(velocity_hasFDerivAt ell u q hu).fderiv,pressure_gradient ell hell p q hp]
  simp only [smul_apply,comp_apply]
  have hd : coordinates ell ((1 : ℝ),velocity ell u q) = (1,u (coordinates ell q)) := by
    simp only [coordinates_apply,velocity,smul_smul,inv_mul_cancel₀ hell,one_smul]
  rw [hd,← smul_add]
  rfl

/-- Spatial rescaling preserves solutions of the momentum equation pointwise. -/
theorem momentumResidual_zero (ell : ℝ) (hell : ell ≠ 0)
    (u : ℝ × E → E) (p : ℝ × E → ℝ) (q : ℝ × E)
    (hu : DifferentiableAt ℝ u (coordinates ell q))
    (hp : DifferentiableAt ℝ (fun y ↦ p (q.1, y)) (ell⁻¹ • q.2))
    (hEuler : momentumResidual u p (coordinates ell q) = 0) :
    momentumResidual (velocity ell u) (pressure ell p) q=0 := by
  rw [momentumResidual_eq ell hell u p q hu hp,hEuler,smul_zero]

omit [CompleteSpace E] in
/-- The spatial derivative of the rescaled velocity at `x` equals the spatial derivative of `u` at
`ℓ⁻¹ x`: the factor `ℓ` in front cancels the chain-rule factor `ℓ⁻¹`, so velocity gradients are
scale invariant. -/
theorem spatial_derivative (ell : ℝ) (hell : ell ≠ 0)
    (u : ℝ × E → E) (t : ℝ) (x : E)
    (hu : DifferentiableAt ℝ (fun y ↦ u (t, y)) (ell⁻¹ • x)) :
    fderiv ℝ (fun y ↦ velocity ell u (t,y)) x =
      fderiv ℝ (fun y ↦ u (t,y)) (ell⁻¹ • x) := by
  have hd := (hu.hasFDerivAt.comp x (ell⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt).const_smul ell
  change HasFDerivAt (fun y ↦ velocity ell u (t,y)) _ x at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply,comp_apply,id_apply,map_smul,smul_smul,mul_inv_cancel₀ hell,one_smul]

end Euler.SpatialRescaling
