/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Scaling.EulerSpatialRescaling

/-!
# Time and amplitude rescaling of Euler solutions

For `ε > 0` the map `u ↦ ε⁻¹ u(t/ε, x)`, `p ↦ ε⁻² p(t/ε, x)` sends solutions of the unforced Euler
equations to solutions: a solution on `[0, 1]` starting from `ε u₀` becomes a solution on `[0, ε]`
starting from `u₀`. `Euler.TimeRescaling.momentumResidual_eq` shows that the momentum residual
picks up the factor `ε⁻²`. The construction uses this for the local solution of a static datum:
`Euler.Construction.Static.Euler.Correction` solves Euler on `[0, 1]` from the datum scaled by a
small amplitude `ε`, and `Euler.Construction.Static.Euler.Solution` rescales that solution to
`[0, ε]`, which gives the base solution of §5.1. `Euler.TimeRescaling.timeMap` is the
reparametrization `[0, ε] → [0, 1]` used to transport smooth time fields
(`Euler.Analysis.Smooth.TimeField.Amplitude.Scaling`). The endpoint argument of §6.3 rescales by
`u ↦ c u(c t, x)` instead; that scaling acts on smooth `L²` paths and is
`EulerOrdinarySobolev.Evolution.rescale` in `Euler.LocalTheory.Evolution.Rescaling`.

## Main definitions

* `Euler.TimeRescaling.velocity`: the rescaled velocity `ε⁻¹ u(t/ε, x)`
* `Euler.TimeRescaling.pressure`: the rescaled pressure `ε⁻² p(t/ε, x)`
* `Euler.TimeRescaling.timeMap`: the map `t ↦ t/ε` from `[0, ε]` to `[0, 1]`

## Main results

* `Euler.TimeRescaling.momentumResidual_eq`: the momentum residual of the rescaled pair
* `Euler.TimeRescaling.momentumResidual_zero`: the rescaled pair solves the momentum equation
  where the original pair does

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 and 20.
-/

public section

noncomputable section

namespace Euler.TimeRescaling

open Set ContinuousLinearMap InnerProductSpace Euler.Lagrangian
open scoped Gradient

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The space-time change of variables `(t, x) ↦ (ε⁻¹ t, x)`. -/
@[expose] def coordinates (ε : ℝ) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  ((ε⁻¹ • ContinuousLinearMap.id ℝ ℝ).comp (fst ℝ ℝ E)).prod (snd ℝ ℝ E)

omit [CompleteSpace E] in
/-- The time rescaling sends `(t, x)` to `(ε⁻¹ t, x)`. -/
@[simp] theorem coordinates_apply (ε : ℝ) (q : ℝ × E) :
    coordinates ε q=(ε⁻¹*q.1,q.2) := by rfl

/-- The rescaled velocity `(t, x) ↦ ε⁻¹ u(ε⁻¹ t, x)`. -/
@[expose] def velocity (ε : ℝ) (u : ℝ × E → E) (q : ℝ × E) : E :=
  ε⁻¹ • u (coordinates ε q)

/-- The rescaled pressure `(t, x) ↦ ε⁻² p(ε⁻¹ t, x)`. -/
@[expose] def pressure (ε : ℝ) (p : ℝ × E → ℝ) (q : ℝ × E) : ℝ :=
  (ε⁻¹)^2*p (coordinates ε q)

omit [CompleteSpace E] in
/-- Chain rule for the rescaled velocity: its space-time derivative at `q` is `ε⁻¹ Du(q') ∘ Φ`,
where `Φ` is `coordinates ε` and `q' = Φ q`. -/
theorem velocity_hasFDerivAt (ε : ℝ) (u : ℝ × E → E) (q : ℝ × E)
    (hu : DifferentiableAt ℝ u (coordinates ε q)) :
    HasFDerivAt (velocity ε u)
      (ε⁻¹ • (fderiv ℝ u (coordinates ε q)).comp (coordinates ε)) q :=
  (hu.hasFDerivAt.comp q (coordinates (E := E) ε).hasFDerivAt).const_smul ε⁻¹

/-- The spatial gradient of the rescaled pressure is `ε⁻² (∇p)(ε⁻¹ t, x)`. -/
theorem pressure_gradient (ε : ℝ) (p : ℝ × E → ℝ) (q : ℝ × E)
    (hp : DifferentiableAt ℝ (fun y ↦ p (ε⁻¹ * q.1, y)) q.2) :
    ∇ (fun y ↦ pressure ε p (q.1,y)) q.2 =
      (ε⁻¹)^2 • ∇ (fun y ↦ p (ε⁻¹*q.1,y)) q.2 := by
  have hs := hp.hasFDerivAt.const_smul ((ε⁻¹)^2)
  change HasFDerivAt (fun y ↦ (ε⁻¹)^2 • p (ε⁻¹*q.1,y)) _ q.2 at hs
  apply ext_inner_right ℝ
  intro v
  change inner ℝ (∇ (fun y ↦ (ε⁻¹)^2 • p (ε⁻¹*q.1,y)) q.2) v = _
  rw [inner_gradient_left,real_inner_smul_left,inner_gradient_left,hs.fderiv]
  rfl

/-- The Euler momentum residual transforms by the factor `ε⁻²`: `R[ε⁻¹ u(·/ε, ·), ε⁻² p(·/ε, ·)](t,
x) = ε⁻² R[u, p](t/ε, x)`. -/
private theorem momentumResidual_eq (ε : ℝ) (u : ℝ × E → E) (p : ℝ × E → ℝ) (q : ℝ × E)
    (hu : DifferentiableAt ℝ u (coordinates ε q))
    (hp : DifferentiableAt ℝ (fun y ↦ p (ε⁻¹ * q.1, y)) q.2) :
    momentumResidual (velocity ε u) (pressure ε p) q =
      (ε⁻¹)^2 • momentumResidual u p (coordinates ε q) := by
  unfold momentumResidual
  rw [(velocity_hasFDerivAt ε u q hu).fderiv,pressure_gradient ε p q hp]
  simp only [smul_apply,comp_apply]
  have hd : coordinates ε ((1 : ℝ),velocity ε u q) =
      ε⁻¹ • (1,u (coordinates ε q)) := by rfl
  rw [hd,map_smul,smul_smul,← pow_two,← smul_add]
  rfl

/-- Time rescaling preserves solutions of the momentum equation pointwise. -/
theorem momentumResidual_zero (ε : ℝ) (u : ℝ × E → E) (p : ℝ × E → ℝ) (q : ℝ × E)
    (hu : DifferentiableAt ℝ u (coordinates ε q))
    (hp : DifferentiableAt ℝ (fun y ↦ p (ε⁻¹ * q.1, y)) q.2)
    (he : momentumResidual u p (coordinates ε q) = 0) :
    momentumResidual (velocity ε u) (pressure ε p) q=0 := by
  rw [momentumResidual_eq ε u p q hu hp,he,smul_zero]

omit [CompleteSpace E] in
/-- The spatial derivative of the rescaled velocity is `ε⁻¹` times the spatial derivative of `u` at
the rescaled time. -/
theorem spatial_derivative (ε : ℝ) (u : ℝ × E → E) (t : ℝ) (x : E)
    (hu : DifferentiableAt ℝ (fun y ↦ u (ε⁻¹ * t, y)) x) :
    fderiv ℝ (fun y ↦ velocity ε u (t,y)) x =
      ε⁻¹ • fderiv ℝ (fun y ↦ u (ε⁻¹*t,y)) x :=
  (hu.hasFDerivAt.const_smul ε⁻¹).fderiv

/-- The affine reparametrization `t ↦ t/ε` of `[0, ε]` onto `[0, 1]`, as a continuous map. -/
@[expose] def timeMap (ε : ℝ) (hε : 0 < ε) : C(Icc (0 : ℝ) ε,Icc (0 : ℝ) 1) where
  toFun t := ⟨t/ε,div_nonneg t.property.1 hε.le,(div_le_one hε).mpr t.property.2⟩
  continuous_toFun := (continuous_subtype_val.div_const ε).subtype_mk _

/-- The reparametrization sends the open interval `(0, ε)` into `(0, 1)`. -/
theorem scaled_time_interior (ε : ℝ) (hε : 0 < ε) (t : ℝ) (ht : t ∈ Ioo 0 ε) :
    ε⁻¹*t ∈ Ioo (0 : ℝ) 1 := by
  rw [mul_comm,← div_eq_mul_inv]
  exact ⟨div_pos ht.1 hε,(div_lt_one hε).mpr ht.2⟩

end Euler.TimeRescaling
