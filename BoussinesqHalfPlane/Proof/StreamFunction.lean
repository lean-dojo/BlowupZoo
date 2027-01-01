/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.SmoothLimit
import PDE.Fluid.Incompressible.StreamFunction

/-!
# Stream functions of planar divergence-free fields

Let (u, v) be a smooth divergence-free field on the plane. The one-form v dx - u dy is closed, so it
has a smooth primitive ψ, normalised to vanish at the origin (`exists_potential`). Then (u, v) =
(-∂₂ψ, ∂₁ψ) and -Δψ = ∂₂u - ∂₁v, the clockwise vorticity (`Potential.negative_laplacian`). If v
vanishes on the horizontal axis, so does ψ (`Potential.wall`). The statements are transferred to the
Euclidean plane by the measure-preserving coordinate map `coords` (`exists_euclid`,
`Potential.poisson`), together with square integrability of the reconstructed velocity
(`Potential.energy`). Nothing in this module depends on the construction of the solution.
-/

namespace BoussinesqWholePlane.Stream

noncomputable section

open Set

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first coordinate vector of `E`: the vector whose coordinates under the linear equivalence `e
: E ≃ ℝ × ℝ` are `(1, 0)`. -/
def X (e : E ≃L[ℝ] ℝ × ℝ) := e.symm (1,0)

/-- The second coordinate vector of `E`: the vector whose coordinates under the linear equivalence
`e : E ≃ ℝ × ℝ` are `(0, 1)`. -/
def Y (e : E ≃L[ℝ] ℝ × ℝ) := e.symm (0,1)

/-- The directional derivative of `f` at `x` in the direction `v`: the Fréchet derivative of `f` at
`x` applied to `v`. It is zero where `f` is not differentiable. -/
def D (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v

/-- The one-form `v dx - u dy` of the planar field `(u, v)`, in the linear coordinates `(x, y) = e
p` on `E`: a function of the point `p` with values in the continuous linear functionals on `E`. -/
def oneForm (e : E ≃L[ℝ] ℝ × ℝ) (u v : E → ℝ) (p : E) : E →L[ℝ] ℝ :=
  v p • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.toContinuousLinearMap) -
    u p • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.toContinuousLinearMap)

variable {e : E ≃L[ℝ] ℝ × ℝ} {u v ψ : E → ℝ}

/-- The one-form `v dx - u dy` at the point `p` applied to the vector `q` is `v(p) q₁ - u(p) q₂`,
where `(q₁, q₂) = e q`. -/
lemma oneForm_apply (e : E ≃L[ℝ] ℝ × ℝ) (u v : E → ℝ) (p q : E) :
    oneForm e u v p q = v p * (e q).1 - u p * (e q).2 := rfl

/-- If `u` and `v` are `C^∞`, then the one-form `v dx - u dy` is `C^∞`. -/
lemma smooth_form (e : E ≃L[ℝ] ℝ × ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (oneForm e u v) :=
  (hv.smul contDiff_const).sub (hu.smul contDiff_const)

/-- For `C^∞` functions `u`, `v`, the derivative of the one-form `v dx - u dy` at `p` in the
direction `a`, applied to the vector `b`, is `(∂ₐv)(p) b₁ - (∂ₐu)(p) b₂`, where `(b₁, b₂) = e b`. -/
lemma form_derivative (e : E ≃L[ℝ] ℝ × ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (p a b : E) :
    fderiv ℝ (oneForm e u v) p a b =
      D a v p * (e b).1 - D a u p * (e b).2 := by
  have t := ((hv.differentiable (by simp) p).hasFDerivAt.smul_const
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.toContinuousLinearMap)).sub
    ((hu.differentiable (by simp) p).hasFDerivAt.smul_const
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.toContinuousLinearMap))
  exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L a b) t.fderiv

/-- Every vector `a` of `E` is the combination `a₁ X + a₂ Y` of the coordinate vectors, where `(a₁,
a₂) = e a`. -/
lemma expand (e : E ≃L[ℝ] ℝ × ℝ) (a : E) :
    a = (e a).1 • X e + (e a).2 • Y e := by
  apply e.injective
  simp [X,Y]

/-- The directional derivative of `u` in the direction `a` is `a₁ ∂_X u + a₂ ∂_Y u`, where `(a₁, a₂)
= e a`. No differentiability is needed, since the Fréchet derivative is a linear map in every
case. -/
lemma D_expand (e : E ≃L[ℝ] ℝ × ℝ) (u : E → ℝ) (p a : E) :
    D a u p = (e a).1 * D (X e) u p + (e a).2 * D (Y e) u p := by
  unfold D
  conv_lhs => rw [expand e a]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

/-- If `u` and `v` are `C^∞` and `∂_X u + ∂_Y v = 0` everywhere, then the derivative of the one-form
`v dx - u dy` at every point is a symmetric bilinear form. This says that the one-form is closed. -/
lemma symm_form (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : ∀ p, D (X e) u p + D (Y e) v p = 0) (p a b : E) :
    fderiv ℝ (oneForm e u v) p a b = fderiv ℝ (oneForm e u v) p b a := by
  rw [form_derivative e hu hv,form_derivative e hu hv,
    D_expand e v p a,D_expand e u p a,D_expand e v p b,D_expand e u p b]
  linear_combination ((e a).2 * (e b).1 - (e a).1 * (e b).2) * h p

/-- `Potential e u v ψ` says that `ψ` is the normalised stream function of the planar field `(u,
v)`: it is `C^∞`, vanishes at the origin, and has the differential `dψ = v dx - u dy`. Consequently
`(u, v) = (-∂_Y ψ, ∂_X ψ)` (`Potential.dx`, `Potential.dy`). -/
structure Potential (e : E ≃L[ℝ] ℝ × ℝ) (u v ψ : E → ℝ) : Prop where
  /-- The stream function is of class `C^∞`. -/
  smooth : ContDiff ℝ ∞ ψ
  /-- The stream function vanishes at the origin. -/
  base : ψ 0 = 0
  /-- At every point `p` the derivative of `ψ` is the one-form `v dx - u dy` at `p`. -/
  form : ∀ p, HasFDerivAt ψ (oneForm e u v p) p

/-- Every `C^∞` field `(u, v)` with `∂_X u + ∂_Y v = 0` everywhere has a normalised stream function
`ψ`. It is a primitive of the closed one-form `v dx - u dy` on the whole space, shifted by a
constant so that `ψ(0) = 0`. -/
theorem exists_potential (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : ∀ p, D (X e) u p + D (Y e) v p = 0) :
    ∃ ψ, Potential e u v ψ := by
  have w := smooth_form e hu hv
  obtain ⟨f,q⟩ := (convex_univ : Convex ℝ (univ : Set E)
    ).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (w.differentiable (by simp)).differentiableOn
    (fun x _ => symm_form hu hv h x)
  let g := fun x => f x - f 0
  have a (p : E) : HasFDerivAt g (oneForm e u v p) p := (q p (mem_univ _)).sub_const _
  refine ⟨g,?_,sub_self _,a⟩
  apply contDiff_infty_iff_fderiv.mpr
  refine ⟨fun x => (a x).differentiableAt,?_⟩
  rwa [show fderiv ℝ g = oneForm e u v from funext fun p => (a p).fderiv]

namespace Potential

variable (k : Potential e u v ψ)

include k

/-- The first partial derivative of the stream function is the second velocity component: `∂_X ψ =
v`. -/
lemma dx : D (X e) ψ = v := by
  funext p
  simp [D,(k.form p).fderiv,oneForm_apply,X]

/-- The second partial derivative of the stream function is minus the first velocity component: `∂_Y
ψ = -u`. -/
lemma dy : D (Y e) ψ = -u := by
  funext p
  simp [D,(k.form p).fderiv,oneForm_apply,Y]

/-- At every point, `-(∂_X ∂_X ψ + ∂_Y ∂_Y ψ) = ∂_Y u - ∂_X v`: minus the Laplacian of the stream
function is the clockwise vorticity of `(u, v)`. -/
lemma negative_laplacian (p : E) :
    -(D (X e) (D (X e) ψ) p + D (Y e) (D (Y e) ψ) p) =
    D (Y e) u p - D (X e) v p := by
  rw [k.dx,k.dy]
  unfold D
  rw [fderiv_neg]
  simp
  ring

/-- If the second velocity component `v` vanishes on the horizontal axis, that is, at every point
with coordinates `(r, 0)`, then the stream function vanishes there too: its derivative along the
axis is `v`, and it is zero at the origin. -/
lemma wall (b : ∀ r : ℝ, v (e.symm (r,0)) = 0) (r : ℝ) : ψ (e.symm (r,0)) = 0 := by
  let f := fun t : ℝ => ψ (t • X e)
  have a (t : ℝ) : HasDerivAt f 0 t := by
    have m := (k.form (t • X e)).comp_hasDerivAt t ((hasDerivAt_id' t).smul_const (X e))
    have z : t • X e = e.symm (t,0) := by simp [X,← map_smul]
    have q : oneForm e u v (t • X e) ((1:ℝ) • X e) = 0 := by
      rw [one_smul,oneForm_apply,z,b]
      simp [X]
    rw [q] at m
    exact m
  have y := is_const_of_deriv_eq_zero (fun t => (a t).differentiableAt)
    (fun t => (a t).deriv) r 0
  have z : r • X e = e.symm (r,0) := by simp [X,← map_smul]
  change ψ (r • X e) = ψ ((0:ℝ) • X e) at y
  rwa [z,zero_smul,k.base] at y

end Potential

end

end BoussinesqWholePlane.Stream

namespace BoussinesqWholePlane.Stream

noncomputable section

open MeasureTheory Set VectorForm

open scoped ContDiff

/-- The first coordinate vector for `coords` is the first standard basis vector `VectorForm.axis 0`
of the Euclidean plane. -/
lemma axis_zero : X coords = VectorForm.axis 0 := by
  apply coords.injective
  rw [X,coords.apply_symm_apply,coords_pair]
  simp [VectorForm.axis]

/-- The second coordinate vector for `coords` is the second standard basis vector `VectorForm.axis
1` of the Euclidean plane. -/
lemma axis_one : Y coords = VectorForm.axis 1 := by
  apply coords.injective
  rw [Y,coords.apply_symm_apply,coords_pair]
  simp [VectorForm.axis]

/-- The point of the Euclidean plane with coordinates `(r, 0)` is the vector `![r, 0]`. -/
lemma coords_horizontal (r : ℝ) :
    coords.symm (r,0) = WithLp.toLp 2 ![r,0] := by
  apply coords.injective
  rw [coords.apply_symm_apply,coords_pair]
  rfl

/-- For a `C^∞` function `f` on `ℝ × ℝ`, the derivative of `f ∘ coords` at `x` in the direction `a`
is the derivative of `f` at `coords x` in the direction `coords a`. -/
lemma coordinate_deriv {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ f) (a x : VectorForm.E) :
    D a (f ∘ coords) x = D (coords a) f (coords x) := by
  have w := ((h.differentiable (by simp) (coords x)).hasFDerivAt).comp x
    coords.toContinuousLinearMap.hasFDerivAt
  unfold D
  rw [w.fderiv]
  rfl

variable {u v : ℝ × ℝ → ℝ} {ψ : VectorForm.E → ℝ}

/-- Let `u`, `v` be `C^∞` functions on `ℝ × ℝ` with `∂₁u + ∂₂v = 0` everywhere. Then the field `(u,
v)`, transported to the Euclidean plane by `coords`, has a normalised stream function there. -/
theorem exists_euclid (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : ∀ p, D (1,0) u p + D (0,1) v p = 0) :
    ∃ ψ, Potential coords (u ∘ coords) (v ∘ coords) ψ := by
  apply exists_potential (hu.comp coords.contDiff) (hv.comp coords.contDiff)
  intro x
  rw [coordinate_deriv hu,coordinate_deriv hv,X,Y,coords.apply_symm_apply,coords.apply_symm_apply]
  exact h (coords x)

namespace Potential

variable (k : Potential coords (u ∘ coords) (v ∘ coords) ψ)

include k

/-- If `ψ` is the normalised stream function of `(u, v)` transported by `coords`, then its
velocity `(-∂₂ψ, ∂₁ψ)` at `p` is the vector with coordinates `(u, v)` at `coords p`. -/
lemma velocity (p : VectorForm.E) :
    IncompressibleFlow.planarStreamVelocity ψ p = coords.symm (u (coords p),v (coords p)) := by
  apply coords.injective
  rw [coords.apply_symm_apply]
  change coords (WithLp.toLp 2 ![- D (VectorForm.axis 1) ψ p, D (VectorForm.axis 0) ψ p]) = _
  rw [coords_pair,← axis_zero,← axis_one,k.dx,k.dy]
  change (- -u (coords p),v (coords p)) = _
  rw [neg_neg]

/-- Let `ψ` be the normalised stream function of `(u, v)` transported by `coords`. If `v (r, 0) = 0`
for every `r`, then `ψ` vanishes at every point `![r, 0]` of the horizontal axis. -/
lemma boundary (b : ∀ r : ℝ, v (r,0) = 0) (r : ℝ) : ψ (WithLp.toLp 2 ![r,0]) = 0 := by
  rw [← coords_horizontal]
  exact k.wall (fun s => by rw [Function.comp_apply,coords.apply_symm_apply,b]) r

/-- Let `ψ` be the normalised stream function of the `C^∞` field `(u, v)` transported by `coords`.
Then minus the sum of the two pure second derivatives of `ψ` at `p` is `∂₂u - ∂₁v` at `coords p`,
the clockwise vorticity. -/
lemma poisson (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (p : VectorForm.E) :
    -(∑ i : Fin 2, D (VectorForm.axis i) (D (VectorForm.axis i) ψ) p) =
      D (0,1) u (coords p) - D (1,0) v (coords p) := by
  rw [Fin.sum_univ_two,← axis_zero,← axis_one,k.negative_laplacian,
    coordinate_deriv hu,coordinate_deriv hv,X,Y,coords.apply_symm_apply,coords.apply_symm_apply]

/-- Let `ψ` be the normalised stream function of the `C^∞` field `(u, v)` transported by `coords`.
If `u²` and `v²` are integrable over the plane, then the velocity `(-∂₂ψ, ∂₁ψ)` is square
integrable over every subset `S` of the Euclidean plane. -/
lemma energy (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (a : Integrable (fun x => u x ^ 2) volume) (b : Integrable (fun x => v x ^ 2) volume)
    (S : Set VectorForm.E) :
    MemLp (IncompressibleFlow.planarStreamVelocity ψ) 2 (volume.restrict S) := by
  have c : Continuous (IncompressibleFlow.planarStreamVelocity ψ) := by
    rw [show IncompressibleFlow.planarStreamVelocity ψ = _ from funext k.velocity]
    exact coords.symm.continuous.comp ((hu.continuous.comp coords.continuous).prodMk
      (hv.continuous.comp coords.continuous))
  apply MemLp.mono_measure (Measure.restrict_le_self)
  apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
  have l := coords_vol.integrable_comp_of_integrable (a.add b)
  refine l.congr <| Filter.Eventually.of_forall fun p => ?_
  have q : (IncompressibleFlow.planarStreamVelocity ψ p 0,
      IncompressibleFlow.planarStreamVelocity ψ p 1) = (u (coords p),v (coords p)) := by
    rw [← coords_pair,k.velocity,coords.apply_symm_apply]
  have f0 : (IncompressibleFlow.planarStreamVelocity ψ p) 0 = u (coords p) := congrArg Prod.fst q
  have f1 : (IncompressibleFlow.planarStreamVelocity ψ p) 1 = v (coords p) := congrArg Prod.snd q
  simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,f0,f1]

end Potential

end

end BoussinesqWholePlane.Stream
