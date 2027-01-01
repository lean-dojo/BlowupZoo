/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Fiber
import BoussinesqWholePlane.Proof.JacobiGevrey

/-! # Leray projection, multiplication operators and time rates on the plane

Hilbert-space treatment of the pressure for the whole-plane problem, together with the
operator and regularity classes used for the linearized equations. Everything lives on
`H = L²(ℝ²)` and `HV = L²(ℝ²; ℝ²)`, parametrised by "independent phases" `p : P` through a
linear map `ι : Plane → P` (physical translations act along `ι`).

The solenoidal space `free` is the orthogonal complement of the gradients, where derivatives are
strong `L²` derivatives of translations (`Along`); no pressure gauge and no density theorem is
used. Integration by parts (`Along.integrate`) recovers the classical divergence and curl
equations for smooth translation-equivariant families (`divergence`, `curl`). Coefficient
matrices of bounded continuous functions act by genuine pointwise multiplication on `HV`
(`op`), with adjoint, lower-bound and sign estimates, and commute with translations in the
expected way. `Rate` is the integrated form of a time derivative on `[0,T]` and is transported
from `L²`-valued families to their continuous representatives.

## Main definitions

* `Along`, `gradients`, `free`, `Sol`: strong directional derivative, gradient fields, the
  solenoidal subspace and its subtype.
* `Detect`, `Family`: a norm-detecting family of linear maps and a uniformly bounded family of
  smooth maps, used to lift smoothness and Gevrey bounds (`Detect.lift`).
* `Coeff`, `Layer`, `act`, `multiply`, `op`, `restrictSol`: bounded continuous coefficients and
  the multiplication operators they define.
* `Energy`, `Mult`: the `L²` (energy) and sup-norm (multiplier) Gevrey classes of a field.
* `Rate`, `contPath`, `endpointMap`: time derivative in integrated form.
* `High`: a Gevrey bound on derivatives of positive order only.

## Main results

* `divergence_H`, `curl_H`, `divergence`, `curl`: membership in `free` (resp. `freeᗮ`) gives
  the divergence (resp. curl) equation.
* `commute`: the Leray projection commutes with translations.
* `op_norm`, `op_pair`, `restrictSol_adj`, `lower_op`, `pressure_op`: norm, transpose, adjoint,
  coercivity and sign estimates for matrix multiplication.
* `Energy.mul`, `Energy.embed`, `Energy.uniform`: products and passage from `Energy` to `Mult`.
* `Rate.graph`, `Rate.layer`: time rates pass from `L²` classes to physical values.

Companion: "Removing pressure in the whole-plane Hilbert space" (p. 10), "Why the linearization
has a useful sign" (p. 11, `pressure_op`), "Two estimates for the same field" (p. 13, `Energy`,
`Mult`), and the cofactor matrix `cof` of "The material equations" (p. 9). -/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- The Hilbert space `L²(ℝ²; ℝ²)` of square-integrable vector fields on the plane, realised as
the `L²` product of two copies of `H = L²(ℝ²)` (so `‖x‖² = ‖x.fst‖² + ‖x.snd‖²`). -/
abbrev HV := VectorL2
/-- The vector field in `HV` with first component `u` and second component `v`. -/
def vector (u v : H) : HV := WithLp.toLp 2 (u,v)

/-- The first component of `vector u v` is `u`. -/
@[simp] lemma vector_x (u v : H) : (vector u v).fst = u := rfl
/-- The second component of `vector u v` is `v`. -/
@[simp] lemma vector_y (u v : H) : (vector u v).snd = v := rfl

/-- The inner product of `HV` is the sum of the `L²` inner products of the two components:
`⟪x,y⟫ = ⟪x.fst,y.fst⟫ + ⟪x.snd,y.snd⟫`. This is `WithLp.prod_inner_apply` specialized to `HV`. -/
lemma dot (x y : HV) : ⟪x,y⟫ = ⟪x.fst,y.fst⟫ + ⟪x.snd,y.snd⟫ :=
  WithLp.prod_inner_apply _ _

/-- The first coordinate direction `(1,0)` of the plane. -/
def ex : Plane := (1,0)
/-- The second coordinate direction `(0,1)` of the plane. -/
def ey : Plane := (0,1)

/-- `Along a u d` says that `d ∈ L²(ℝ²)` is the strong directional derivative of `u ∈ L²(ℝ²)`
in the direction `a`: the curve `t ↦ shift (t • a) u` (that is, `x ↦ u (x + t a)`) is
differentiable in `L²` norm at `t = 0` with derivative `d`. -/
def Along (a : Plane) (u d : H) : Prop :=
  HasDerivAt (fun t : ℝ => shift (t • a) u) d 0

namespace Along
variable {a : Plane} {u v g h : H}

/-- The zero function has strong derivative zero in every direction `a`. -/
lemma zero (a : Plane) : Along a 0 0 := by
  simp only [Along,map_zero]
  exact hasDerivAt_const _ _

/-- Strong directional derivatives add: if `g`, `h` are the derivatives of `u`, `v` along `a`,
then `g + h` is the derivative of `u + v` along `a`. -/
lemma add (e : Along a u g) (f : Along a v h) : Along a (u+v) (g+h) := by
  simp only [Along,map_add]
  exact HasDerivAt.add e f

/-- Strong directional derivatives are homogeneous: if `g` is the derivative of `u` along `a`,
then `r • g` is the derivative of `r • u` along `a`, for every real `r`. -/
lemma scale (e : Along a u g) (r : ℝ) : Along a (r • u) (r • g) := by
  simp only [Along,map_smul]
  exact HasDerivAt.const_smul r e

/-- Strong directional derivatives commute with translations: if `g` is the derivative of `u`
along `a`, then `shift z g` is the derivative of `shift z u` along `a`, for every `z`. -/
lemma move (e : Along a u g) (z : Plane) :
    Along a (shift z u) (shift z g) := by
  have f := (shift z).hasFDerivAt.comp_hasDerivAt 0 e
  unfold Along
  simp only [Function.comp_def,← shift_add,add_comm z] at f
  simp only [← shift_add]
  exact f

/-- Integration by parts in `L²(ℝ²)`: if `g` and `h` are the strong derivatives of `u` and `v`
along the same direction `a`, then `⟪u,h⟫ + ⟪g,v⟫ = 0`. It follows by differentiating the
translation-invariant pairing `⟪shift (t • a) u, shift (t • a) v⟫ = ⟪u,v⟫` at `t = 0`. -/
lemma integrate (e : Along a u g) (f : Along a v h) :
    ⟪u,h⟫ + ⟪g,v⟫ = 0 := by
  have d := HasDerivAt.inner ℝ e f
  simp only [zero_smul,shift_zero,shift_pair] at d
  exact d.unique (hasDerivAt_const _ _)

end Along

/-- The subspace of gradient fields in `HV`: all `x` for which some `v ∈ L²(ℝ²)` has strong
`L²` derivatives `x.fst` along `ex` and `x.snd` along `ey` (in the sense of `Along`), i.e.
`x = ∇v` with `v ∈ H¹`. No choice of pressure gauge enters this definition. -/
def gradients : Submodule ℝ HV where
  carrier := {x | ∃ v, Along ex v x.fst ∧ Along ey v x.snd}
  zero_mem' := ⟨0,Along.zero _,Along.zero _⟩
  add_mem' := by
    rintro x y ⟨u,a,b⟩ ⟨v,c,d⟩
    exact ⟨_,a.add c,b.add d⟩
  smul_mem' := by
    rintro r x ⟨u,a,b⟩
    exact ⟨_,a.scale r,b.scale r⟩

/-- The solenoidal (weakly divergence-free) subspace of `HV`: the orthogonal complement of
`gradients`. A field `x` lies in `free` iff `⟪x.fst,∂ₓv⟫ + ⟪x.snd,∂ᵧv⟫ = 0` for every `v` having
strong `L²` derivatives in both coordinate directions. -/
def free : Submodule ℝ HV := gradientsᗮ

/-- The solenoidal subspace `free` is complete, being an orthogonal complement and hence closed
in the Hilbert space `HV`. -/
instance : CompleteSpace free :=
  (gradients.isClosed_orthogonal.isComplete).completeSpace_coe

/-- The Hilbert space of solenoidal vector fields: the subspace `free` as a type. -/
abbrev Sol := ↥free

/-- If `a` and `b` are the strong derivatives of `u` along `ex` and `ey`, then the gradient
`(a,b)` is orthogonal to the solenoidal space: `vector a b ∈ freeᗮ`. -/
lemma grad_mem {u a b : H} (x : Along ex u a) (y : Along ey u b) :
    vector a b ∈ freeᗮ := gradients.le_orthogonal_orthogonal ⟨u,x,y⟩

/-- Membership test for `free`: a field `x` is solenoidal as soon as
`⟪x.fst,a⟫ + ⟪x.snd,b⟫ = 0` for every `u` with strong derivatives `a` along `ex` and `b` along
`ey`. -/
lemma check_free {x : HV} (h : ∀ u a b, Along ex u a → Along ey u b →
    ⟪x.fst,a⟫ + ⟪x.snd,b⟫ = 0) : x ∈ free := by
  apply (gradients.mem_orthogonal' _).mpr
  rintro y ⟨u,a,b⟩
  rw [dot]
  exact h _ _ _ a b

/-- A field `(-a, b)` whose divergence `-∂ₓa + ∂ᵧb` vanishes in the strong sense is solenoidal:
if `a` has strong derivative `c` along `ex` and `b` has the same strong derivative `c` along
`ey`, then `vector (-a) b ∈ free`. In `Orbit.stream` it is applied with `a = ∂ᵧψ`, `b = ∂ₓψ`,
showing that a perpendicular gradient is solenoidal. -/
lemma stream_mem {a b c : H} (x : Along ex a c) (y : Along ey b c) :
    vector (-a) b ∈ free := by
  apply check_free
  intro u g f i j
  rw [vector_x,vector_y,inner_neg_left]
  linarith only [x.integrate i,y.integrate j]

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a smooth map `u : P → E`, the iterated directional derivative
`column v (column w u) p` (first along `w`, then along `v`) equals the second Fréchet
derivative `D²u(p)` applied to `v` and then `w`. -/
lemma column_next {u : P → E} (s : ContDiff ℝ ∞ u) (v w p : P) :
    column v (column w u) p = (fderiv ℝ (fderiv ℝ u) p v) w := by
  have a := (s.fderiv_right (m:=∞) (by simp)).differentiable (by simp) p
  have b := a.hasFDerivAt.clm_apply (hasFDerivAt_const w p (𝕜:=ℝ))
  unfold column
  rw [b.fderiv]
  simp

/-- Directional derivatives of a smooth map commute:
`column v (column w u) p = column w (column v u) p`. -/
lemma column_swap {u : P → E} (s : ContDiff ℝ ∞ u) (v w p : P) :
    column v (column w u) p = column w (column v u) p := by
  rw [column_next s,column_next s]
  exact (s.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- The directional derivative of a sum of smooth maps is the sum of the directional derivatives.
This is Mathlib's `fderiv_add` evaluated at `v`, stated for functions. -/
lemma column_add {u w : P → E} (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ w) (v : P) :
    column v (u+w) = column v u + column v w := by
  funext p
  simp [column,fderiv_add (a.differentiable (by simp) p) (b.differentiable (by simp) p)]

/-- The directional derivative of a difference of smooth maps is the difference of the directional
derivatives. This is Mathlib's `fderiv_sub` evaluated at `v`, stated for functions. -/
lemma column_sub {u w : P → E} (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ w) (v : P) :
    column v (u-w) = column v u - column v w := by
  funext p
  simp [column,fderiv_sub (a.differentiable (by simp) p) (b.differentiable (by simp) p)]

/-- Leibniz rule: for smooth maps `u`, `w` into a commutative normed algebra, the directional
derivative of the pointwise product is `column v u * w + u * column v w`. This is Mathlib's
`fderiv_mul` evaluated at `v`, stated for functions. -/
lemma column_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {u w : P → A}
    (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ w) (v : P) :
    column v (u*w) = column v u * w + u * column v w := by
  funext p
  simp [column,fderiv_mul (a.differentiable (by simp) p) (b.differentiable (by simp) p)]
  ring

/-- If a smooth map `u : P → E` intertwines the translation by `x` with a continuous linear map
`L`, i.e. `u (p + x) = L (u p)` for all `p`, then so does each directional derivative:
`column v u (p + x) = L (column v u p)`. -/
lemma column_move {u : P → E} (s : ContDiff ℝ ∞ u) {x : P} {L : Hom E E}
    (e : ∀ p, u (p+x)=L (u p)) (v p : P) :
    column v u (p+x) = L (column v u p) := by
  unfold column
  rw [← fderiv_comp_add_right,funext e]
  change fderiv ℝ (⇑L ∘ u) p v = _
  rw [(L.hasFDerivAt.comp p (s.differentiable (by simp) p).hasFDerivAt).fderiv]
  rfl

variable {ι : Hom Plane P} {u v : P → H}

/-- Every directional derivative `column w u` of a smooth translation orbit `u : P → L²(ℝ²)`
(`u (p + ι a) = shift a (u p)`) is again a translation orbit. -/
lemma Orbit.col (h : Orbit ι u) (s : ContDiff ℝ ∞ u) (w : P) :
    Orbit ι (column w u) := fun a => column_move s (h a) w

/-- For a smooth translation orbit `u`, the parameter derivative of `u` at `p` in the direction
`ι a` is the strong `L²` derivative of the class `u p` along the physical direction `a`. -/
lemma Orbit.along (h : Orbit ι u) (s : ContDiff ℝ ∞ u) (p : P) (a : Plane) :
    Along a (u p) (column (ι a) u p) := by
  have e : HasDerivAt (fun t : ℝ => u (p+t • (ι a))) (column (ι a) u p) 0 :=
    (s.differentiable (by simp) p).hasFDerivAt.hasLineDerivAt _
  simp_rw [← map_smul,h _ p] at e
  exact e

/-- For a smooth translation orbit `u`, the pair of parameter derivatives
`(∂_{ι ex} u, ∂_{ι ey} u)` at any `p` is a gradient, hence lies in `freeᗮ`. -/
lemma Orbit.grad (h : Orbit ι u) (s : ContDiff ℝ ∞ u) (p : P) :
    vector (column (ι ex) u p) (column (ι ey) u p) ∈ freeᗮ :=
  grad_mem (h.along s p ex) (h.along s p ey)

/-- For a smooth translation orbit `u`, the perpendicular gradient
`(-∂_{ι ey} u, ∂_{ι ex} u)` at any `p` is solenoidal (lies in `free`); this uses the symmetry
of second derivatives. -/
lemma Orbit.stream (h : Orbit ι u) (s : ContDiff ℝ ∞ u) (p : P) :
    vector (-(column (ι ey) u p)) (column (ι ex) u p) ∈ free := by
  apply stream_mem ((h.col s _).along (column_smooth s _) _ _)
  rw [column_swap s]
  exact (h.col s _).along (column_smooth s _) _ _

/-- The pointwise sum of two translation orbits (for the same `ι`) is a translation orbit. -/
lemma Orbit.add (c : Orbit ι u) (g : Orbit ι v) : Orbit ι (u+v) := by
  intro a p
  simp only [Pi.add_apply,c a p,g a p,map_add]

/-- The pointwise difference of two translation orbits (for the same `ι`) is a translation
orbit. -/
lemma Orbit.sub (c : Orbit ι u) (g : Orbit ι v) : Orbit ι (u-v) := by
  intro a p
  simp only [Pi.sub_apply,c a p,g a p,map_sub]

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Hom Plane P} {u v : P → H} {p : P}

/-- Divergence equation in `L²`: let `u, v : P → L²(ℝ²)` be smooth translation orbits along
`ι`. If the vector field `(u p, v p)` is solenoidal (in `free`), then
`∂_{ι ex} u (p) + ∂_{ι ey} v (p) = 0` in `L²(ℝ²)`. The proof tests against the gradient of the
divergence itself, so no density or distributional regularity theorem is needed. -/
theorem divergence_H (cu : Orbit ι u) (cv : Orbit ι v)
    (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v) (d : vector (u p) (v p) ∈ free) :
    column (ι ex) u p + column (ι ey) v p = 0 := by
  let g := column (ι ex) u + column (ι ey) v
  have a : Orbit ι g := (cu.col su _).add (cv.col sv _)
  have b : ContDiff ℝ ∞ g := (column_smooth su _).add (column_smooth sv _)
  have h := Submodule.inner_right_of_mem_orthogonal d (a.grad b p)
  rw [dot,vector_x,vector_x,vector_y,vector_y] at h
  have e : ⟪g p,g p⟫ = 0 := by
    change ⟪column (ι ex) u p + column (ι ey) v p, g p⟫ = _
    rw [inner_add_left]
    linarith only [h,(cu.along su p ex).integrate (a.along b p ex),
      (cv.along sv p ey).integrate (a.along b p ey)]
  exact inner_self_eq_zero.mp e

/-- Curl equation in `L²`: let `u, v : P → L²(ℝ²)` be smooth translation orbits along `ι`. If
the vector field `(u p, v p)` is orthogonal to the solenoidal space (in `freeᗮ`), then
`∂_{ι ex} v (p) - ∂_{ι ey} u (p) = 0` in `L²(ℝ²)`. The proof tests against the perpendicular
gradient of the curl itself. -/
theorem curl_H (cu : Orbit ι u) (cv : Orbit ι v)
    (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v) (d : vector (u p) (v p) ∈ freeᗮ) :
    column (ι ex) v p - column (ι ey) u p = 0 := by
  let g := column (ι ex) v - column (ι ey) u
  have a : Orbit ι g := (cv.col sv _).sub (cu.col su _)
  have b : ContDiff ℝ ∞ g := (column_smooth sv _).sub (column_smooth su _)
  have h := Submodule.inner_left_of_mem_orthogonal (a.stream b p) d
  rw [dot,vector_x,vector_x,vector_y,vector_y,inner_neg_right] at h
  have e : ⟪g p,g p⟫ = 0 := by
    change ⟪column (ι ex) v p - column (ι ey) u p, g p⟫ = _
    rw [inner_sub_left]
    linarith only [h,(cu.along su p ey).integrate (a.along b p ey),
      (cv.along sv p ex).integrate (a.along b p ex)]
  exact inner_self_eq_zero.mp e

/-- If the zero class of `L²(ℝ²)` is represented almost everywhere by `w ↦ a (p + ι w)` with
`a : P → ℝ` continuous, then `a p = 0`. This converts identities in `L²` into pointwise
identities for continuous representatives. The proof is `MeasureTheory.Measure.eq_of_ae_eq`
applied to the zero class. -/
lemma represents_zero {x : H} {a : P → ℝ}
    (e : ⇑x =ᵐ[volume] fun w => a (p+ι w)) (c : Continuous a) (h : x=0) :
    a p = 0 := by
  rw [h] at e
  have k := e.symm.trans (Lp.coeFn_zero _ _ _)
  have t := Measure.eq_of_ae_eq k (by fun_prop) (continuous_const (y:=(0:ℝ)))
  simpa using congrFun t 0

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Hom Plane P} {u v : P → H} {p : P} {a b : P → ℝ}

/-- If `a` represents `u` and `b` represents `v` along `ι` (that is,
`u p = (x ↦ a (p + ι x))` almost everywhere for every `p`), then `a + b` represents `u + v`. -/
lemma Represents.add (e : Represents ι u a) (k : Represents ι v b) :
    Represents ι (u+v) (a+b) :=
  fun q => (Lp.coeFn_add _ _).trans ((e q).add (k q))

/-- If `a` represents `u` and `b` represents `v` along `ι`, then `a - b` represents `u - v`. -/
lemma Represents.sub (e : Represents ι u a) (k : Represents ι v b) :
    Represents ι (u-v) (a-b) :=
  fun q => (Lp.coeFn_sub _ _).trans ((e q).sub (k q))

/-- If `a` represents `u` along `ι`, then `r • a` represents `r • u` for every real `r`. -/
lemma Represents.scale (e : Represents ι u a) (r : ℝ) :
    Represents ι (r • u) (r • a) :=
  fun q => (Lp.coeFn_smul _ _).trans ((e q).const_smul r)

/-- If the smooth function `a : P → ℝ` represents the smooth family `u : P → L²(ℝ²)` along `ι`,
then the directional derivative `column w a` represents `column w u`, for every `w : P`. -/
lemma Represents.col (e : Represents ι u a) (s : ContDiff ℝ ∞ u) (t : ContDiff ℝ ∞ a)
    (w : P) : Represents ι (column w u) (column w a) :=
  Representatives_col e (s.differentiable (by simp)) (t.differentiable (by simp)) w

/-- Pointwise divergence equation: let `u, v : P → L²(ℝ²)` be smooth and represented along `ι`
by smooth functions `a, b : P → ℝ`. If `(u p, v p)` is solenoidal (in `free`), then
`∂_{ι ex} a (p) + ∂_{ι ey} b (p) = 0`. -/
theorem divergence (e : Represents ι u a) (k : Represents ι v b)
    (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
    (d : vector (u p) (v p) ∈ free) :
    column (ι ex) a p + column (ι ey) b p = 0 :=
  represents_zero (p:=p) (ι:=ι) (a:=column (ι ex) a + column (ι ey) b)
    (((e.col su sa (ι ex)).add (k.col sv sb (ι ey))) p)
    ((column_smooth sa _).add (column_smooth sb _)).continuous
    (divergence_H e.orbit k.orbit su sv d)

/-- Pointwise curl equation: let `u, v : P → L²(ℝ²)` be smooth and represented along `ι` by
smooth functions `a, b : P → ℝ`. If `(u p, v p)` is orthogonal to the solenoidal space (in
`freeᗮ`), then `∂_{ι ex} b (p) - ∂_{ι ey} a (p) = 0`. -/
theorem curl (e : Represents ι u a) (k : Represents ι v b)
    (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
    (d : vector (u p) (v p) ∈ freeᗮ) :
    column (ι ex) b p - column (ι ey) a p = 0 :=
  represents_zero (p:=p) (ι:=ι) (a:=column (ι ex) b - column (ι ey) a)
    (((k.col sv sb (ι ex)).sub (e.col su sa (ι ey))) p)
    ((column_smooth sb _).sub (column_smooth sa _)).continuous
    (curl_H e.orbit k.orbit su sv d)

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {J : Type*} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : P → Y} {g : J → P → E} {a : ℕ → ℝ}

/-- A family of continuous linear maps `Z j : Y → E` detects the norm of `Y`: any common bound
`M ≥ 0` for the `‖Z j y‖` is a bound for `‖y‖`, i.e. `‖y‖ ≤ sup_j ‖Z j y‖`. The `Z j` behave as
coordinates for the supremum norm; no compactness of the index set `J` is required. -/
structure Detect (Z : J → Hom Y E) : Prop where
  /-- For every `y` and every `M ≥ 0`, if `‖Z j y‖ ≤ M` for all `j` then `‖y‖ ≤ M`. -/
  bound : ∀ y {M : ℝ}, 0 ≤ M → (∀ j, ‖Z j y‖ ≤ M) → ‖y‖ ≤ M

/-- A family of smooth maps `g j : P → E` whose derivatives are bounded uniformly in the index
and the point: `‖Dⁿ(g j)(p)‖ ≤ a n` for all `j`, `p`, `n`, with a nonnegative envelope `a`. -/
structure Family (g : J → P → E) (a : ℕ → ℝ) : Prop where
  /-- The envelope is nonnegative. -/
  nn : ∀ n, 0 ≤ a n
  /-- Every member `g j` is infinitely differentiable. -/
  smooth : ∀ j, ContDiff ℝ ∞ (g j)
  /-- The `n`-th iterated Fréchet derivative of every `g j` has norm at most `a n` at every
  point. -/
  sizes : ∀ j p n, ‖iteratedFDeriv ℝ n (g j) p‖ ≤ a n

namespace Family
variable (b : Family g a)
include b

/-- The Fréchet derivatives `fderiv (g j)` of a `Family` with envelope `a` form a `Family` with
the shifted envelope `n ↦ a (n + 1)`. -/
lemma deriv : Family (fun j => fderiv ℝ (g j)) (fun n => a (n+1)) := by
  refine ⟨fun i => b.nn _,fun j => (b.smooth j).fderiv_right (by simp),?_⟩
  intro j p n
  rw [norm_iteratedFDeriv_fderiv]
  exact b.sizes _ _ _

/-- Members of a `Family` with envelope `a` are bounded by `a 0`: `‖g j p‖ ≤ a 0`. -/
lemma norm (j : J) (p : P) : ‖g j p‖ ≤ a 0 := by
  simpa only [norm_iteratedFDeriv_zero] using b.sizes j p 0

/-- First derivatives of members of a `Family` with envelope `a` are bounded by `a 1`:
`‖fderiv (g j) p‖ ≤ a 1`. -/
lemma slope (j : J) (p : P) : ‖fderiv ℝ (g j) p‖ ≤ a 1 := b.deriv.norm j p

/-- Members of a `Family` with envelope `a` are `a 1`-Lipschitz:
`‖g j q - g j p‖ ≤ a 1 * ‖q - p‖`. This is `Convex.norm_image_sub_le_of_norm_fderiv_le` on the
whole space. -/
lemma increment (j : J) (p q : P) : ‖g j q - g j p‖ ≤ a 1 * ‖q-p‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (b.smooth j).differentiable (by simp) z)
    (fun z _ => b.slope j z) convex_univ (mem_univ _) (mem_univ _)

/-- First-order Taylor remainder for a `Family` with envelope `a`:
`‖g j (p + v) - g j p - D(g j)(p) v‖ ≤ a 2 * ‖v‖²`. -/
lemma approx (j : J) (p v : P) :
    ‖g j (p+v) - g j p - fderiv ℝ (g j) p v‖ ≤ a 2 * ‖v‖^2 := by
  have d (x : P) : HasFDerivAt (fun y => g j (p+y)) (fderiv ℝ (g j) (p+x)) x := by
    rw [← fderiv_comp_add_left]
    exact (((b.smooth j).comp (contDiff_const.add contDiff_id)).differentiable
      (by simp) x).hasFDerivAt
  have h (x : P) : ‖fderiv ℝ (g j) (p+x) - fderiv ℝ (g j) (p+0)‖ ≤ a 2*‖x‖ := by
    simpa only [add_zero,add_sub_cancel_left] using b.deriv.increment j p (p+x)
  rw [sub_right_comm]
  simpa only [add_zero] using quadratic_diff d h (b.nn 2) v

/-- Difference quotients of a `Family` with envelope `a` converge uniformly at a linear rate:
for `t > 0`, `‖t⁻¹ • (g j (p + t • v) - g j p) - D(g j)(p) v‖ ≤ t * (a 2 * ‖v‖²)`. -/
lemma quotient (j : J) (p v : P) {t : ℝ} (ht : 0 < t) :
    ‖t⁻¹ • (g j (p+t • v) - g j p) - fderiv ℝ (g j) p v‖ ≤ t*(a 2 * ‖v‖^2) := by
  have h := b.approx j p (t • v)
  rw [map_smul,norm_smul,Real.norm_of_nonneg ht.le] at h
  rw [show t⁻¹ • (g j (p+t • v)-g j p) - fderiv ℝ (g j) p v =
    t⁻¹ • (g j (p+t • v)-g j p - t • fderiv ℝ (g j) p v) by
      simp only [smul_sub,inv_smul_smul₀ ht.ne'],norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by field_simp))

end Family

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {J : Type*} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : P → Y} {g : J → P → E} {a : ℕ → ℝ}
variable {Z : J → Hom Y E} (D : Detect Z) (b : Family g a) (e : ∀ j p, Z j (f p) = g j p)

namespace Detect
include D

/-- A norm-detecting family is jointly injective: if `Z j u = Z j v` for all `j`, then
`u = v`. -/
lemma ext {u v : Y} (k : ∀ j, Z j u = Z j v) : u=v := by
  have z : ‖u-v‖ ≤ 0 := D.bound _ le_rfl fun j => by rw [map_sub,k,sub_self,norm_zero]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp z)

/-- If the maps `Z j : Y → E` detect the norm of `Y`, then the post-composition maps
`A ↦ Z j ∘ A` detect the operator norm of the space of continuous linear maps `P → Y`. -/
lemma derivative : Detect (fun j => compL ℝ P Y E (Z j)) := by
  constructor
  intro y M pos h
  refine opNorm_le_bound _ pos fun v => D.bound _ (by positivity) fun j => ?_
  exact (compL ℝ P Y E (Z j) y).le_of_opNorm_le (h j) v

variable [CompleteSpace Y]
include b e

/-- Let `Z` detect the norm of the complete space `Y`, let `g` be a `Family` with envelope `a`,
and let `f : P → Y` satisfy `Z j (f p) = g j p`. Then for all `p, v : P` there is `y : Y` with
`Z j y = D(g j)(p) v` for every `j`; it is the limit of the dyadic difference quotients of `f`,
which are Cauchy by `Family.quotient`. -/
lemma limit (p v : P) : ∃ y : Y, ∀ j, Z j y = fderiv ℝ (g j) p v := by
  let q (i : ℕ) := (scale i)⁻¹ • (f (p+scale i • v) - f p)
  let B := a 2*‖v‖^2
  have B0 : 0 ≤ B := mul_nonneg (b.nn _) (sq_nonneg _)
  have r (j : J) (n : ℕ) :
      ‖Z j (q n) - fderiv ℝ (g j) p v‖ ≤ scale n * B := by
    unfold q
    rw [map_smul,map_sub,e,e]
    exact b.quotient j p v (scale_pos _)
  have l : Tendsto (fun n => scale n * B) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp scale_limit).1.mul_const B
  have w (n m N : ℕ) (i : N ≤ n) (k : N ≤ m) :
      dist (q n) (q m) ≤ scale N*B + scale N*B := by
    rw [dist_eq_norm]
    have u := scale_pos N
    apply D.bound _ (by positivity)
    intro j
    have s (d : ℕ) (h : N ≤ d) : ‖Z j (q d) - fderiv ℝ (g j) p v‖ ≤ scale N*B :=
      (r j d).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h) B0)
    rw [map_sub]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (g j) p v) _).trans
      (add_le_add (s n i) (by rw [norm_sub_rev]; exact s m k))
  obtain ⟨y,m⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0 (fun n => scale n*B + scale n*B) w (by simpa using l.add l))
  refine ⟨y,fun j => tendsto_nhds_unique (((Z j).continuous.tendsto _).comp m) ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (r j) l

/-- The candidate derivative of `f` at `p` as a linear map `P → Y`: `v` is sent to the element
`y` given by `Detect.limit`, characterised by `Z j y = D(g j)(p) v` for all `j`. Hypotheses as in
`Detect.limit` (`Z` detecting, `Y` complete, `g` a `Family`, `Z j (f p) = g j p`). -/
def derivativeValue (p : P) : P →ₗ[ℝ] Y where
  toFun v := (D.limit b e p v).choose
  map_add' v w := D.ext fun j => by
    rw [map_add,(D.limit b e p _).choose_spec j,(D.limit b e p v).choose_spec j,
      (D.limit b e p w).choose_spec j,map_add]
  map_smul' r v := D.ext fun j => by
    rw [RingHom.id_apply,map_smul,(D.limit b e p _).choose_spec j,
      (D.limit b e p v).choose_spec j,map_smul]

end Detect

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {J : Type} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : P → Y} {g : J → P → E} {a : ℕ → ℝ}
variable {Z : J → Hom Y E} (D : Detect Z) (b : Family g a) (e : ∀ j p, Z j (f p) = g j p)
variable [CompleteSpace Y]

namespace Detect
include D b e

/-- The candidate derivative is bounded by the first envelope entry:
`‖D.derivativeValue b e p v‖ ≤ a 1 * ‖v‖`. -/
lemma derivative_bound (p v : P) :
    ‖D.derivativeValue b e p v‖ ≤ a 1 * ‖v‖ := by
  apply D.bound _ (mul_nonneg (b.nn 1) (norm_nonneg _))
  intro j
  rw [show Z j (D.derivativeValue b e p v) = fderiv ℝ (g j) p v from
    (D.limit b e p v).choose_spec j]
  exact (fderiv ℝ (g j) p).le_of_opNorm_le (b.slope j p) v

/-- The candidate derivative `Detect.derivativeValue` of `f` at `p` as a continuous linear map
`P → Y` (of norm at most `a 1`). -/
def linear (p : P) : Hom P Y :=
  (D.derivativeValue b e p).mkContinuous (a 1) (D.derivative_bound b e p)

/-- Characterisation of the candidate derivative: `Z j (D.linear b e p v) = D(g j)(p) v` for
all `j`, `p`, `v`. -/
lemma eval_linear (j : J) (p v : P) :
    Z j (D.linear b e p v) = fderiv ℝ (g j) p v :=
  (D.limit b e p v).choose_spec j

/-- Let `Z` detect the norm of the complete space `Y`, `g` be a `Family` with envelope `a`, and
`Z j (f p) = g j p`. Then `f : P → Y` is Fréchet differentiable at every `p`, with derivative
`D.linear b e p`. -/
lemma hasD (p : P) : HasFDerivAt f (D.linear b e p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have r : Tendsto (fun v : P => a 2 * ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x:=(𝓝 (0:P)))).norm.const_mul (a 2)
  filter_upwards [r.eventually (gt_mem_nhds hε)] with v hv
  apply D.bound _ (by positivity)
  intro j
  rw [map_sub,map_sub,e,e,D.eval_linear b e]
  apply (b.approx j p v).trans
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hv) (norm_nonneg _)

/-- Under the hypotheses of `Detect.hasD`, the coordinates of the derivative of `f` are the
derivatives of the coordinates: `Z j ∘ Df(p) = D(g j)(p)`. -/
lemma eval_deriv (j : J) (p : P) :
    compL ℝ P Y E (Z j) (fderiv ℝ f p) = fderiv ℝ (g j) p := by
  rw [(D.hasD b e p).fderiv]
  exact ContinuousLinearMap.ext (D.eval_linear b e j p)

/-- Under the hypotheses of `Detect.hasD` (`Z` detecting, `Y` complete, `g` a `Family` with
envelope `a`, `Z j (f p) = g j p`), for every `n` the map `f` is `Cⁿ` and
`‖Dⁿf(p)‖ ≤ a n` at every point `p`: the coordinatewise derivative bounds lift to `f`. -/
lemma regular (n : ℕ) : ContDiff ℝ n f ∧ ∀ p, ‖iteratedFDeriv ℝ n f p‖ ≤ a n := by
  induction n generalizing Y E a with
  | zero =>
    refine ⟨contDiff_zero.mpr (Differentiable.continuous (fun p =>
      (D.hasD b e p).differentiableAt)),?_⟩
    intro p
    rw [norm_iteratedFDeriv_zero]
    exact D.bound _ (b.nn 0) fun j => by rw [e];exact b.norm _ _
  | succ n ih =>
    obtain ⟨d,w⟩ := ih D.derivative b.deriv (D.eval_deriv b e)
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨⟨fun p => (D.hasD b e p).differentiableAt,by simp,d⟩,fun p => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact w p

/-- Lifting a Gevrey bound through a norm-detecting family: under the hypotheses of
`Detect.hasD`, if `r > 0` and the weighted partial sums `∑_{n<N} rⁿ/(n!)² a n` of the envelope
are all at most `A`, then `f` satisfies the Gevrey bound `Bound r A f`. -/
theorem lift {r A : ℝ} (hr : 0 < r) (ha : ∀ n, Gevrey.size r n a ≤ A) :
    Bound r A f :=
  ⟨hr,contDiff_infty.mpr fun n => (D.regular b e n).1,
    a,fun p n => (D.regular b e n).2 p,ha⟩

end Detect

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Hom Plane P} {I : Type*} [TopologicalSpace I] [CompactSpace I]

/-- The spatial 2-jet of a time-dependent family `u : P → C(I, L²(ℝ²))` at `p`: the value
`u p` together with its second derivative along the fibre, `diff ι (diff ι u) p`, the bilinear
map `(a, b) ↦` second derivative of `u` at `p` in the directions `ι a`, `ι b`. -/
def restrictJet (ι : Hom Plane P) (u : P → C(I,H)) (p : P) : JetSpace I :=
  (u p, diff ι (diff ι u) p)

/-- The spatial 2-jet of a family `u : P → L²(ℝ²)` at `p`: the value `u p` together with the
Hessian along the fibre, `diff ι (diff ι u) p`. This is the argument of the point-evaluation
functional `evaluate`. -/
def slice (ι : Hom Plane P) (u : P → H) (p : P) : H × Hess :=
  (u p,diff ι (diff ι u) p)

/-- For smooth `u : P → C(I, L²(ℝ²))`, taking the 2-jet commutes with evaluation at a time
`t`: the `slice` of `p ↦ u p t` at `p` equals `atTime t` of the `restrictJet` of `u` at `p`. -/
lemma slice_eq {u : P → C(I,H)} (s : ContDiff ℝ ∞ u) (ι : Hom Plane P)
    (p : P) (t : I) :
    slice ι (⇑(timeEval t) ∘ u) p = atTime t (restrictJet ι u p) := by
  let e : Hom C(I,H) H := timeEval t
  let f := compL ℝ Plane C(I,H) H e
  have v : diff ι (⇑e ∘ u) = (⇑f ∘ diff ι u) :=
    funext fun a => diff_map e s ι a
  change ((e ∘ u) p,diff ι (diff ι (⇑e ∘ u)) p) = _
  rw [v,diff_map f (diff_smooth s ι)]
  rfl

/-- Translation by `x` acting on a 2-jet `(value, Hessian) ∈ H × Hess`: both the value and
every entry of the Hessian are translated by `shift x`. -/
def carry (x : Plane) (a : H × Hess) : H × Hess :=
  (shift x a.1,(onJet x).comp a.2)

/-- For a smooth translation orbit `u : P → L²(ℝ²)`, the 2-jet at `p + ι x` is the 2-jet at
`p` translated by `x`: `slice ι u (p + ι x) = carry x (slice ι u p)`. -/
lemma Orbit.carry {u : P → H} (c : Orbit ι u) (s : ContDiff ℝ ∞ u) (p : P) (x : Plane) :
    slice ι u (p + ι x) = Fiber.carry x (slice ι u p) :=
  Prod.ext (c x p) (diff_covariant (diff_smooth s ι) ι (c.first s x) p)

/-- Translation of 2-jets does not increase distances: `‖carry x a - carry x b‖ ≤ ‖a - b‖`
(sup norm on `H × Hess`). -/
lemma carry_sub (x : Plane) (a b : H × Hess) :
    ‖carry x a - carry x b‖ ≤ ‖a-b‖ := by
  refine max_le ?_ ?_
  · change ‖shift x a.1-shift x b.1‖ ≤ _
    rw [← map_sub,shift_norm]
    exact le_max_left _ _
  · apply le_trans _ (le_max_right ‖a.1-b.1‖ ‖a.2-b.2‖)
    apply opNorm_le_bound _ (norm_nonneg (a.2-b.2))
    intro w
    change ‖onJet x (a.2 w) - onJet x (b.2 w)‖ ≤ _
    rw [← map_sub]
    exact (onJet_norm x _).trans ((a.2-b.2).le_opNorm w)

/-- A continuous linear map preserves differences: `L (a - b) = L a - L b`. This is `map_sub`
specialized to continuous linear maps. -/
lemma mapped_sub (L : Hom E F) (a b : E) : L (a-b) = L a-L b := map_sub L _ _

/-- Time continuity of the representative, uniformly along the physical fibre: for a smooth
`u : P → C(I, L²(ℝ²))` that is translation-covariant at every time, all `x : Plane` and times
`t, b`, the difference of `lift ι u (p + ι x)` at `t` and `b` is at most twice the distance
between the 2-jets of `u` at `p` evaluated at times `t` and `b`. The bound does not depend on
`x`. -/
lemma along_time {u : P → C(I,H)} (c : Covariant ι u)
    (s : ContDiff ℝ ∞ u) (p : P) (x : Plane) (t b : I) :
    ‖lift ι u (p+ι x) t - lift ι u (p+ι x) b‖ ≤
      2 * ‖atTime t (restrictJet ι u p) - atTime b (restrictJet ι u p)‖ := by
  have w (j : I) : lift ι u (p+ι x) j = evaluate (carry x (atTime j (restrictJet ι u p))) := by
    rw [lift_apply s,← slice_eq s,← (c j).carry ((timeEval j).contDiff.comp s)]
    rfl
  rw [w,w,← mapped_sub]
  exact (evaluate.le_of_opNorm_le evaluate_norm _).trans
    (mul_le_mul_of_nonneg_left (carry_sub _ _ _) (by norm_num))

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace I]
  [CompactSpace I] {ι : Hom Plane P} {u : P → C(I,H)} {f : P → C(I,ℝ)} {r A : ℝ}

/-- Coefficients: bounded continuous real functions on the plane, with the supremum norm. -/
abbrev Coeff := BoundedContinuousFunction Plane ℝ

/-- `Layer ι w f` says that `w p t` is the physical profile of `f` along the fibre through `p`
at time `t`: `w p t x = f (p + ι x) t` for all `x : Plane`. Thus `w` records, as bounded
continuous functions on the plane, the values of `f` all along the physical fibre. -/
def Layer (ι : Hom Plane P) (w : P → C(I,Coeff)) (f : P → C(I,ℝ)) :=
  ∀ p t x, w p t x = f (p+ι x) t

omit [CompactSpace I] in
/-- For a continuous map `y` into a normed group, `‖y i - y t‖ → 0` as `i → t`. This is
`tendsto_iff_norm_sub_tendsto_zero` applied to the continuity of `y` at `t`. -/
lemma norm_gap {E : Type*} [NormedAddCommGroup E] {y : I → E} (h : Continuous y) (t : I) :
    Tendsto (fun i => ‖y i - y t‖) (𝓝 t) (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (h.tendsto t)

/-- Existence of the layer: if `f : P → C(I,ℝ)` represents the smooth family
`u : P → C(I, L²(ℝ²))` (`Graph ι u f`) and satisfies a Gevrey bound `Bound r A f`, then the
profiles `x ↦ f (p + ι x) t` are bounded continuous functions on the plane depending
continuously on `t` in the supremum norm, so some `w : P → C(I, Coeff)` satisfies
`Layer ι w f`. -/
lemma Graph.layer (g : Graph ι u f) (s : ContDiff ℝ ∞ u) (b : Bound r A f) :
    ∃ w : P → C(I,Coeff), Layer ι w f := by
  let W (p : P) (t : I) : Coeff :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun a => f (p+ι a) t)
      (by have := b.smooth.continuous;fun_prop) A
      (fun a => ((f (p+ι a)).norm_coe_le_norm _).trans (b.value _))
  have h (p : P) : Continuous (W p) := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    let S := restrictJet ι u p
    have a : Tendsto (fun i => ‖atTime i S - atTime t S‖) (𝓝 t) (𝓝 0) := by
      exact norm_gap (E:=H × Hess) (atTime_continuous S) t
    apply squeeze_zero (fun _ => norm_nonneg _) _
      (show Tendsto (fun i => 2*‖atTime i S - atTime t S‖) (𝓝 t) (𝓝 0)
        by simpa using a.const_mul 2)
    intro i
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖f (p+ι x) i - f (p+ι x) t‖ ≤ _
    rw [g.eq_lift s b.smooth.continuous]
    exact along_time g.covariant s _ _ _ _
  exact ⟨fun p => ⟨W p,h p⟩,fun _ _ _ => rfl⟩

/-- Evaluation at a point `x` of the plane, applied at every time: the continuous linear map
`C(I, Coeff) → C(I, ℝ)` sending `y` to `t ↦ y t x`. -/
def look (x : Plane) : Hom C(I,Coeff) C(I,ℝ) :=
  (BoundedContinuousFunction.evalCLM ℝ x).compLeftContinuous ℝ I

/-- The point evaluations `look x`, `x : Plane`, detect the norm of `C(I, Coeff)`. -/
lemma checks : Detect (look (I:=I)) := by
  constructor
  intro y M pos h
  apply (ContinuousMap.norm_le _ pos).mpr
  intro t
  exact (BoundedContinuousFunction.norm_le pos).mpr fun x =>
    ((look x y).norm_coe_le_norm t).trans (h x)

/-- A Gevrey bound passes from a field to its layer: if `Layer ι w f` and `Bound r A f`, then
`Bound r A w` for `w : P → C(I, Coeff)`, with the same radius and constant. -/
lemma Layer.transfer {w : P → C(I,Coeff)} (l : Layer ι w f) (b : Bound r A f) :
    Bound r A w := by
  obtain ⟨a,k,t⟩ := b.jets
  let v (x : Plane) (p : P) := f (p+ι x)
  have h : Family v a := by
    refine ⟨envelope_nn' k,fun x => b.smooth.comp (contDiff_id.add contDiff_const),?_⟩
    intro x p n
    rw [show v x = (fun q => f (q+ι x)) by rfl,iteratedFDeriv_comp_add_right]
    exact k _ _
  exact checks.lift h (fun x p => ContinuousMap.ext fun i => l p i x) b.rad t

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

section MulLp

variable {q : ENNReal}

/-- The product of a bounded continuous function `b` and a class `u ∈ L^q(ℝ²)` is in `L^q`. -/
lemma mulLp_mem (b : Coeff) (u : Lp ℝ q (volume : Measure Plane)) :
    MemLp (fun x => b x * u x) q volume :=
  (((Lp.memLp u).norm).const_mul ‖b‖).mono'
    (b.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm _) (norm_nonneg _))

/-- Multiplication of the class `u ∈ L^q(ℝ²)` by the bounded continuous function `b`: the `L^q`
class of `x ↦ b x * u x`. -/
def mulLp (b : Coeff) (u : Lp ℝ q (volume : Measure Plane)) : Lp ℝ q (volume : Measure Plane) :=
  (mulLp_mem b u).toLp _

/-- `mulLp b u` is almost everywhere equal to `x ↦ b x * u x`. -/
lemma mulLp_ae (b : Coeff) (u : Lp ℝ q (volume : Measure Plane)) :
    ⇑(mulLp b u) =ᵐ[volume] fun x => b x * u x :=
  (mulLp_mem b u).coeFn_toLp

/-- Multiplication by `b` is controlled by its supremum: `‖mulLp b u‖ ≤ ‖b‖ * ‖u‖`. -/
lemma mulLp_norm (b : Coeff) (u : Lp ℝ q (volume : Measure Plane)) : ‖mulLp b u‖ ≤ ‖b‖*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulLp_ae b u] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm _) (norm_nonneg _)

/-- The multiplication `(b, u) ↦ mulLp b u` as a bilinear map `Coeff → L^q → L^q`. -/
def mulLpLinear :
    Coeff →ₗ[ℝ] Lp ℝ q (volume : Measure Plane) →ₗ[ℝ] Lp ℝ q (volume : Measure Plane) :=
  LinearMap.mk₂ ℝ mulLp
  (by
    intro b c u
    apply Lp.ext
    apply (mulLp_ae _ _).trans
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    filter_upwards [mulLp_ae b u,mulLp_ae c u] with x h k
    simp [h,k,add_mul])
  (by
    intro r b u
    apply Lp.ext
    apply (mulLp_ae _ _).trans
    apply EventuallyEq.trans _ (Lp.coeFn_smul _ _).symm
    filter_upwards [mulLp_ae b u] with x h
    simp [h,mul_assoc])
  (by
    intro b u v
    apply Lp.ext
    apply (mulLp_ae _ _).trans
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    filter_upwards [mulLp_ae b u,mulLp_ae b v,Lp.coeFn_add u v] with x h k l
    rw [l]
    simp [h,k,mul_add])
  (by
    intro r b u
    apply Lp.ext
    apply (mulLp_ae _ _).trans
    apply EventuallyEq.trans _ (Lp.coeFn_smul _ _).symm
    filter_upwards [mulLp_ae b u,Lp.coeFn_smul r u] with x h l
    simp [h,l,mul_left_comm])

/-- The multiplication `(b, u) ↦ b · u` as a continuous bilinear map from bounded continuous
functions and `L^q(ℝ²)` to `L^q(ℝ²)`, for `1 ≤ q`. -/
def mulLpCLM [Fact (1 ≤ q)] :
    Hom Coeff (Hom (Lp ℝ q (volume : Measure Plane)) (Lp ℝ q (volume : Measure Plane))) :=
  mulLpLinear.mkContinuous₂ 1 (fun b u => by rw [one_mul];exact mulLp_norm b u)

end MulLp

/-- Multiplication of the class `u ∈ L²(ℝ²)` by the bounded continuous coefficient `b`: the
`L²` class of `x ↦ b x * u x`. -/
def act (b : Coeff) (u : H) : H := mulLp b u

/-- `act b u` is almost everywhere equal to `x ↦ b x * u x`. -/
lemma act_ae (b : Coeff) (u : H) : ⇑(act b u) =ᵐ[volume] fun x => b x * u x :=
  mulLp_ae b u

/-- If `u` is almost everywhere equal to `f`, then `act b u` is almost everywhere equal to
`x ↦ b x * f x`. -/
lemma act_of_eq (b : Coeff) {u : H} {f : Plane → ℝ} (e : ⇑u =ᵐ[volume] f) :
    ⇑(act b u) =ᵐ[volume] fun x => b x * f x := by
  apply (act_ae b u).trans
  filter_upwards [e] with x hx
  rw [hx]

/-- Multiplication by a coefficient is controlled by its supremum:
`‖act b u‖ ≤ ‖b‖ * ‖u‖`. -/
lemma act_norm (b : Coeff) (u : H) : ‖act b u‖ ≤ ‖b‖*‖u‖ :=
  mulLp_norm b u

/-- The multiplication `(b, u) ↦ b · u` as a continuous bilinear map from coefficients and
`L²(ℝ²)` to `L²(ℝ²)`. -/
def multiply : Hom Coeff (Hom H H) :=
  mulLpCLM

/-- The multiplication map `multiply : Coeff → H → H` has operator norm at most `1`. -/
lemma multiply_norm : ‖multiply‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun b => by
    rw [one_mul]
    exact opNorm_le_bound _ (norm_nonneg b) (act_norm b)

/-- Multiplication by a real coefficient is symmetric on `L²(ℝ²)`:
`⟪b · u, v⟫ = ⟪u, b · v⟫`. -/
lemma balanced (b : Coeff) (u v : H) :
    ⟪multiply b u,v⟫ = ⟪u,multiply b v⟫ := by
  change ⟪act b u,v⟫ = ⟪u,act b v⟫
  rw [scalar_pair (act_ae _ _) EventuallyEq.rfl,scalar_pair EventuallyEq.rfl (act_ae _ _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]

/-- A continuous linear map `L : E → F` applied pointwise in time: the continuous linear map
`C(I,E) → C(I,F)`, `x ↦ (t ↦ L (x t))`, for a compact space `I`. This is
`ContinuousLinearMap.compLeftContinuous` over `ℝ`. -/
def onPath (I : Type*) [TopologicalSpace I] [CompactSpace I] (L : Hom E F) :
    Hom C(I,E) C(I,F) := L.compLeftContinuous ℝ I

/-- `onPath I L x` evaluated at `t` is `L (x t)`. -/
lemma onPath_apply (L : Hom E F) (x : C(I,E)) (t : I) :
    onPath I L x t = L (x t) := rfl

/-- Pointwise application does not increase the operator norm: if `‖L‖ ≤ a` then
`‖onPath I L‖ ≤ a`. -/
lemma onPath_bound (I : Type*) [TopologicalSpace I] [CompactSpace I] (L : Hom E F)
    {a : ℝ} (h : ‖L‖ ≤ a) : ‖onPath I L‖ ≤ a := by
  have n := (norm_nonneg _).trans h
  apply opNorm_le_bound _ n
  intro x
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact (L.le_of_opNorm_le h (x t)).trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) n)

/-- A continuous bilinear map `L : E → F → P` applied pointwise in time, as a bilinear map
`C(I,E) → C(I,F) → C(I,P)`: `(u, v) ↦ (t ↦ L (u t) (v t))`. -/
def acrossL (I : Type*) [TopologicalSpace I] (L : Hom E (Hom F P)) :
    C(I,E) →ₗ[ℝ] C(I,F) →ₗ[ℝ] C(I,P) :=
  LinearMap.mk₂ ℝ (fun u v => (⟨fun t => L (u t) (v t),
    (L.continuous.comp u.continuous).clm_apply v.continuous⟩ : C(I,P)))
    (fun u x v => ContinuousMap.ext fun t => by
      change L (u t + x t) (v t) = _
      rw [map_add];rfl)
    (fun c u v => ContinuousMap.ext fun t => by
      change L (c • u t) (v t) = _
      rw [map_smul];rfl)
    (fun u v y => ContinuousMap.ext fun t => map_add (L (u t)) (v t) (y t))
    (fun c u v => ContinuousMap.ext fun t => map_smul (L (u t)) c (v t))

/-- The pointwise bilinear map satisfies `‖acrossL I L x y‖ ≤ ‖L‖ * ‖x‖ * ‖y‖` in the supremum
norms over the compact space `I`. -/
lemma across_cost (L : Hom E (Hom F P)) (x : C(I,E)) (y : C(I,F)) :
    ‖acrossL I L x y‖ ≤ ‖L‖*‖x‖*‖y‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact ((L (x t)).le_opNorm (y t)).trans
    (mul_le_mul ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (x.norm_coe_le_norm _) (norm_nonneg _))) (y.norm_coe_le_norm _)
        (norm_nonneg _) (by positivity))

/-- A continuous bilinear map `L : E → F → P` applied pointwise in time, as a continuous
bilinear map `C(I,E) → C(I,F) → C(I,P)`, for a compact space `I`. -/
def across (I : Type*) [TopologicalSpace I] [CompactSpace I] (L : Hom E (Hom F P)) :
    Hom C(I,E) (Hom C(I,F) C(I,P)) :=
  (acrossL I L).mkContinuous₂ ‖L‖ (across_cost L)

/-- Pointwise application of a bilinear map does not increase its norm: if `‖L‖ ≤ a` then
`‖across I L‖ ≤ a`. -/
lemma across_bound (I : Type*) [TopologicalSpace I] [CompactSpace I]
    (L : Hom E (Hom F P)) {a : ℝ} (h : ‖L‖ ≤ a) : ‖across I L‖ ≤ a :=
  ((acrossL I L).mkContinuous₂_norm_le (norm_nonneg L) (across_cost L)).trans h

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace I]
  [CompactSpace I] {ι : Hom Plane P} {u : P → C(I,H)} {f : P → C(I,ℝ)} {r A : ℝ}
  {g : P → C(I,ℝ)} {B s M : ℝ}

/-- If `f` represents `u` and `g` represents `v` at every time (`Graph`), then `f + g`
represents `u + v`. -/
lemma Graph.add {v : P → C(I,H)} (a : Graph ι u f) (b : Graph ι v g) :
    Graph ι (u+v) (f+g) := fun t => (a t).add (b t)
/-- If `f` represents `u` and `g` represents `v` at every time, then `f - g` represents
`u - v`. -/
lemma Graph.sub {v : P → C(I,H)} (a : Graph ι u f) (b : Graph ι v g) :
    Graph ι (u-v) (f-g) := fun t => (a t).sub (b t)
/-- If `f` represents `u` at every time, then `r • f` represents `r • u` for every real `r`. -/
lemma Graph.scale (a : Graph ι u f) (r : ℝ) :
    Graph ι (r • u) (r • f) := fun t => (a t).scale r

/-- Representatives of products: if `f` represents `u : P → C(I, L²(ℝ²))` at every time and
`w` is the layer of `g`, then the pointwise product `g * f` represents the family
`p ↦ (t ↦ w p t · u p t)` obtained by multiplying `u` by the coefficient `w`. -/
lemma Graph.product {w : P → C(I,Coeff)} (a : Graph ι u f) (b : Layer ι w g) :
    Graph ι (fun p => across I multiply (w p) (u p)) (g*f) := by
  intro t p
  apply (act_of_eq (w p t) (a t p)).trans
  filter_upwards with x
  rw [b p t x]
  rfl

/-- The `L²` (energy) Gevrey class: `Energy ι r A f` says that the continuous field
`f : P → C(I,ℝ)` is the representative (`Graph ι u f`) of some family `u : P → C(I, L²(ℝ²))`
obeying the Gevrey bound `Bound r A u`, i.e. with radius `r` and constant `A` measured in the
`L²` norm. Here `P` is the parameter space, `I` a compact space of times and `ι` maps physical
translations into `P`. -/
structure Energy (ι : Hom Plane P) (r A : ℝ) (f : P → C(I,ℝ)) : Prop where
  /-- The field `f : P → C(I,ℝ)` is continuous. -/
  cont : Continuous f
  /-- Some `L²`-valued family `u` with Gevrey bound `Bound r A u` is represented by `f` at
  every time. -/
  rep : ∃ u : P → C(I,H), Bound r A u ∧ Graph ι u f

/-- The sup-norm (multiplier) Gevrey class: `Mult ι r A f` says that `f : P → C(I,ℝ)` obeys the
Gevrey bound `Bound r A f` in the supremum norm and that its physical profiles
`x ↦ f (p + ι x) t` form a layer `w : P → C(I, Coeff)`. Such fields act as coefficients of
multiplication operators on `L²(ℝ²)`; see `Energy.mul`. -/
structure Mult (ι : Hom Plane P) (r A : ℝ) (f : P → C(I,ℝ)) : Prop where
  /-- The Gevrey bound of `f` with radius `r` and constant `A`, for the supremum norm of
  `C(I,ℝ)`. -/
  sup : Bound r A f
  /-- The physical profiles of `f` form a family `w` of time-continuous bounded continuous
  coefficients with `w p t x = f (p + ι x) t`. -/
  path : ∃ w : P → C(I,Coeff), Layer ι w f

/-- A multiplier has a layer with the same Gevrey bound: if `Mult ι r A f`, there is
`w : P → C(I, Coeff)` with `Bound r A w` and `Layer ι w f`. -/
lemma Mult.bound (m : Mult ι r A f) :
    ∃ w : P → C(I,Coeff), Bound r A w ∧ Layer ι w f := by
  obtain ⟨w,l⟩ := m.path
  exact ⟨w,l.transfer m.sup,l⟩

namespace Energy

/-- The radius of an `Energy` bound is positive. -/
lemma rad (h : Energy ι r A f) : 0 < r := h.rep.choose_spec.1.rad
/-- The constant of an `Energy` bound is nonnegative. -/
lemma nn (h : Energy ι r A f) : 0 ≤ A := h.rep.choose_spec.1.nn

/-- A field in an `Energy` class is infinitely differentiable as a map `P → C(I,ℝ)`. -/
lemma smooth (h : Energy ι r A f) : ContDiff ℝ ∞ f := by
  obtain ⟨v,b,g⟩ := h.rep
  rw [g.eq_lift b.smooth h.cont]
  exact lift_smooth b.smooth _

/-- A field in some `Energy` class that also obeys a sup-norm Gevrey bound `Bound s B f` is a
multiplier: `Mult ι s B f`. -/
lemma mult (h : Energy ι r A f) (m : Bound s B f) : Mult ι s B f := by
  obtain ⟨v,b,g⟩ := h.rep
  exact ⟨m,g.layer b.smooth m⟩

/-- From energy to multiplier with loss of radius: if `Energy ι r A f`, `0 < s < r` and
`‖ι‖ ≤ M`, then `Mult ι s (embedCost r s M * A) f`. The constant comes from the readout bound
`Bound.readout` and depends on `ι` through `M`. -/
lemma embed (h : Energy ι r A f) (hs : 0 < s) (e : s < r) (b : ‖ι‖ ≤ M) :
    Mult ι s (embedCost r s M*A) f := by
  obtain ⟨v,l,g⟩ := h.rep
  apply h.mult
  rw [g.eq_lift l.smooth h.cont]
  exact l.readout ι hs e b

/-- From energy to multiplier with a constant independent of `‖ι‖`: if `Energy ι r A f`, the
field `f` is invariant under translation by every element of a set `Γ ⊆ P` (`Repeats Γ f`),
the covering condition `Mesh ι Γ d` of `Proof/Fiber.lean` holds (for each `0 < h ≤ 1`, at most
`(2/h)^d` points of `P` reach, modulo `Γ` and within `h`, every `ι x` with `‖x‖ ≤ h`), and
`0 < s ≤ 1`, `2 s ≤ r`, then `Mult ι s (3 * price s (d+1) * A) f`, where
`price s d = (64 d² / s)^d`. -/
lemma uniform {Γ : Set P} {d : ℕ} (h : Energy ι r A f) (D : Mesh ι Γ d)
    (p : Repeats Γ f) (hs : 0 < s) (hb : s ≤ 1) (e : 2*s ≤ r) :
    Mult ι s (3*price s (d+1)*A) f := by
  obtain ⟨v,l,g⟩ := h.rep
  exact h.mult (D.embed p g l h.cont hs hb e)

/-- The constant of an `Energy` bound may be increased: `A ≤ B` gives `Energy ι r B f`. -/
lemma mono (h : Energy ι r A f) (e : A ≤ B) : Energy ι r B f := by
  obtain ⟨v,l,g⟩ := h.rep
  exact ⟨h.cont,v,l.mono e,g⟩

/-- The radius of an `Energy` bound may be decreased: `0 < s ≤ r` gives `Energy ι s A f`. -/
lemma shrink (h : Energy ι r A f) (hs : 0 < s) (e : s ≤ r) : Energy ι s A f := by
  obtain ⟨v,l,g⟩ := h.rep
  exact ⟨h.cont,v,l.shrink hs e,g⟩

/-- The zero field is in the `Energy` class with constant `0`, for every radius `r > 0`. -/
lemma zero (hr : 0 < r) : Energy ι r 0 (0 : P → C(I,ℝ)) :=
  ⟨continuous_const,0,(Bound.const (P:=P) hr (0:C(I,H))).mono (le_of_eq norm_zero),
    fun _ _ => Lp.coeFn_zero ℝ 2 volume⟩

/-- `Energy` bounds add: `Energy ι r A f` and `Energy ι r B g` give
`Energy ι r (A + B) (f + g)`. -/
lemma add (h : Energy ι r A f) (k : Energy ι r B g) : Energy ι r (A+B) (f+g) := by
  obtain ⟨u,b,c⟩ := h.rep
  obtain ⟨v,l,d⟩ := k.rep
  exact ⟨h.cont.add k.cont,_,b.add l,c.add d⟩

/-- `Energy ι r A f` and `Energy ι r B g` give `Energy ι r (A + B) (f - g)`. -/
lemma sub (h : Energy ι r A f) (k : Energy ι r B g) : Energy ι r (A+B) (f-g) := by
  obtain ⟨u,b,c⟩ := h.rep
  obtain ⟨v,l,d⟩ := k.rep
  exact ⟨h.cont.sub k.cont,_,b.sub l,c.sub d⟩

/-- Scalar multiples: `Energy ι r A f` gives `Energy ι r (|c| * A) (c • f)`. -/
lemma scale (h : Energy ι r A f) (c : ℝ) : Energy ι r (|c| * A) (c • f) := by
  obtain ⟨u,b,d⟩ := h.rep
  exact ⟨continuous_const.smul h.cont,_,b.scale c,d.scale c⟩

/-- `Energy ι r A f` gives `Energy ι r A (-f)`. -/
lemma neg (h : Energy ι r A f) : Energy ι r A (-f) := by simpa using h.scale (-1)

/-- Directional derivatives with loss of radius: if `Energy ι r A f`, `0 < s < r` and
`‖v‖ ≤ M`, then `Energy ι s (M * (tax r s * A)) (column v f)`, where
`tax r s = 4 r / (r - s)²`. -/
lemma col (h : Energy ι r A f) (v : P) (hs : 0 < s) (e : s < r)
    (b : ‖v‖ ≤ M) : Energy ι s (M*(tax r s*A)) (column v f) := by
  obtain ⟨u,k,d⟩ := h.rep
  exact ⟨(column_smooth h.smooth _).continuous,_,k.col v hs e b,d.col k.smooth h.smooth v⟩

/-- Multiplier times energy is energy: if `Energy ι r A f` and `Mult ι r B g`, then
`Energy ι r (B * A) (g * f)`, with no loss of radius. The `L²` family representing `g * f` is
the one representing `f` multiplied pointwise by the layer of `g`. -/
lemma mul (h : Energy ι r A f) (k : Mult ι r B g) : Energy ι r (B*A) (g*f) := by
  obtain ⟨u,b,d⟩ := h.rep
  obtain ⟨v,l,c⟩ := k.bound
  exact ⟨k.sup.smooth.continuous.mul h.cont,_,
    l.product b (across I multiply) (across_bound _ _ multiply_norm),d.product c⟩

end Energy

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- The first-component projection `HV → H` as a continuous linear map. It agrees with
Mathlib's `WithLp.fstL`. -/
def left : Hom HV H :=
  (fst ℝ H H).comp (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap

/-- The second-component projection `HV → H` as a continuous linear map. It agrees with
Mathlib's `WithLp.sndL`. -/
def right : Hom HV H :=
  (snd ℝ H H).comp (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap

/-- The continuous linear map `H × H → HV` assembling two components into a vector field (the
source carries the sup norm, the target the `L²` product norm). -/
def pack : Hom (H × H) HV :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap

/-- Two vector fields in `HV` with equal first and equal second components are equal. -/
lemma vector_ext {u v : HV} (a : u.fst = v.fst) (b : u.snd = v.snd) : u=v :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective (Prod.ext a b)

/-- A vector field in `HV` is rebuilt from its two components by `vector`. -/
@[simp] lemma vector_eta (v : HV) : vector v.fst v.snd = v := rfl

/-- The first-component projection `left : HV → H` has operator norm at most `1`. -/
lemma left_norm : ‖left‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v => by rw [one_mul];exact WithLp.norm_fst_le _ v

/-- The second-component projection `right : HV → H` has operator norm at most `1`. -/
lemma right_norm : ‖right‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v => by rw [one_mul];exact WithLp.norm_snd_le _ v

/-- If both components of `v ∈ HV` have norm at most `c`, then `‖v‖ ≤ 2 * c`. -/
lemma vector_norm (v : HV) {c : ℝ} (a : ‖v.fst‖ ≤ c) (b : ‖v.snd‖ ≤ c) :
    ‖v‖ ≤ 2*c := by
  have d := (norm_nonneg _).trans a
  have s := WithLp.prod_norm_sq_eq_of_L2 v
  nlinarith [sq_nonneg c,norm_nonneg v,norm_nonneg v.fst,norm_nonneg v.snd]

/-- The assembling map `pack : H × H → HV` has operator norm at most `2`. -/
lemma pack_norm : ‖pack‖ ≤ 2 :=
  opNorm_le_bound _ (by norm_num) fun _ => vector_norm _ (le_max_left _ _) (le_max_right _ _)

/-- Translation of vector fields: the continuous linear map on `HV` applying `shift a` to both
components, `(travel a u)(x) = u (x + a)`. -/
def travel (a : Plane) : Hom HV HV :=
  pack.comp (((shift a).comp left).prod ((shift a).comp right))

/-- The adjoint of the translation by `a` on `HV` is the translation by `-a`:
`⟪travel a u, v⟫ = ⟪u, travel (-a) v⟫`. -/
lemma travel_inner (a : Plane) (u v : HV) :
    ⟪travel a u,v⟫ = ⟪u,travel (-a) v⟫ := by
  rw [dot,dot]
  exact congrArg₂ (· + ·) (shift_back _ _ _) (shift_back _ _ _)

/-- `travel a` translates each component: `travel a (vector u v) = vector (shift a u)
(shift a v)`. -/
lemma travel_apply (a : Plane) (u v : H) : travel a (vector u v) = vector (shift a u) (shift a v) :=
  rfl

/-- The solenoidal space `free` is invariant under translations. -/
lemma travel_free (a : Plane) {u : HV} (e : u ∈ free) : travel a u ∈ free := by
  apply (gradients.mem_orthogonal' _).mpr
  rintro v ⟨w,h,k⟩
  rw [travel_inner]
  exact (gradients.mem_orthogonal' _).mp e _ ⟨_,h.move (-a),k.move (-a)⟩

/-- The orthogonal complement `freeᗮ` of the solenoidal space is invariant under
translations. -/
lemma travel_grad (a : Plane) {u : HV} (e : u ∈ freeᗮ) : travel a u ∈ freeᗮ := by
  apply (free.mem_orthogonal' _).mpr
  intro v m
  rw [travel_inner]
  exact (free.mem_orthogonal' _).mp e _ (travel_free _ m)

/-- The Leray projection (orthogonal projection of `HV` onto `free`) commutes with
translations: `P (travel a u) = travel a (P u)`. -/
lemma commute (a : Plane) (u : HV) :
    free.starProjection (travel a u) = travel a (free.starProjection u) := by
  have l : free.starProjection u ∈ free := (free.orthogonalProjectionOnto u).property
  have e := free.starProjection_apply_eq_zero_iff.mpr
    (travel_grad a (Submodule.sub_starProjection_mem_orthogonal (K:=free) u))
  rw [map_sub,map_sub,free.starProjection_eq_self_iff.mpr (travel_free _ l)] at e
  exact sub_eq_zero.mp e

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- Pairs `(x₁, x₂)` of elements of `R`, used for plane vectors with entries in `R`. -/
abbrev Duo (R : Type*) := R × R
/-- `2 × 2` matrices with entries in `R`, stored as the pair of rows
`((A₁₁, A₁₂), (A₂₁, A₂₂))`. -/
abbrev Quad (R : Type*) := Duo (Duo R)

/-- The dot product of two pairs: `u₁ v₁ + u₂ v₂`. -/
def pair {R : Type*} [Mul R] [Add R] (u v : Duo R) : R := u.1*v.1 + u.2*v.2
/-- Matrix times vector: `times A x = (row₁(A) · x, row₂(A) · x)`. -/
def times {R : Type*} [Mul R] [Add R] (A : Quad R) (x : Duo R) : Duo R :=
  (pair A.1 x,pair A.2 x)
/-- The transpose of a `2 × 2` matrix. -/
def turn {R : Type*} (A : Quad R) : Quad R := ((A.1.1,A.2.1),(A.1.2,A.2.2))
/-- The outer product `u vᵀ` of two pairs, the matrix with entries `uᵢ vⱼ`. -/
def outer {R : Type*} [Mul R] (u v : Duo R) : Quad R :=
  ((u.1*v.1,u.1*v.2),(u.2*v.1,u.2*v.2))
/-- The determinant `A₁₁ A₂₂ - A₁₂ A₂₁` of a `2 × 2` matrix. -/
def det {R : Type*} [Mul R] [Sub R] (A : Quad R) := A.1.1*A.2.2-A.1.2*A.2.1
/-- Rotation of a pair by a quarter turn: `perp (x₁, x₂) = (-x₂, x₁)`. -/
def perp {R : Type*} [Neg R] (x : Duo R) : Duo R := (-x.2,x.1)
/-- The cofactor-type matrix `((A₂₂, -A₁₂), (-A₂₁, A₁₁))` of a `2 × 2` matrix `A` (its
adjugate, so that over a commutative ring `A` times `cof A` is `det A` times the identity). -/
def cof {R : Type*} [Neg R] (A : Quad R) : Quad R := ((A.2.2,-A.1.2),(-A.2.1,A.1.1))

/-- The pointwise value `(x.fst a, x.snd a)` at `a : Plane` of the chosen representatives of
the two components of `x ∈ HV`; as a function of `a` it is defined up to a null set. -/
def pos (x : HV) (a : Plane) : Plane := (x.fst a,x.snd a)
/-- The value at the point `x` of a matrix of coefficients: the real `2 × 2` matrix
`(Aᵢⱼ(x))`. -/
def val (A : Quad Coeff) (x : Plane) : Quad ℝ :=
  ((A.1.1 x,A.1.2 x),(A.2.1 x,A.2.2 x))

/-- A row of coefficients `a = (a₁, a₂)` applied to a vector field `x ∈ HV`: the function
`a₁ x₁ + a₂ x₂ ∈ L²(ℝ²)`. -/
def row (a : Duo Coeff) (x : HV) := multiply a.1 x.fst + multiply a.2 x.snd

/-- Pointwise multiplication of the vector field `x ∈ HV` by the coefficient matrix `A`: the
field whose components are the two rows of `A` applied to `x`. -/
def matrix (A : Quad Coeff) (x : HV) := vector (row A.1 x) (row A.2 x)

/-- `‖row a x‖ ≤ 2 * ‖a‖ * ‖x‖`, where `‖a‖` is the larger of the two suprema. -/
lemma row_le (a : Duo Coeff) (x : HV) : ‖row a x‖ ≤ 2*‖a‖*‖x‖ := by
  have l := (act_norm a.1 x.fst).trans
    (mul_le_mul (show ‖a.1‖ ≤ ‖a‖ from le_max_left _ _) (WithLp.norm_fst_le _ x)
      (norm_nonneg _) (norm_nonneg _))
  have r := (act_norm a.2 x.snd).trans
    (mul_le_mul (show ‖a.2‖ ≤ ‖a‖ from le_max_right _ _) (WithLp.norm_snd_le _ x)
      (norm_nonneg _) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add l r).trans (le_of_eq (by ring)))

/-- Matrix multiplication is bounded by the supremum of the coefficients:
`‖matrix A x‖ ≤ 4 * ‖A‖ * ‖x‖`, with `‖A‖` the largest supremum of the four entries. -/
lemma matrix_le (A : Quad Coeff) (x : HV) : ‖matrix A x‖ ≤ 4 * ‖A‖ * ‖x‖ := by
  have l (b : Duo Coeff) (h : ‖b‖ ≤ ‖A‖) : ‖row b x‖ ≤ 2*‖A‖*‖x‖ :=
    (row_le b x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num)) (norm_nonneg _))
  apply (vector_norm (matrix A x) (l A.1 (le_max_left _ _)) (l A.2 (le_max_right _ _))).trans
  exact le_of_eq (by ring)

/-- Almost everywhere, `row a x` is the dot product of `(a₁(y), a₂(y))` with the value
`pos x y` of the field. -/
lemma row_eq (a : Duo Coeff) (x : HV) :
    ⇑(row a x) =ᵐ[volume] fun y => pair (a.1 y,a.2 y) (pos x y) :=
  (Lp.coeFn_add _ _).trans ((act_ae a.1 x.fst).add (act_ae a.2 x.snd))

/-- `matrix A x` is genuine matrix multiplication: almost everywhere,
`pos (matrix A x) y = times (val A y) (pos x y)`. -/
lemma matrix_eq (A : Quad Coeff) (x : HV) :
    pos (matrix A x) =ᵐ[volume] fun y => times (val A y) (pos x y) := by
  filter_upwards [row_eq A.1 x,row_eq A.2 x] with y h k
  exact Prod.ext h k

/-- Two vector fields in `HV` whose pointwise values agree almost everywhere are equal. -/
lemma pos_ext {x y : HV} (e : pos x =ᵐ[volume] pos y) : x=y :=
  vector_ext (Lp.ext (e.fun_comp Prod.fst)) (Lp.ext (e.fun_comp Prod.snd))

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- `row` is additive in the coefficients: `row (a + b) x = row a x + row b x`. -/
lemma row_add (a b : Duo Coeff) (x : HV) :
    row (a+b) x = row a x + row b x := by
  simp only [row,Prod.fst_add,Prod.snd_add,map_add,add_apply]
  abel

/-- `row` is homogeneous in the coefficients: `row (r • a) x = r • row a x`. -/
lemma row_scale (r : ℝ) (a : Duo Coeff) (x : HV) :
    row (r • a) x = r • row a x := by
  simp only [row,Prod.smul_fst,Prod.smul_snd,map_smul,smul_apply,smul_add]

/-- `row` is additive in the field: `row a (x + y) = row a x + row a y`. -/
lemma add_row (a : Duo Coeff) (x y : HV) : row a (x+y) = row a x + row a y := by
  change multiply a.1 (x.fst+y.fst)+multiply a.2 (x.snd+y.snd) = _
  rw [map_add,map_add,row,row]
  abel

/-- `row` is homogeneous in the field: `row a (r • x) = r • row a x`. -/
lemma scale_row (a : Duo Coeff) (r : ℝ) (x : HV) : row a (r • x) = r • row a x := by
  change multiply a.1 (r • x.fst) + multiply a.2 (r • x.snd) = _
  rw [map_smul,map_smul,← smul_add];rfl

/-- Matrix multiplication `(A, x) ↦ matrix A x` as a bilinear map from coefficient matrices
and vector fields to vector fields. -/
def matLinear : Quad Coeff →ₗ[ℝ] HV →ₗ[ℝ] HV := LinearMap.mk₂ ℝ matrix
  (fun A B x => vector_ext (row_add A.1 B.1 x) (row_add A.2 B.2 x))
  (fun r A x => vector_ext (row_scale r A.1 x) (row_scale r A.2 x))
  (fun A x y => vector_ext (add_row A.1 x y) (add_row A.2 x y))
  (fun r A x => vector_ext (scale_row A.1 r x) (scale_row A.2 r x))

/-- The multiplication operator: `op A` is pointwise multiplication of vector fields in `HV`
by the coefficient matrix `A`, and `op` is continuous and bilinear in `(A, x)`. Coefficient
matrices carry the supremum norm of their four entries. -/
def op : Hom (Quad Coeff) (Hom HV HV) := matLinear.mkContinuous₂ 4 matrix_le

/-- The bilinear multiplication operator `op` has operator norm at most `4`; consequently
`‖op A x‖ ≤ 4 * ‖A‖ * ‖x‖`. -/
lemma op_norm : ‖op‖ ≤ 4 := matLinear.mkContinuous₂_norm_le (by norm_num) matrix_le

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Precomposition with a continuous linear map `L : E → F`, as a continuous linear map
`(F →L P) → (E →L P)`, `A ↦ A ∘ L`. -/
def pre (L : Hom E F) : Hom (Hom F P) (Hom E P) :=
  ContinuousLinearMap.precomp P L

/-- The multiplication operator restricted to solenoidal fields: `restrictSol A : Sol → HV` is
`op A` composed with the inclusion of `free`; continuous and linear in `A`. -/
def restrictSol : Hom (Quad Coeff) (Hom Sol HV) :=
  (pre (P:=HV) (E:=Sol) (F:=HV) free.subtypeL).comp op

/-- The restricted multiplication operator has norm at most `4`. -/
lemma restrictSol_norm : ‖restrictSol‖ ≤ 4 := by
  apply opNorm_le_bound _ (by norm_num)
  intro a
  apply (opNorm_comp_le (op a) free.subtypeL).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) free.norm_subtypeL_le).trans
    (op.le_of_opNorm_le op_norm _)

/-- The adjoint of multiplication by `A` is multiplication by the transpose:
`⟪op A x, y⟫ = ⟪x, op (turn A) y⟫`. -/
lemma op_pair (A : Quad Coeff) (x y : HV) : ⟪op A x,y⟫ = ⟪x,op (turn A) y⟫ := by
  change ⟪matrix A x,y⟫ = ⟪x,matrix (turn A) y⟫
  simp only [dot,matrix,vector_x,vector_y,row,inner_add_left,inner_add_right,balanced,turn]
  ring

/-- The Hilbert adjoint of `restrictSol A : Sol → HV` is multiplication by the transpose
followed by the Leray projection: `(restrictSol A)† y = P (op (turn A) y)`. -/
lemma restrictSol_adj (A : Quad Coeff) (y : HV) :
    adjoint (restrictSol A) y = free.orthogonalProjectionOnto (op (turn A) y) := by
  refine ext_inner_left ℝ fun x => ?_
  rw [adjoint_inner_right,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact op_pair A x.val y

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- The inner product of `HV` as an integral: for `u, v ∈ HV` the pointwise dot product
`a ↦ u(a) · v(a)` is integrable and `⟪u,v⟫ = ∫ u(a) · v(a) da`. -/
lemma inner_plane (u v : HV) :
    Integrable (fun a => pair (pos u a) (pos v a)) volume ∧
    ⟪u,v⟫ = ∫ a, pair (pos u a) (pos v a) := by
  have i (x y : H) : Integrable (fun z => x z * y z) volume := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜:=ℝ) x y
  refine ⟨(i _ _).add (i _ _),?_⟩
  rw [dot,scalar_pair EventuallyEq.rfl EventuallyEq.rfl,
    scalar_pair EventuallyEq.rfl EventuallyEq.rfl,
    ← integral_add (i _ _) (i _ _)]
  rfl

/-- The squared norm of `u ∈ HV` is the integral of the pointwise squared length:
`‖u‖² = ∫ u(a) · u(a) da`. -/
lemma mass (u : HV) : ‖u‖^2 = ∫ a, pair (pos u a) (pos u a) :=
  (real_inner_self_eq_norm_sq u).symm.trans (inner_plane u u).2

/-- The squared Euclidean length `x₁² + x₂²` of a plane vector. -/
def sq (x : Plane) := pair x x

/-- A pointwise lower bound gives an `L²` lower bound: if `K ≥ 0` and
`|v|² ≤ K² |A(x) v|²` for every point `x` and every `v ∈ ℝ²`, then `‖u‖ ≤ K * ‖op A u‖` for all
`u ∈ HV`. -/
lemma lower_op (A : Quad Coeff) {K : ℝ} (k : 0 ≤ K)
    (h : ∀ x v, sq v ≤ K^2*sq (times (val A x) v)) (u : HV) :
    ‖u‖ ≤ K*‖op A u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mass,mass,← integral_const_mul]
  refine integral_mono_ae (inner_plane u u).1
    ((inner_plane (op A u) _).1.const_mul _) ?_
  filter_upwards [matrix_eq A u] with a e
  change pair (pos u a) (pos u a) ≤ K^2*pair (pos (matrix A u) a) (pos (matrix A u) a)
  rw [e]
  exact h _ _

/-- A pointwise sign condition integrates to an `L²` one: if
`-|A(x) v|² ≤ T² (A(x) v) · (C(x) v)` for every point `x` and every `v ∈ ℝ²`, then
`-‖op A u‖² ≤ T² ⟪op A u, op C u⟫` for all `u ∈ HV`. -/
lemma pressure_op (A C : Quad Coeff) (T : ℝ)
    (h : ∀ x v, -sq (times (val A x) v) ≤
      T^2 * pair (times (val A x) v) (times (val C x) v)) (u : HV) :
    -‖op A u‖^2 ≤ T^2 * ⟪op A u,op C u⟫ := by
  rw [mass,(inner_plane _ _).2,← integral_neg,← integral_const_mul]
  refine integral_mono_ae (inner_plane _ _).1.neg
    ((inner_plane _ _).1.const_mul _) ?_
  filter_upwards [matrix_eq A u,matrix_eq C u] with a e f
  change -pair (pos (matrix A u) a) (pos (matrix A u) a) ≤
    T^2*pair (pos (matrix A u) a) (pos (matrix C u) a)
  rw [e,f]
  exact h _ _

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- Almost everywhere, the value of the translated field `travel x v` at `y` is the value of
`v` at `y + x`. -/
lemma pos_travel (x : Plane) (v : HV) :
    pos (travel x v) =ᵐ[volume] fun y => pos v (y+x) := by
  filter_upwards [shift_ae x v.fst,shift_ae x v.snd] with a b c
  exact Prod.ext b c

/-- `Adjacent x A B` says that the coefficient matrix `B` is `A` translated by `x`:
`B(y) = A(y + x)` for every `y`. -/
def Adjacent (x : Plane) (A B : Quad Coeff) :=
  ∀ y, val B y = val A (y+x)

/-- If `B` is `A` translated by `x`, then the transpose of `B` is the transpose of `A`
translated by `x`. -/
lemma Adjacent.turn' {x : Plane} {A B : Quad Coeff} (h : Adjacent x A B) :
    Adjacent x (turn A) (turn B) := fun y => congrArg turn (h y)

/-- Multiplication operators intertwine translations: if `B(y) = A(y + x)` for all `y`, then
`op B (travel x y) = travel x (op A y)` for every `y ∈ HV`. -/
lemma Adjacent.steady {x : Plane} {A B : Quad Coeff} (h : Adjacent x A B)
    (y : HV) : op B (travel x y) = travel x (op A y) := by
  apply pos_ext
  apply (matrix_eq B _).trans
  apply EventuallyEq.trans _ (pos_travel _ _).symm
  have w : ∀ᵐ a : Plane ∂volume,
      pos (op A y) (a+x) = times (val A (a+x)) (pos y (a+x)) :=
    (measurePreserving_add_right volume x).quasiMeasurePreserving.ae (matrix_eq A y)
  filter_upwards [w,pos_travel x y] with a e f
  rw [e,f,h a]

/-- Translation by `a` on the solenoidal space `Sol`, the restriction of `travel a` (which
preserves `free` by `travel_free`). -/
def carrySol (a : Plane) : Hom Sol Sol :=
  ((travel a).comp free.subtypeL).codRestrict free (fun y => travel_free a y.property)

/-- The underlying field of `carrySol x y` is `travel x y`. -/
lemma carrySol_val (x : Plane) (y : Sol) : (carrySol x y).val = travel x y.val := rfl

/-- The Leray projection onto `Sol` commutes with translations:
`P (travel x v) = carrySol x (P v)`. -/
lemma carrySol_projection (x : Plane) (v : HV) :
    free.orthogonalProjectionOnto (travel x v) = carrySol x (free.orthogonalProjectionOnto v) :=
  Subtype.ext (commute x v)

/-- If `B(y) = A(y + x)` for all `y`, then on solenoidal fields
`restrictSol B (carrySol x y) = travel x (restrictSol A y)`. -/
lemma Adjacent.op_move {x : Plane} {A B : Quad Coeff} (h : Adjacent x A B)
    (y : Sol) : restrictSol B (carrySol x y) = travel x (restrictSol A y) :=
  h.steady y.val

/-- If `B(y) = A(y + x)` for all `y`, then the adjoints intertwine translations:
`(restrictSol B)† (travel x y) = carrySol x ((restrictSol A)† y)`. -/
lemma Adjacent.adjoint_move {x : Plane} {A B : Quad Coeff} (h : Adjacent x A B)
    (y : HV) :
    adjoint (restrictSol B) (travel x y) = carrySol x (adjoint (restrictSol A) y) := by
  rw [restrictSol_adj,restrictSol_adj,h.turn'.steady,carrySol_projection]

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
open Endpoint

/-- The closed time interval `[0,T]` as a type. -/
abbrev Time (T : ℝ) := ↥(Icc (0:ℝ) T)
/-- Continuous real-valued paths on `[0,T]`, with the supremum norm. -/
abbrev Line (T : ℝ) := Path T ℝ
variable {T : ℝ} (ht : 0<T)

/-- The initial time `0` as a point of `[0,T]` (given `0 < T`). -/
def start : Time T := ⟨0,le_rfl,ht.le⟩
/-- The final time `T` as a point of `[0,T]` (given `0 < T`). -/
def finish : Time T := ⟨T,ht.le,le_rfl⟩

/-- `Rate ht x y` says that the continuous path `y` is the time derivative of the continuous
path `x` on `[0,T]`, in integrated form: `x t - x 0 = ∫₀ᵗ y` for every `t ∈ [0,T]`. -/
def Rate (x y : Path T E) := ∀ t : Time T,
  x t - x (start ht) = Endpoint.anti ht y t.val

/-- The function `t ↦ x 0 + ∫₀ᵗ y` on all of `ℝ`, where `y` is extended to `ℝ` by its endpoint
values (`y 0` for `t ≤ 0`, `y T` for `t ≥ T`). Under `Rate ht x y` it agrees with the path `x`
on `[0,T]` (`Rate.eq`), and it has derivative `y t` at every `t ∈ [0,T]` (`contPath_d`). -/
def contPath (x y : Path T E) (t : ℝ) := x (start ht) + Endpoint.anti ht y t

variable [CompleteSpace E] [CompleteSpace F] {ht} {x y : Path T E}

omit [CompleteSpace E] in
/-- If `y` is the rate of `x`, then `contPath ht x y` agrees with `x` on `[0,T]`. -/
lemma Rate.eq (r : Rate ht x y) (t : Time T) : contPath ht x y t.val = x t := by
  rw [contPath,← r t]
  abel

/-- For paths `x, y` in a real Banach space, `contPath ht x y` is continuous on `ℝ`. -/
lemma contPath_c (x y : Path T E) (ht : 0 < T) : Continuous (contPath ht x y) :=
  continuous_const.add (anti_c ht y)

/-- For paths `x, y` in a real Banach space and every `t ∈ [0,T]` (endpoints included),
`contPath ht x y` has two-sided derivative `y t` at `t`. -/
lemma contPath_d (x y : Path T E) (ht : 0<T) (t : Time T) :
    HasDerivAt (contPath ht x y) (y t) t.val := by
  have e := anti_d ht y t
  rw [Endpoint.extend_eq ht y _ t.property] at e
  exact e.const_add _

/-- Criterion for `Rate`: if a function `z : ℝ → E` (with `E` a real Banach space) agrees with
the path `x` on `[0,T]` and has derivative `y t` at every `t ∈ [0,T]`, then `y` is the rate
of `x`. This is `intervalIntegral.integral_eq_sub_of_hasDerivAt` in the language of `Rate`. -/
lemma rate_of_deriv {z : ℝ → E} (c : ∀ t : Time T, z t.val = x t)
    (d : ∀ t : Time T, HasDerivAt z (y t) t.val) : Rate ht x y := by
  intro t
  have e (i : ℝ) (hi : i ∈ uIcc 0 t.val) :
      HasDerivAt z (Endpoint.extend ht y i) i := by
    rw [uIcc_of_le t.property.1] at hi
    have h : i ∈ Icc 0 T := ⟨hi.1,hi.2.trans t.property.2⟩
    rw [Endpoint.extend_eq ht _ _ h]
    exact d ⟨i,h⟩
  rw [← c,← c]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt e
    ((extend_c ht y).intervalIntegrable _ _)).symm

/-- A continuous linear map commutes with the primitive: the integral `∫₀ᵗ` of the path
`s ↦ L (x s)` equals `L (∫₀ᵗ x)`, for every real `t` and Banach spaces `E`, `F`. This is
`ContinuousLinearMap.intervalIntegral_comp_comm` for the extended path. -/
lemma anti_map (L : Hom E F) (ht : 0 < T) (x : Path T E) (t : ℝ) :
    Endpoint.anti ht (onPath (Time T) L x) t = L (Endpoint.anti ht x t) :=
  L.intervalIntegral_comp_comm ((extend_c ht x).intervalIntegrable 0 t)

/-- Rates are preserved by continuous linear maps: if `y` is the rate of `x`, then
`t ↦ L (y t)` is the rate of `t ↦ L (x t)`. -/
lemma Rate.map (r : Rate ht x y) (L : Hom E F) :
    Rate ht (onPath (Time T) L x) (onPath (Time T) L y) := by
  intro t
  rw [onPath_apply,onPath_apply,anti_map,← map_sub,r]

/-- Rates can be checked in coordinates: if `Z j : E → F` is a norm-detecting family and, for
every `j`, the path `Z j ∘ y` is the rate of `Z j ∘ x`, then `y` is the rate of `x`. -/
lemma Rate.of_detect {J : Type*} {Z : J → Hom E F} (m : Detect Z)
    (a : ∀ j, Rate ht (onPath (Time T) (Z j) x) (onPath (Time T) (Z j) y)) :
    Rate ht x y := by
  intro t
  apply m.ext
  intro j
  rw [map_sub,← anti_map]
  exact a j t

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
open Endpoint
variable {T : ℝ} {ht : 0<T} [CompleteSpace E] [CompleteSpace F] {x y : Path T E}

/-- The defect of the rate identity at time `t`, as a continuous linear map of the pair of
paths: `endpointMap ht t (x, y) = x t - x 0 - ∫₀ᵗ y`. It vanishes for all `t` exactly when `y`
is the rate of `x` (`Rate.iff_map`). -/
def endpointMap (ht : 0<T) (t : Time T) : Hom (Path T E × Path T E) E :=
  ((timeEval (E:=E) t - timeEval (E:=E) (start ht)).comp (fst ℝ (Path T E) (Path T E)))
    - (((timeEval (E:=E) t).comp (integrate (V:=E) ht)).comp (snd ℝ (Path T E) (Path T E)))

/-- `endpointMap ht t (x, y) = 0` if and only if `x t - x 0 = ∫₀ᵗ y`. -/
lemma Rate.test (t : Time T) :
    endpointMap ht t (x,y) = 0 ↔ x t - x (start ht) = Endpoint.anti ht y t := sub_eq_zero

/-- `y` is the rate of `x` if and only if `endpointMap ht t (x, y) = 0` for every
`t ∈ [0,T]`; this expresses `Rate` as the vanishing of continuous linear maps. -/
lemma Rate.iff_map : Rate ht x y ↔ ∀ t, endpointMap ht t (x,y) = 0 :=
  forall_congr' fun t => (Rate.test t).symm

/-- A constant path has rate `0`. -/
lemma Rate.const (ht : 0<T) (x : E) :
    Rate ht (ContinuousMap.const _ x) 0 :=
  rate_of_deriv (z:=fun _ => x) (fun _ => rfl) fun _ => hasDerivAt_const _ _

/-- The zero path has rate `0`. -/
lemma Rate.zero (ht : 0<T) : Rate ht (0:Path T E) 0 := Rate.const ht 0

/-- Rates add: if `y` is the rate of `x` and `w` the rate of `z`, then `y + w` is the rate of
`x + z`. -/
lemma Rate.add {z w : Path T E} (a : Rate ht x y) (b : Rate ht z w) :
    Rate ht (x+z) (y+w) :=
  Rate.iff_map.mpr fun t => by
    change endpointMap ht t ((x,y)+(z,w)) = _
    rw [map_add,Rate.iff_map.mp a,Rate.iff_map.mp b,zero_add]

/-- If `y` is the rate of `x` and `w` the rate of `z`, then `y - w` is the rate of `x - z`. -/
lemma Rate.sub {z w : Path T E} (a : Rate ht x y) (b : Rate ht z w) :
    Rate ht (x-z) (y-w) :=
  Rate.iff_map.mpr fun t => by
    change endpointMap ht t ((x,y)-(z,w)) = _
    rw [map_sub,Rate.iff_map.mp a,Rate.iff_map.mp b,sub_zero]

/-- If `y` is the rate of `x`, then `r • y` is the rate of `r • x` for every real `r`. -/
lemma Rate.scale (a : Rate ht x y) (r : ℝ) : Rate ht (r • x) (r • y) :=
  Rate.iff_map.mpr fun t => by
    change endpointMap ht t (r • (x,y)) = _
    rw [map_smul,Rate.iff_map.mp a,smul_zero]

/-- Leibniz rule for real-valued paths: if `y` is the rate of `x` and `w` the rate of `z`, then
`y * z + x * w` is the rate of the pointwise product `x * z`. -/
lemma Rate.mul {x y z w : Line T} (a : Rate ht x y) (b : Rate ht z w) :
    Rate ht (x*z) (y*z+x*w) := by
  refine rate_of_deriv (z:=fun t => contPath ht x y t * contPath ht z w t)
    (fun t => by rw [a.eq t,b.eq t];rfl) ?_
  intro t
  have e := (contPath_d x y ht t).mul (contPath_d z w ht t)
  rw [a.eq t,b.eq t] at e
  exact e

/-- Rates of pairs: if `y` is the rate of `x` in `E` and `w` the rate of `z` in `F`, and `u`,
`v` are the paths in `E × F` with `u t = (x t, z t)` and `v t = (y t, w t)`, then `v` is the
rate of `u`. -/
lemma Rate.pair {z w : Path T F} {u v : Path T (E × F)}
    (a : Rate ht x y) (b : Rate ht z w)
    (s : ∀ t, u t = (x t,z t)) (l : ∀ t, v t = (y t,w t)) : Rate ht u v := by
  refine rate_of_deriv (z:=fun t => (contPath ht x y t,contPath ht z w t))
    (fun t => by rw [a.eq t,b.eq t,s t]) ?_
  intro t
  rw [l t]
  exact (contPath_d x y ht t).prodMk (contPath_d z w ht t)

/-- Rates are preserved by parameter derivatives: if `u, v : P → Path T E` are smooth and
`v p` is the rate of `u p` for every `p`, then the directional derivative `column d v p` is the
rate of `column d u p`, for all `d, p : P`. -/
lemma Rate.col {u v : P → Path T E} (s : ContDiff ℝ ∞ u) (a : ContDiff ℝ ∞ v)
    (e : ∀ p, Rate ht (u p) (v p)) (d p : P) : Rate ht (column d u p) (column d v p) := by
  apply Rate.iff_map.mpr
  intro t
  have h : (fun q => endpointMap ht t (u q,v q)) = fun _ => 0 :=
    funext fun q => Rate.iff_map.mp (e q) t
  have r := ((endpointMap ht t).hasFDerivAt.comp p
    ((s.differentiable (by simp) p).hasFDerivAt.prodMk
      (a.differentiable (by simp) p).hasFDerivAt))
  rw [Function.comp_def,h] at r
  exact DFunLike.congr_fun (r.unique (hasFDerivAt_const _ p)) d

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
open Endpoint
variable {T : ℝ} {ht : 0<T} [CompleteSpace E] [CompleteSpace F] {x y : Path T E}


omit [CompleteSpace E] in
/-- Rates of operator-valued paths can be checked on vectors: if `x, y` are paths of continuous
linear maps `E → F` (`F` a real Banach space) and, for every `v : E`, the path `t ↦ y t v` is
the rate of `t ↦ x t v`, then `y` is the rate of `x`. -/
lemma Rate.on_operator {x y : Path T (Hom E F)}
    (h : ∀ v, Rate ht (onPath (Time T) (ContinuousLinearMap.apply ℝ F v) x)
      (onPath (Time T) (ContinuousLinearMap.apply ℝ F v) y)) : Rate ht x y := by
  intro t
  apply ContinuousLinearMap.ext
  intro v
  have e := h v t
  rw [anti_map] at e
  exact e

/-- Continuous paths `[0,T] → Y`; a synonym of `Endpoint.Path T Y`. -/
abbrev Track (T : ℝ) (Y : Type*) [NormedAddCommGroup Y] := Path T Y

/-- The path of Hessians of a time-dependent 2-jet `m`: `t ↦` the second component of
`atTime t m`, a continuous path in `Hess`. -/
def hessianPath (m : JetSpace (Time T)) : Track T Hess :=
  ⟨fun t => (atTime t m).2,(atTime_continuous m).snd⟩

variable {ι : Hom Plane P} {u v : P → Path T H}

/-- Entries of the Hessian path: for smooth `u : P → Path T H`, applying the Hessian path of
the 2-jet of `u` at `p` to `a` and then `b` gives the path `column (ι a) (column (ι b) u) p`,
the iterated directional derivative of `u`. -/
lemma hessian_apply (h : ContDiff ℝ ∞ u) (ι : Hom Plane P) (p : P) (a b : Plane) :
    onPath (Time T) (ContinuousLinearMap.apply ℝ H b)
      (onPath (E:=Hess) (F:=Hom Plane H) (Time T) (ContinuousLinearMap.apply ℝ (Hom Plane H) a)
        (hessianPath (restrictJet ι u p))) = column (ι a) (column (ι b) u) p := by
  have e : column (ι b) u = ⇑(ContinuousLinearMap.apply ℝ (Path T H) b) ∘ diff ι u := rfl
  rw [e,column_map (diff_smooth h _)]
  rfl

/-- If `u, v : P → Path T H` are smooth and `v p` is the rate of `u p` for every `p`, then the
Hessian path of the 2-jet of `v` at `p` is the rate of the Hessian path of the 2-jet of `u`
at `p`. -/
lemma Rate.hessian (s : ContDiff ℝ ∞ u) (a : ContDiff ℝ ∞ v)
    (h : ∀ p, Rate ht (u p) (v p)) (ι : Hom Plane P) (p : P) :
    Rate ht (hessianPath (restrictJet ι u p)) (hessianPath (restrictJet ι v p)) := by
  apply Rate.on_operator
  intro x
  apply Rate.on_operator
  intro y
  rw [hessian_apply s,hessian_apply a]
  exact Rate.col (column_smooth s _) (column_smooth a _) (Rate.col s a h _) _ _

/-- The path `t ↦ atTime t m` of a time-dependent 2-jet `m`, a continuous path in
`H × Hess`. -/
def fullPath (m : JetSpace (Time T)) : Track T (H × Hess) :=
  ⟨fun t => atTime t m,atTime_continuous m⟩

/-- Rates of pairs followed by a functional: under the hypotheses of `Rate.pair`
(`u = (x, z)` and `v = (y, w)` componentwise, with `y`, `w` the rates of `x`, `z`), for every
continuous linear `L : E × F → ℝ` the path `L ∘ v` is the rate of `L ∘ u`. -/
lemma Rate.combine {z w : Path T F} {u v : Path T (E × F)}
    (a : Rate ht x y) (b : Rate ht z w)
    (s : ∀ t, u t = (x t,z t)) (l : ∀ t, v t = (y t,w t)) (L : Hom (E × F) ℝ) :
    Rate ht (onPath (Time T) L u) (onPath (Time T) L v) :=
  (Rate.pair a b s l).map L

set_option synthInstance.maxHeartbeats 150000 in
-- Instance search for the normed-space structure on `H × Hess` (operators on `L²`) is slow.
set_option maxHeartbeats 670000 in
-- Explicit heartbeat budget for this declaration: the elaborator must unify `Fiber.lift` with
-- `onPath evaluate` of the jet paths by unfolding definitions, which is expensive.
/-- Rates pass to the lifted representative: if `u, v : P → Path T H` are smooth and `v p` is
the rate of `u p` in `L²(ℝ²)` for every `p`, then `lift ι v p` is the rate of `lift ι u p` as
real-valued paths, for every `ι` and `p`. -/
lemma Rate.lift (s : ContDiff ℝ ∞ u) (a : ContDiff ℝ ∞ v)
    (h : ∀ p, Rate ht (u p) (v p)) (ι : Hom Plane P) (p : P) :
    Rate ht (Fiber.lift ι u p) (Fiber.lift ι v p) := by
  exact Rate.combine (u:=fullPath (restrictJet ι u p)) (v:=fullPath (restrictJet ι v p))
    (h p) (Rate.hessian s a h ι p) (fun _ => rfl) (fun _ => rfl) evaluate

/-- Time derivatives pass from `L²` classes to physical values: let `f`, `g` be continuous
fields representing the smooth families `u, v : P → Path T H` (`Graph ι u f`, `Graph ι v g`).
If `v p` is the rate of `u p` for every `p`, then `g p` is the rate of `f p` for every `p`. -/
lemma Rate.graph {f g : P → Line T} (b : Graph ι u f) (c : Graph ι v g)
    (s : ContDiff ℝ ∞ u) (a : ContDiff ℝ ∞ v)
    (cf : Continuous f) (cg : Continuous g)
    (h : ∀ p, Rate ht (u p) (v p)) (p : P) : Rate ht (f p) (g p) := by
  rw [b.eq_lift s cf,c.eq_lift a cg]
  exact Rate.lift s a h _ _

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  {f g : P → E} {u : P → F} {r s A B M : ℝ}
open Gevrey

/-- A Gevrey bound on the derivatives of positive order only: `High r A f` says that `r > 0`,
`f` is smooth, and there is an envelope `a` with `‖Dⁿf(p)‖ ≤ a n` for all `p`, `n` such that the
weighted sums `∑_{1 ≤ n < N} rⁿ/(n!)² a n` are at most `A` for every `N`. It differs from `Bound`
in leaving the size of `f` itself (order `0`) out of the sum. -/
structure High (r A : ℝ) (f : P → E) : Prop where
  /-- The Gevrey radius is positive. -/
  rad : 0<r
  /-- The map `f` is infinitely differentiable. -/
  smooth : ContDiff ℝ ∞ f
  /-- An envelope `a` bounds all iterated derivatives uniformly in the point, and its weighted
  partial sums over the orders `n ≥ 1` are at most `A`. -/
  jets : ∃ a : ℕ → ℝ, (∀ p n, ‖iteratedFDeriv ℝ n f p‖ ≤ a n) ∧
    ∀ N, size r N (positive a) ≤ A

/-- Shrinking the radius gains a factor on positive orders: for a nonnegative sequence `a` and
`0 < s ≤ r`, `size s N (positive a) ≤ (s / r) * size r N (positive a)`, where `positive a` is
`a` with its zeroth entry replaced by `0`. -/
lemma high_shrink {a : ℕ → ℝ} (nn : ∀ i, 0 ≤ a i) (hs : 0 < s) (h : s ≤ r) (N : ℕ) :
    size s N (positive a) ≤ (s/r)*size r N (positive a) := by
  have hr := hs.trans_le h
  rw [size,size,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  cases i with
  | zero => simp [positive]
  | succ n =>
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by simpa [positive] using nn (n+1))
    rw [weight,weight,pow_succ,pow_succ,mul_div_assoc']
    have u : s^n*s ≤ s/r*(r^n*r) := by
      rw [show s/r*(r^n*r)=r^n*s by field_simp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le h _) hs.le
    exact div_le_div_of_nonneg_right u (by positivity)

/-- If the sequence `a` is nonnegative, so is `positive a`. -/
lemma high_nn {a : ℕ → ℝ} (nn : ∀ i, 0 ≤ a i) (n : ℕ) : 0 ≤ positive a n := by
  unfold positive
  split
  · exact le_rfl
  exact nn n

/-- A full Gevrey bound implies the positive-order one with the same radius and constant. -/
lemma Bound.high (h : Bound r A f) : High r A f := by
  obtain ⟨a,b,k⟩ := h.jets
  refine ⟨h.rad,h.smooth,a,b,fun N => (Gevrey.mono h.rad.le ?_).trans (k N)⟩
  intro i _
  unfold positive
  split
  · exact envelope_nn' b _
  exact le_rfl

namespace High

/-- The constant of a `High` bound is nonnegative. -/
lemma nn (h : High r A f) : 0 ≤ A := by
  obtain ⟨a,b,k⟩ := h.jets
  exact (size_nn h.rad.le (high_nn (envelope_nn' b)) 0).trans (k 0)

/-- The constant of a `High` bound may be increased: `A ≤ B` gives `High r B f`. -/
lemma mono (h : High r A f) (e : A ≤ B) : High r B f := by
  obtain ⟨a,b,k⟩ := h.jets
  exact ⟨h.rad,h.smooth,a,b,fun N => (k N).trans e⟩

/-- Shrinking the radius of a `High` bound improves the constant proportionally: if
`High r A f` and `0 < s ≤ r`, then `High s (s / r * A) f`. -/
lemma shrink (h : High r A f) (hs : 0 < s) (e : s ≤ r) : High s (s/r*A) f := by
  obtain ⟨a,b,k⟩ := h.jets
  have := h.rad
  exact ⟨hs,h.smooth,a,b,fun N => (high_shrink (envelope_nn' b) hs e N).trans
    (mul_le_mul_of_nonneg_left (k N) (by positivity))⟩

/-- The radius of a `High` bound may be decreased with the same constant: `0 < s ≤ r` gives
`High s A f`. -/
lemma reduce (h : High r A f) (hs : 0 < s) (e : s ≤ r) : High s A f :=
  (h.shrink hs e).mono (mul_le_of_le_one_left h.nn ((div_le_one h.rad).mpr e))

/-- A positive-order bound together with a sup bound gives a full Gevrey bound: if
`High r A f` and `‖f p‖ ≤ B` for all `p`, then `Bound r (B + A) f`. -/
lemma full (h : High r A f) (b : ∀ p, ‖f p‖ ≤ B) : Bound r (B+A) f := by
  obtain ⟨a,t,k⟩ := h.jets
  let c := fun i => if i=0 then B else a i
  refine ⟨h.rad,h.smooth,c,?_,?_⟩
  · intro p n
    by_cases e : n=0
    · subst n;rw [norm_iteratedFDeriv_zero];exact b p
    simpa only [c,e,↓reduceIte] using t p n
  intro N
  have q : positive c = positive a := by
    funext i
    by_cases e : i=0 <;> simp [positive,c,e]
  cases N with
  | zero => exact by simpa [size] using add_nonneg ((norm_nonneg _).trans (b 0)) h.nn
  | succ n => rw [size_split,q];exact add_le_add le_rfl (k _)

end High

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  {f g : P → E} {u : P → F} {r s A B M : ℝ}
open Gevrey

/-- If the positive-order partial sums of `a` and `b` at radius `r` are bounded by `A` and `B`
for every length, then those of `a + b` are bounded by `A + B`. -/
lemma add_high {a b : ℕ → ℝ} (h : ∀ n, size r n (positive a) ≤ A)
    (k : ∀ n, size r n (positive b) ≤ B) (N : ℕ) :
    size r N (positive (fun i => a i+b i)) ≤ A+B := by
  rw [show positive (fun i => a i+b i) = fun i => positive a i + positive b i by
    funext i; by_cases e : i=0 <;> simp only [positive,e,↓reduceIte,add_zero]]
  exact mass_add h k _

namespace High

/-- `High` bounds add: `High r A f` and `High r B g` give `High r (A + B) (f + g)`. -/
lemma add (h : High r A f) (k : High r B g) : High r (A+B) (f+g) := by
  obtain ⟨a,ha,sa⟩ := h.jets
  obtain ⟨b,hb,sb⟩ := k.jets
  refine ⟨h.rad,h.smooth.add k.smooth,fun i => a i+b i,?_,add_high sa sb⟩
  intro p n
  rw [iteratedFDeriv_add_apply (h.smooth.contDiffAt.of_le (nat_infty n))
    (k.smooth.contDiffAt.of_le (nat_infty n))]
  exact (norm_add_le _ _).trans (add_le_add (ha p n) (hb p n))

/-- `High r A f` and `High r B u` give `High r (A + B)` for the pair `p ↦ (f p, u p)` (sup
norm on the product). -/
lemma pair (h : High r A f) (k : High r B u) :
    High r (A+B) (fun p => (f p,u p)) := by
  obtain ⟨a,ha,sa⟩ := h.jets
  obtain ⟨b,hb,sb⟩ := k.jets
  refine ⟨h.rad,h.smooth.prodMk k.smooth,fun i => a i+b i,?_,add_high sa sb⟩
  intro p n
  rw [iteratedFDeriv_prodMk h.smooth.contDiffAt k.smooth.contDiffAt (nat_infty n),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((ha p n).trans (le_add_of_nonneg_right (envelope_nn' hb n)))
    ((hb p n).trans (le_add_of_nonneg_left (envelope_nn' ha n)))

/-- `High` bounds pass through continuous linear maps: if `High r A f` and `‖L‖ ≤ M`, then
`High r (M * A) (L ∘ f)`. -/
lemma map (h : High r A f) (L : Hom E F) (e : ‖L‖ ≤ M) :
    High r (M*A) (fun p => L (f p)) := by
  obtain ⟨a,b,c⟩ := h.jets
  have n := (norm_nonneg L).trans e
  refine ⟨h.rad,L.contDiff.comp h.smooth,fun i => M*a i,?_,?_⟩
  · intro p i
    change ‖iteratedFDeriv ℝ i (⇑L ∘ f) p‖ ≤ _
    rw [L.iteratedFDeriv_comp_left h.smooth.contDiffAt (nat_infty i)]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul e (b p i) (norm_nonneg _) n)
  intro N
  rw [show positive (fun i => M*a i) = fun i => M*positive a i by
    funext i; by_cases z : i=0 <;> simp [positive,z],size_factor]
  exact mul_le_mul_of_nonneg_left (c N) n

/-- If `High r A f` and `‖L‖ ≤ 1`, then `High r A (L ∘ f)`. -/
lemma contract (h : High r A f) (L : Hom E F) (e : ‖L‖ ≤ 1) :
    High r A (fun p => L (f p)) := by simpa only [one_mul] using h.map L e

end High

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace I]
  [CompactSpace I] {ι : Hom Plane P} {u : P → C(I,H)} {f : P → C(I,ℝ)} {r A : ℝ}
  {g : P → C(I,ℝ)} {B s M : ℝ}


/-- A positive-order Gevrey bound passes from a field to its layer: if `Layer ι w f` and
`High r A f`, then `High r A w` for `w : P → C(I, Coeff)`. -/
lemma Layer.high {w : P → C(I,Coeff)} (l : Layer ι w f) (b : High r A f) :
    High r A w := by
  obtain ⟨a,k,t⟩ := b.jets
  let v (x : Plane) (p : P) := f (p+ι x)
  have h : Family v a := by
    refine ⟨envelope_nn' k,fun x => b.smooth.comp (contDiff_id.add contDiff_const),?_⟩
    intro x p n
    rw [show v x = (fun q => f (q+ι x)) by rfl,iteratedFDeriv_comp_add_right]
    exact k _ _
  have e (x : Plane) (p : P) : look x (w p) = v x p := ContinuousMap.ext fun i => l p i x
  exact ⟨b.rad,contDiff_infty.mpr fun n => (checks.regular h e n).1,a,
    fun p i => (checks.regular h e i).2 p,t⟩

/-- The point evaluations `b ↦ b a`, `a : Plane`, detect the supremum norm of `Coeff`. -/
lemma detectCoeff : Detect (fun a : Plane => BoundedContinuousFunction.evalCLM ℝ (β:=ℝ) a) :=
  ⟨fun _ _ h => (BoundedContinuousFunction.norm_le h).mpr⟩

/-- Rates pass from a field to its layer: let `v`, `w` be the layers of
`a, b : P → Line T` (`Layer ι v a`, `Layer ι w b`). If `b p` is the rate of `a p` for every
`p`, then `w p` is the rate of `v p`, as paths of bounded continuous coefficients, for
every `p`. -/
lemma Rate.layer {T : ℝ} {ht : 0<T} {v w : P → Endpoint.Path T Coeff}
    {a b : P → Line T} (f : Layer ι v a) (g : Layer ι w b)
    (r : ∀ p, Rate ht (a p) (b p)) (p : P) : Rate ht (v p) (w p) := by
  apply Rate.of_detect detectCoeff
  intro x
  have e : look x (v p) = a (p+ι x) := ContinuousMap.ext fun i => f p i x
  have d : look x (w p) = b (p+ι x) := ContinuousMap.ext fun i => g p i x
  change Rate ht (look x (v p)) (look x (w p))
  rw [e,d]
  exact r _

namespace Mult

/-- The constant of a `Mult` bound may be increased: `A ≤ B` gives `Mult ι r B f`. -/
lemma mono (a : Mult ι r A f) (h : A ≤ B) : Mult ι r B f := ⟨a.sup.mono h,a.path⟩
/-- The radius of a `Mult` bound may be decreased: `0 < s ≤ r` gives `Mult ι s A f`. -/
lemma shrink (a : Mult ι r A f) (k : 0<s) (h : s ≤ r) : Mult ι s A f := ⟨a.sup.shrink k h,a.path⟩

/-- A constant field `c` is a multiplier with constant `|c|`, for every radius `r > 0`. -/
lemma const (ι : Hom Plane P) (hr : 0<r) (c : ℝ) :
    Mult ι r |c| (fun _ : P => ContinuousMap.const I c) := by
  refine ⟨(Bound.const hr _).mono ?_,fun _ => ContinuousMap.const I
    (BoundedContinuousFunction.const Plane c),fun _ _ _ => rfl⟩
  exact (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun _ => le_rfl

/-- `Mult ι r A f` and `Mult ι r B g` give `Mult ι r (A + B) (f + g)`. -/
lemma add (a : Mult ι r A f) (b : Mult ι r B g) : Mult ι r (A+B) (f+g) := by
  obtain ⟨v,l⟩ := a.path
  obtain ⟨w,k⟩ := b.path
  exact ⟨a.sup.add b.sup,v+w,fun p t x => congrArg₂ (· + ·) (l p t x) (k p t x)⟩

/-- `Mult ι r A f` and `Mult ι r B g` give `Mult ι r (A + B) (f - g)`. -/
lemma sub (a : Mult ι r A f) (b : Mult ι r B g) : Mult ι r (A+B) (f-g) := by
  obtain ⟨v,l⟩ := a.path
  obtain ⟨w,k⟩ := b.path
  exact ⟨a.sup.sub b.sup,v-w,fun p t x => congrArg₂ (· - ·) (l p t x) (k p t x)⟩

/-- Multipliers form an algebra: `Mult ι r A f` and `Mult ι r B g` give
`Mult ι r (A * B) (f * g)`. -/
lemma mul (a : Mult ι r A f) (b : Mult ι r B g) : Mult ι r (A*B) (f*g) := by
  obtain ⟨v,l⟩ := a.path
  obtain ⟨w,k⟩ := b.path
  exact ⟨a.sup.mul b.sup,v*w,fun p t x => congrArg₂ (· * ·) (l p t x) (k p t x)⟩

end Mult

end
end BoussinesqWholePlane.Fiber
