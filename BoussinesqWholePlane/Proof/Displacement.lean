/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Field

/-!
# Calculus of displacement fields on a family of planes

Fields here are maps `f : P → C([0,T],ℝ)` on a real normed parameter space `P`, and a continuous
linear map `ι : ℝ × ℝ →L[ℝ] P` singles out the two plane directions: the fiber through `p` is
`a ↦ p + ι a`. Vector fields `Vec P T` are pairs of fields and matrix fields `Mat P T` are pairs
of rows. This module develops the spatial calculus along `ι` (gradient, Jacobian, divergence,
curl), the deformation gradient `F = I + Dx` and Jacobian determinant of a displacement `x`, and
the two exact identities behind the Newton correction of the material equations
`det F = 1`, `Fᵀ H ∈ 𝒱ᗮ`: the Piola identity for the area defect and the pull-back identity for
the momentum defect. It also provides the closure properties, under these operations, of
smoothness, of the Gevrey-2 energy and multiplier bounds, of time derivatives in the integrated
sense, of invariance under a set of periods, and of vanishing at a fixed time.

## Main definitions

* `dx`, `dy`, `grad`, `D`, `div`, `rot`: derivatives along the plane directions `ι ex`, `ι ey`.
* `frame`, `area`: the deformation gradient `I + Dx` and its determinant.
* `flux`: the field `J(z) = (z₁ ∂₂ z₂, -(z₁ ∂₁ z₂))` with `div J(z) = det Dz`.
* `Reg`, `Good`, `RegularMat`: smoothness of a field, of a vector field, of a matrix field.
* `Uniform`, `MatrixBound`, `HighMat`: componentwise and entrywise Gevrey-2 bounds.
* `dCost`: the constant bounding a Jacobian in the multiplier norm by the energy norm.
* `Gone`: a scalar field vanishes identically at a given time.

## Main results

* `Energy.grad`, `Energy.stream`: gradients of energy-bounded fields lie fiberwise in `freeᗮ`,
  rotated gradients in `free`.
* `VectorBound.div`, `VectorBound.rot`: energy-bounded fields in `free` are divergence free, those
  in `freeᗮ` are curl free.
* `piola`: `det (F + Dz) = det F + div ((adj F) z) + det Dz`.
* `repair_area`, `repair_momentum`: the exact updates of the area and momentum defects under a
  correction of the displacement.
* `VectorBound.der`, `VectorBound.flux`, `VectorBound.jac`: Gevrey-2 estimates for the Jacobian,
  the flux and the linearized momentum operator.

Companion: Sections "The material equations" and "Why the linearization has a useful sign"
(pp. 9 and 11) and "What is corrected at the two endpoints?" (p. 21).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

/-- Smoothness in the parameter: the map `f : P → E` between real normed spaces is `C^∞`. For a
`Field P T` the target is `C([0,T],ℝ)` with the sup norm, so this is joint smoothness in the
parameter `p ∈ P` of the whole time path. -/
abbrev Reg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P → E) :=
  ContDiff ℝ ∞ f
/-- Both components of the vector field `x : Vec P T` are `C^∞` maps `P → C([0,T],ℝ)`. -/
abbrev Good (x : Vec P T) := Both Reg x
/-- All four entries of the matrix field `F : Mat P T` are `C^∞` maps `P → C([0,T],ℝ)`. -/
abbrev RegularMat (F : Mat P T) := Each Reg F

/-- Derivative of the field `f` in the first plane direction: `dx ι f p = Df(p)(ι e₁)`, the Fréchet
derivative of `f : P → C([0,T],ℝ)` at the parameter `p` applied to the image under
`ι : ℝ × ℝ →L[ℝ] P` of `ex = (1,0)`. On a fiber `a ↦ f (p + ι a)` this is the partial derivative
`∂₁`. -/
def dx (ι : Hom Plane P) (f : Field P T) := column (ι ex) f
/-- Derivative of the field `f` in the second plane direction: `dy ι f p = Df(p)(ι e₂)` with
`ey = (0,1)`; on a fiber `a ↦ f (p + ι a)` this is the partial derivative `∂₂`. -/
def dy (ι : Hom Plane P) (f : Field P T) := column (ι ey) f
/-- Gradient of a scalar field along the plane directions: `grad ι f = (dx ι f, dy ι f)`. -/
def grad (ι : Hom Plane P) (f : Field P T) : Vec P T := (dx ι f,dy ι f)
/-- Jacobian matrix of the vector field `x = (x₁,x₂)` along the plane directions, stored by rows:
`D ι x = (grad ι x₁, grad ι x₂)`, so the entry in row `i` and column `j` is `∂ⱼ xᵢ`. -/
def D (ι : Hom Plane P) (x : Vec P T) : Mat P T := (grad ι x.1,grad ι x.2)
/-- Divergence along the plane directions: `div ι x = ∂₁ x₁ + ∂₂ x₂`. -/
def div (ι : Hom Plane P) (x : Vec P T) := dx ι x.1 + dy ι x.2
/-- Scalar curl along the plane directions: `rot ι x = ∂₁ x₂ - ∂₂ x₁`. -/
def rot (ι : Hom Plane P) (x : Vec P T) := dx ι x.2 - dy ι x.1
/-- The 2×2 identity matrix `((1,0),(0,1))`, stored by rows, over any type with `0` and `1`. -/
def unit {R : Type*} [Zero R] [One R] : Quad R := ((1,0),(0,1))
/-- Deformation gradient `F = I + Dx` of the map `y ↦ y + x(y)` whose displacement from the
identity is `x`; rows are stored as in `D`. -/
def frame (ι : Hom Plane P) (x : Vec P T) : Mat P T := unit + D ι x
/-- Jacobian determinant `det (I + Dx)` of the deformation with displacement `x`; the material
incompressibility equation is `area ι x = 1`. -/
def area (ι : Hom Plane P) (x : Vec P T) := det (frame ι x)
/-- The quadratic flux `J(z) = (z₁ ∂₂ z₂, -(z₁ ∂₁ z₂))` of a vector field `z = (z₁,z₂)`. For smooth
`z` its divergence is `det (Dz)` (`div_flux`). -/
def flux (ι : Hom Plane P) (z : Vec P T) : Vec P T := (z.1*dy ι z.2,-(z.1*dx ι z.2))
/-- Multiplication of a pair by a scalar on the left: `byScalar f (x₁,x₂) = (f * x₁, f * x₂)`. -/
def byScalar {R : Type*} [Mul R] (f : R) (x : Duo R) : Duo R := (f*x.1,f*x.2)
/-- Product `A B` of two 2×2 matrices stored by rows: row `i` of the result is `Bᵀ` applied to row
`i` of `A`. Over a commutative ring it satisfies `(A B) x = A (B x)` (`times_product`). -/
def product {R : Type*} [Mul R] [Add R] (A B : Quad R) : Quad R :=
  (times (turn B) A.1,times (turn B) A.2)

/-- The directional derivative `column v f p = Df(p) v` is additive on smooth fields:
`column v (f + g) = column v f + column v g` for `f`, `g` of class `C^∞`.
This is `column_add` for fields with values in the functions of time. -/
lemma col_add (v : P) (a : Reg f) (b : Reg g) :
    column v (f+g) = column v f + column v g := column_add a b v

/-- For smooth fields `f`, `g`, `column v (f - g) = column v f - column v g`.
This is `column_sub` for fields with values in the functions of time. -/
lemma col_sub (v : P) (a : Reg f) (b : Reg g) :
    column v (f-g) = column v f - column v g := column_sub a b v

/-- For every field `f` (no regularity assumed), `column v (-f) = -column v f`.
This is Mathlib's `fderiv_neg` evaluated at `v`, stated for functions. -/
lemma col_neg (v : P) (f : Field P T) : column v (-f) = -column v f := by
  funext p
  simp [column,fderiv_neg]

/-- Leibniz rule for the directional derivative of a pointwise product of smooth fields:
`column v (f * g) = column v f * g + f * column v g`.
This is `column_mul` for fields with values in the functions of time. -/
lemma col_mul (v : P) (a : Reg f) (b : Reg g) :
    column v (f*g) = column v f * g + f * column v g := column_mul a b v

/-- The directional derivative of a field that does not depend on the parameter `p` is zero.
This is Mathlib's `fderiv_fun_const` evaluated at `v`. -/
lemma col_const (v : P) (x : Line T) : column v (fun _ => x) = 0 := by
  funext p
  simp [column]

/-- The directional derivative of the zero field is zero. -/
lemma col_zero (v : P) : column v (0:Field P T) = 0 := col_const v 0
/-- The directional derivative of the constant field `1` is zero. -/
lemma col_one (v : P) : column v (1:Field P T) = 0 := col_const v 1

/-- Directional derivatives of a smooth field commute:
`column u (column v f) = column v (column u f)`. -/
lemma col_comm (u v : P) (a : Reg f) :
    column u (column v f) = column v (column u f) := funext (column_swap a u v)

/-- For a real constant `r` and a smooth field `f`, `column v (r • f) = r • column v f`.
This is Mathlib's `fderiv_const_smul` evaluated at `v`, stated for functions. -/
lemma col_smul (v : P) (r : ℝ) (a : Reg f) : column v (r • f) = r • column v f := by
  funext p
  simp [column,fderiv_const_smul (a.differentiable (by simp) p)]

/-- The directional derivative is additive in the direction:
`column (v + w) f = column v f + column w f`, for every field `f`.
This is `map_add` for the continuous linear map `fderiv ℝ f p`. -/
lemma col_dir_add (v w : P) (f : Field P T) :
    column (v+w) f = column v f + column w f := by funext p; exact map_add _ _ _

/-- The directional derivative is homogeneous in the direction: `column (r • v) f = r • column v f`,
for every field `f`. This is `map_smul` for the continuous linear map `fderiv ℝ f p`. -/
lemma col_dir_smul (r : ℝ) (v : P) (f : Field P T) :
    column (r • v) f = r • column v f := by funext p;exact map_smul _ _ _

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

/-- If `f` satisfies an energy bound `Energy ι r A f` (its fiberwise `L²` classes form a Gevrey
family in the parameter), then for every parameter `p` and time `t` the gradient `(∂₁ f, ∂₂ f)`
restricted to the fiber `a ↦ p + ι a` is represented by an element of `freeᗮ`, the orthogonal
complement in `L²(ℝ²;ℝ²)` of the solenoidal subspace `free`. -/
lemma Energy.grad (a : Energy ι r A f) : Located ι freeᗮ (Fiber.grad ι f) := by
  obtain ⟨u,k,e⟩ := a.rep
  intro p t
  have s := (timeEval (E:=H) t).contDiff.comp k.smooth
  have b := (timeEval (E:=ℝ) t).contDiff.comp a.smooth
  have m (v : P) := (e t).col s b v p
  have q (v : P) : ⇑(column v (⇑(timeEval t) ∘ u) p) =ᵐ[volume]
      fun z => column v f (p+ι z) t := by
    have j := m v
    rw [column_map a.smooth] at j
    exact j
  exact ⟨_,(e t).orbit.grad s p,Realizes.mk (q _) (q _)⟩

/-- If `f` satisfies an energy bound `Energy ι r A f`, then for every parameter `p` and time `t`
the rotated gradient `(-∂₂ f, ∂₁ f)` restricted to the fiber `a ↦ p + ι a` is represented by an
element of the solenoidal subspace `free` of `L²(ℝ²;ℝ²)`. -/
lemma Energy.stream (a : Energy ι r A f) : Located ι free (perp (Fiber.grad ι f)) := by
  obtain ⟨u,k,e⟩ := a.rep
  intro p t
  have s := (timeEval (E:=H) t).contDiff.comp k.smooth
  have b := (timeEval (E:=ℝ) t).contDiff.comp a.smooth
  have q (v : P) : ⇑(column v (⇑(timeEval t) ∘ u) p) =ᵐ[volume]
      fun z => column v f (p+ι z) t := by
    have j := (e t).col s b v p
    rw [column_map a.smooth] at j
    exact j
  exact ⟨_,(e t).orbit.stream s p,Realizes.mk
    ((Lp.coeFn_neg _).trans (q (ι ey)).neg) (q _)⟩

/-- A vector field with an energy bound `VectorBound ι r A x` has smooth components. -/
lemma VectorBound.good (h : VectorBound ι r A x) : Good x := ⟨h.x.smooth,h.y.smooth⟩

/-- A vector field with an energy bound whose restriction to every fiber and time lies in the
solenoidal subspace `free` is divergence free: `div ι x = 0` identically. -/
lemma VectorBound.div (h : VectorBound ι r A x) (m : Located ι free x) :
    Fiber.div ι x = 0 := by
  obtain ⟨u,k,e⟩ := h.x.rep
  obtain ⟨v,l,d⟩ := h.y.rep
  funext p
  apply ContinuousMap.ext
  intro t
  have q : vector (u p t) (v p t) ∈ free := m.member (Realizes.mk (e t p) (d t p))
  have j := divergence (p:=p) (e t) (d t)
    ((timeEval t).contDiff.comp k.smooth) ((timeEval t).contDiff.comp l.smooth)
    ((timeEval t).contDiff.comp h.x.smooth) ((timeEval t).contDiff.comp h.y.smooth) q
  rw [column_map h.x.smooth,column_map h.y.smooth] at j
  exact j

/-- A vector field with an energy bound whose restriction to every fiber and time lies in `freeᗮ`
is curl free: `rot ι x = 0` identically. -/
lemma VectorBound.rot (h : VectorBound ι r A x) (m : Located ι freeᗮ x) :
    Fiber.rot ι x = 0 := by
  obtain ⟨u,k,e⟩ := h.x.rep
  obtain ⟨v,l,d⟩ := h.y.rep
  funext p
  apply ContinuousMap.ext
  intro t
  have q : vector (u p t) (v p t) ∈ freeᗮ := m.member (Realizes.mk (e t p) (d t p))
  have j := curl (p:=p) (e t) (d t)
    ((timeEval t).contDiff.comp k.smooth) ((timeEval t).contDiff.comp l.smooth)
    ((timeEval t).contDiff.comp h.x.smooth) ((timeEval t).contDiff.comp h.y.smooth) q
  rw [column_map h.x.smooth,column_map h.y.smooth] at j
  exact j

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {R : Type*} [CommRing R]

/-- Over a commutative ring, the matrix-vector product `times A x = A x` is additive in the vector:
`A (x + y) = A x + A y`. -/
lemma times_add (A : Quad R) (x y : Duo R) : times A (x+y) = times A x + times A y := by
  apply Prod.ext <;> simp only [times,pair,Prod.fst_add,Prod.snd_add] <;> ring

/-- Over a commutative ring, `A (x - y) = A x - A y`. -/
lemma times_sub (A : Quad R) (x y : Duo R) : times A (x-y) = times A x - times A y := by
  apply Prod.ext <;> simp only [times,pair,Prod.fst_sub,Prod.snd_sub] <;> ring

/-- Over a commutative ring, the matrix-vector product is additive in the matrix:
`(A + B) x = A x + B x`. -/
lemma add_times (A B : Quad R) (x : Duo R) : times (A+B) x = times A x + times B x := by
  apply Prod.ext <;> simp only [times,pair,Prod.fst_add,Prod.snd_add] <;> ring

/-- Over a commutative ring, `(A - B) x = A x - B x`. -/
lemma sub_times (A B : Quad R) (x : Duo R) : times (A-B) x = times A x - times B x := by
  apply Prod.ext <;> simp only [times,pair,Prod.fst_sub,Prod.snd_sub] <;> ring

/-- The transpose `turn` is additive: `(A + B)ᵀ = Aᵀ + Bᵀ`. -/
lemma turn_add (A B : Quad R) : turn (A+B) = turn A + turn B := rfl
/-- The transpose commutes with subtraction: `(A - B)ᵀ = Aᵀ - Bᵀ`. -/
lemma turn_sub (A B : Quad R) : turn (A-B) = turn A - turn B := rfl
omit [CommRing R] in
/-- The transpose is an involution: `(Aᵀ)ᵀ = A`. -/
lemma turn_turn (A : Quad R) : turn (turn A) = A := rfl

/-- Over a commutative ring, the adjugate `cof A` is a left inverse of `A` up to the determinant:
`cof A (A x) = (det A) x`. -/
lemma cof_times (A : Quad R) (x : Duo R) :
    times (cof A) (times A x) = byScalar (det A) x := by
  apply Prod.ext <;> simp only [times,cof,pair,det,byScalar] <;> ring

/-- Over a commutative ring, `A (cof A x) = (det A) x`, where `cof A` is the adjugate of the 2×2
matrix `A`. -/
lemma times_cof (A : Quad R) (x : Duo R) :
    times A (times (cof A) x) = byScalar (det A) x := by
  apply Prod.ext <;> simp only [times,cof,pair,det,byScalar] <;> ring

/-- Over a commutative ring, the matrix product acts by composition: `(A B) x = A (B x)`. -/
lemma times_product (A B : Quad R) (x : Duo R) :
    times (product A B) x = times A (times B x) := by
  apply Prod.ext <;> simp only [times,pair,product,turn] <;> ring

/-- Over a commutative ring, `A 0 = 0` for the matrix-vector product. -/
lemma times_zero (A : Quad R) : times A 0 = 0 := by
  apply Prod.ext <;> simp [times,pair]

/-- Over a commutative ring, the identity matrix acts trivially: `unit x = x`. -/
lemma unit_times (x : Duo R) : times unit x = x := by
  apply Prod.ext <;> simp [times,pair,unit]

/-- Over a commutative ring, multiplying a pair by the scalar `1` leaves it unchanged. -/
lemma one_byScalar (x : Duo R) : byScalar 1 x = x := one_smul R x

/-- Over a commutative ring, `byScalar (a - b) x = byScalar a x - byScalar b x`. -/
lemma sub_byScalar (a b : R) (x : Duo R) :
    byScalar (a-b) x = byScalar a x - byScalar b x := sub_smul a b x

/-- Over a commutative ring and for fixed matrices `F G L C`, the operator
`jac F G L C x y z = Fᵀ (L x + 2 G y + F z) - Cᵀ (F x)` is additive jointly in the three vector
arguments. -/
lemma jac_add (F G L C : Quad R) (x y z x' y' z' : Duo R) :
    jac F G L C (x+x') (y+y') (z+z') = jac F G L C x y z + jac F G L C x' y' z' := by
  simp only [jac,acc,times_add]
  abel

/-- Over a commutative ring and for fixed matrices `F G L C`, the operator `jac F G L C` commutes
with subtraction jointly in its three vector arguments. -/
lemma jac_sub (F G L C : Quad R) (x y z x' y' z' : Duo R) :
    jac F G L C (x-x') (y-y') (z-z') = jac F G L C x y z - jac F G L C x' y' z' := by
  simp only [jac,acc,times_add,times_sub]
  abel

/-- Over a commutative ring, the transpose is the adjoint for the bilinear pairing
`pair x y = x₁ y₁ + x₂ y₂`: `(A x) · y = x · (Aᵀ y)`. -/
lemma times_pair (A : Quad R) (x y : Duo R) :
    pair (times A x) y = pair x (times (turn A) y) := by
  simp only [times,pair,turn]
  ring

/-- Over a commutative ring, the rank one matrix `outer x y = x ⊗ y` acts by
`(x ⊗ y) z = (y · z) x`. -/
lemma times_outer (x y z : Duo R) : times (outer x y) z = byScalar (pair y z) x := by
  apply Prod.ext <;> simp only [times,outer,byScalar,pair] <;> ring

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

/-- The gradient along `ι` of a smooth field has smooth components. -/
lemma Reg.grad (a : Reg f) (ι : Hom Plane P) : Good (Fiber.grad ι f) :=
  ⟨column_smooth a _,column_smooth a _⟩

/-- The product `byScalar f x = (f x₁, f x₂)` of a smooth scalar field and a vector field with
smooth components has smooth components. -/
lemma Reg.byScalar (a : Reg f) (b : Good x) : Good (Fiber.byScalar f x) :=
  ⟨a.mul b.x,a.mul b.y⟩

/-- The Jacobian matrix `D ι x` of a vector field with smooth components has smooth entries. -/
lemma Good.D (a : Good x) (ι : Hom Plane P) : RegularMat (Fiber.D ι x) :=
  ⟨a.x.grad ι,a.y.grad ι⟩

/-- The sum of two vector fields with smooth components has smooth components. -/
lemma Good.add (a : Good x) (b : Good y) : Good (x+y) := ⟨a.x.add b.x,a.y.add b.y⟩
/-- The difference of two vector fields with smooth components has smooth components. -/
lemma Good.sub (a : Good x) (b : Good y) : Good (x-y) := ⟨a.x.sub b.x,a.y.sub b.y⟩
/-- The negative of a vector field with smooth components has smooth components. -/
lemma Good.neg (a : Good x) : Good (-x) := ⟨a.x.neg,a.y.neg⟩
/-- The rotation `perp x = (-x₂, x₁)` of a vector field with smooth components has smooth
components. -/
lemma Good.perp (a : Good x) : Good (Fiber.perp x) := ⟨a.y.neg,a.x⟩
/-- The divergence along `ι` of a vector field with smooth components is smooth. -/
lemma Good.div (a : Good x) (ι : Hom Plane P) : Reg (Fiber.div ι x) :=
  (column_smooth a.x _).add (column_smooth a.y _)

/-- The pointwise dot product `pair x y = x₁ y₁ + x₂ y₂` of two vector fields with smooth
components is smooth. -/
lemma Good.pair (a : Good x) (b : Good y) : Reg (Fiber.pair x y) :=
  (a.x.mul b.x).add (a.y.mul b.y)

/-- The flux `flux ι x = (x₁ ∂₂ x₂, -(x₁ ∂₁ x₂))` of a vector field with smooth components has
smooth components. -/
lemma Good.flux (a : Good x) (ι : Hom Plane P) : Good (Fiber.flux ι x) :=
  ⟨a.x.mul (column_smooth a.y _),(a.x.mul (column_smooth a.y _)).neg⟩

/-- The constant identity matrix field has smooth entries. -/
lemma RegularMat.unit : RegularMat (Fiber.unit : Mat P T) :=
  ⟨⟨contDiff_const,contDiff_const⟩,⟨contDiff_const,contDiff_const⟩⟩

/-- The matrix-vector product `F x` of a matrix field with smooth entries and a vector field with
smooth components has smooth components. -/
lemma RegularMat.times (a : RegularMat F) (b : Good x) : Good (Fiber.times F x) :=
  ⟨Good.pair a.x b,Good.pair a.y b⟩

/-- The transpose of a matrix field with smooth entries has smooth entries. -/
lemma RegularMat.turn (a : RegularMat F) : RegularMat (Fiber.turn F) :=
  ⟨⟨a.x.x,a.y.x⟩,⟨a.x.y,a.y.y⟩⟩

/-- The sum of two matrix fields with smooth entries has smooth entries. -/
lemma RegularMat.add (a : RegularMat F) (b : RegularMat G) : RegularMat (F+G) :=
  ⟨Good.add a.x b.x,Good.add a.y b.y⟩

/-- The deformation gradient `frame ι x = I + Dx` of a displacement with smooth components has
smooth entries. -/
lemma Good.frame (a : Good x) (ι : Hom Plane P) : RegularMat (Fiber.frame ι x) :=
  RegularMat.unit.add (a.D ι)

/-- The Jacobian matrix is additive on vector fields with smooth components:
`D ι (x + y) = D ι x + D ι y`. -/
lemma D_add (ι : Hom Plane P) (a : Good x) (b : Good y) : D ι (x+y) = D ι x + D ι y :=
  Prod.ext (Prod.ext (col_add _ a.x b.x) (col_add _ a.x b.x))
    (Prod.ext (col_add _ a.y b.y) (col_add _ a.y b.y))

/-- For vector fields `x`, `y` with smooth components, `D ι (x - y) = D ι x - D ι y`. -/
lemma D_sub (ι : Hom Plane P) (a : Good x) (b : Good y) : D ι (x-y) = D ι x - D ι y :=
  Prod.ext (Prod.ext (col_sub _ a.x b.x) (col_sub _ a.x b.x))
    (Prod.ext (col_sub _ a.y b.y) (col_sub _ a.y b.y))

/-- For displacements `x`, `y` with smooth components, the deformation gradient of the sum is
`frame ι (x + y) = frame ι x + D ι y`. -/
lemma frame_add (ι : Hom Plane P) (a : Good x) (b : Good y) :
    frame ι (x+y) = frame ι x + D ι y := by
  rw [frame,frame,D_add ι a b,add_assoc]

/-- The divergence is additive on vector fields with smooth components:
`div ι (x + y) = div ι x + div ι y`. -/
lemma div_add (ι : Hom Plane P) (a : Good x) (b : Good y) : div ι (x+y) = div ι x + div ι y := by
  simp only [div,dx,dy,Prod.fst_add,Prod.snd_add,col_add _ a.x b.x,col_add _ a.y b.y]
  abel

/-- For vector fields `x`, `y` with smooth components, `div ι (x - y) = div ι x - div ι y`. -/
lemma div_sub (ι : Hom Plane P) (a : Good x) (b : Good y) : div ι (x-y) = div ι x - div ι y := by
  simp only [div,dx,dy,Prod.fst_sub,Prod.snd_sub,col_sub _ a.x b.x,col_sub _ a.y b.y]
  abel

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

/-- The pointwise product of two smooth fields is smooth. This is Mathlib's `ContDiff.mul`. -/
lemma reg_mul (a : Reg f) (b : Reg g) : Reg (f*g) := a.mul b
/-- The negative of a smooth field is smooth. This is Mathlib's `ContDiff.neg`. -/
lemma reg_neg (a : Reg f) : Reg (-f) := a.neg
/-- The sum of two smooth fields is smooth. This is Mathlib's `ContDiff.add`. -/
lemma reg_add (a : Reg f) (b : Reg g) : Reg (f+g) := a.add b

/-- For a vector field `z` with smooth components, the divergence of its flux is the determinant of
its Jacobian: `div ι (flux ι z) = det (D ι z)`. The proof uses equality of mixed derivatives of
`z₂`. -/
lemma div_flux (ι : Hom Plane P) (a : Good z) : div ι (flux ι z) = det (D ι z) := by
  simp only [div,flux,dx,dy,D,grad,det,col_neg,col_mul _ a.x (column_smooth a.y _),
    col_comm (ι ex) (ι ey) a.y]
  ring

/-- Gradient of a dot product: for vector fields `x`, `z` with smooth components,
`grad ι (x · z) = (Dx)ᵀ z + (Dz)ᵀ x`. -/
lemma grad_pair (ι : Hom Plane P) (a : Good x) (b : Good z) :
    grad ι (pair x z) = times (turn (D ι x)) z + times (turn (D ι z)) x := by
  apply Prod.ext <;> simp only [grad,dx,dy,pair,D,turn,times,Prod.fst_add,Prod.snd_add,
    col_add _ (reg_mul a.x b.x) (reg_mul a.y b.y),col_mul _ a.x b.x,col_mul _ a.y b.y] <;> ring

/-- Piola identity for Jacobians without the identity part: for vector fields `x`, `z` with smooth
components, `det (D(x + z)) = det (Dx) + div (cof (Dx) z) + det (Dz)`, where `cof` is the
adjugate. -/
lemma piola_base (ι : Hom Plane P) (a : Good x) (b : Good z) :
    det (D ι (x+z)) = det (D ι x) + div ι (times (cof (D ι x)) z) + det (D ι z) := by
  rw [D_add _ a b]
  simp only [div,cof,D,grad,times,dx,dy,pair,det,Prod.fst_add,Prod.snd_add,
    col_add _ (reg_mul (column_smooth a.y _) b.x) (reg_mul (reg_neg (column_smooth a.x _)) b.y),
    col_add _ (reg_mul (reg_neg (column_smooth a.y _)) b.x) (reg_mul (column_smooth a.x _) b.y),
    col_mul _ (column_smooth a.y _) b.x,col_mul _ (column_smooth a.x _) b.y,
    col_mul _ (reg_neg (column_smooth a.y _)) b.x,col_mul _ (reg_neg (column_smooth a.x _)) b.y,
    col_neg,col_comm (ι ex) (ι ey) a.x,col_comm (ι ex) (ι ey) a.y]
  ring

/-- Expansion of the Jacobian determinant of a displacement:
`area ι x = det (I + Dx) = 1 + div ι x + det (Dx)`. This is purely algebraic and needs no regularity
of `x`. -/
lemma area_det (ι : Hom Plane P) (x : Vec P T) :
    area ι x = 1 + div ι x + det (D ι x) := by
  simp only [area,frame,div,D,grad,det,unit,Prod.fst_add,Prod.snd_add]
  ring

/-- Over a commutative ring, the adjugate of `I + A` is `I + cof A` for 2×2 matrices. -/
lemma cof_unit {R : Type*} [CommRing R] (A : Quad R) : cof (unit+A) = unit+cof A := by
  apply Prod.ext <;> apply Prod.ext <;> simp [cof,unit]

/-- The adjugate of a matrix field with smooth entries has smooth entries. -/
lemma RegularMat.cof (a : RegularMat F) : RegularMat (Fiber.cof F) :=
  ⟨⟨a.y.y,a.x.y.neg⟩,⟨a.y.x.neg,a.x.x⟩⟩

/-- Piola identity in two dimensions: for displacements `x`, `z` with smooth components and
`F = frame ι x = I + Dx`, `area ι (x + z) = area ι x + div (cof F z) + det (Dz)`, that is
`det (F + Dz) = det F + div ((adj F) z) + det Dz`. This exact expansion of the area equation under a
change of position is the first of the two identities behind the Newton correction. -/
lemma piola (ι : Hom Plane P) (a : Good x) (b : Good z) :
    area ι (x+z) = area ι x + div ι (times (cof (frame ι x)) z) + det (D ι z) := by
  rw [frame,cof_unit,add_times,unit_times,div_add ι b ((a.D ι).cof.times b),
    area_det,area_det,div_add ι a b,piola_base ι a b]
  abel

/-- The determinant of a matrix field with smooth entries is smooth. -/
lemma RegularMat.det (a : RegularMat F) : Reg (Fiber.det F) :=
  (a.x.x.mul a.y.y).sub (a.x.y.mul a.y.x)

/-- Exact update of the area defect. Let `x` and `w` have smooth components, put `F = frame ι x`
and assume `div ι w = 1 - area ι x`. Then the new flux `(div w) w - J(F w)`, with `J = flux ι`, has
divergence `1 - area ι (x + F w)`: after the correction `x ↦ x + F w` the area defect is again a
divergence, now of a quadratically small field. Used in `Repair.area` of `Proof.Newton`. -/
lemma repair_area (a : Good x) (b : Good w) (j : div ι w = 1-area ι x) :
    div ι (byScalar (div ι w) w - flux ι (times (frame ι x) w)) =
    1-area ι (x + times (frame ι x) w) := by
  have m := (a.frame ι).times b
  rw [div_sub ι ((b.div ι).byScalar b) (m.flux ι),div_flux ι m,piola ι a m,cof_times]
  have q : byScalar (div ι w) w = w - byScalar (det (frame ι x)) w := by
    rw [j,sub_byScalar,one_byScalar,area]
  rw [q,div_sub ι b ((a.frame ι).det.byScalar b),j]
  abel

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

/-- Both components of the vector field `x` satisfy the multiplier bound `Mult ι r A`: a Gevrey-2
bound `A` at radius `r` for the map `P → C([0,T],ℝ)` in the sup norm, together with a bounded
continuous trace along every fiber `a ↦ p + ι a`. -/
abbrev Uniform (ι : Hom Plane P) (r A : ℝ) (x : Vec P T) := Both (Mult ι r A) x
/-- All four entries of the matrix field `F` satisfy the multiplier bound `Mult ι r A`. -/
abbrev MatrixBound (ι : Hom Plane P) (r A : ℝ) (F : Mat P T) := Each (Mult ι r A) F
/-- All four entries of the matrix field `F` satisfy `High r A`: they are smooth and the Gevrey-2
sum at radius `r` over the derivatives of positive order only is at most `A`. -/
abbrev HighMat (r A : ℝ) (F : Mat P T) := Each (High r A) F

/-- The multiplier bound `Mult ι r A` is preserved by negation of the field. -/
lemma Mult.neg (a : Mult ι r A f) : Mult ι r A (-f) := by
  obtain ⟨u,h⟩ := a.path
  refine ⟨a.sup.neg,-u,fun p t x => ?_⟩
  exact congrArg Neg.neg (h p t x)

/-- If `f` has multiplier bound `A` at radius `r` and `c` is a real constant, then `c • f` has
multiplier bound `|c| * A` at radius `r`. -/
lemma Mult.scale (a : Mult ι r A f) (c : ℝ) : Mult ι r (|c| * A) (c • f) := by
  obtain ⟨u,h⟩ := a.path
  refine ⟨a.sup.scale c,c • u,fun p t x => ?_⟩
  exact congrArg (c • ·) (h p t x)

/-- For every radius `r > 0` the zero field has multiplier bound `0`. -/
lemma Mult.zero (hr : 0<r) : Mult ι r 0 (0 : Field P T) := by
  have h := Mult.const (I:=Time T) ι hr 0
  rw [abs_zero] at h
  exact h

/-- For every radius `r > 0` the constant field `1` has multiplier bound `1`. -/
lemma Mult.one (hr : 0<r) : Mult ι r 1 (1 : Field P T) := by
  have h := Mult.const (I:=Time T) ι hr 1
  rw [abs_one] at h
  exact h

/-- Cauchy-type estimate for a directional derivative in the multiplier norm: if `f` has multiplier
bound `A` at radius `r`, `0 < s < r` and `‖v‖ ≤ M`, then `column v f` has multiplier bound
`M * (tax r s * A)` at radius `s`, where `tax r s = 4 r / (r - s)²`. -/
lemma Mult.col {M : ℝ} (a : Mult ι r A f) (v : P) (hs : 0<s)
    (e : s<r) (k : ‖v‖ ≤ M) : Mult ι s (M*(tax r s*A)) (column v f) := by
  obtain ⟨u,h⟩ := a.path
  refine ⟨a.sup.col v hs e k,column v u,fun p t x => ?_⟩
  have q : ⇑(look x) ∘ u = fun p => f (p+ι x) :=
    funext fun p => ContinuousMap.ext fun i => h p i x
  have j := column_map (h.transfer a.sup).smooth (look x) v
  rw [q] at j
  have l := congrFun j p
  unfold column at l
  rw [fderiv_comp_add_right] at l
  exact DFunLike.congr_fun l.symm t

/-- An energy bound `VectorBound ι r A x` remains valid with any larger constant `B ≥ A`. -/
lemma VectorBound.mono (a : VectorBound ι r A x) (e : A≤B) :
    VectorBound ι r B x := ⟨a.x.mono e,a.y.mono e⟩
/-- The constant in an energy bound `VectorBound ι r A x` is nonnegative. -/
lemma VectorBound.nn (a : VectorBound ι r A x) : 0 ≤ A := a.x.nn
/-- The radius in an energy bound `VectorBound ι r A x` is positive. -/
lemma VectorBound.rad (a : VectorBound ι r A x) : 0 < r := a.x.rad
/-- For every radius `r > 0` the zero vector field has energy bound `0`. -/
lemma VectorBound.zero (hr : 0<r) : VectorBound ι r 0 (0:Vec P T) :=
  ⟨Energy.zero hr,Energy.zero hr⟩
/-- An energy bound at radius `r` remains valid, with the same constant, at every radius
`0 < s ≤ r`. -/
lemma VectorBound.shrink (a : VectorBound ι r A x) (hs : 0<s) (e : s≤r) :
    VectorBound ι s A x := ⟨a.x.shrink hs e,a.y.shrink hs e⟩
/-- The energy bound `VectorBound ι r A` is preserved by negation. -/
lemma VectorBound.neg (a : VectorBound ι r A x) : VectorBound ι r A (-x) :=
  ⟨a.x.neg,a.y.neg⟩
/-- If `x` has energy bound `A` at radius `r` and `c` is a real constant, then `c • x` has energy
bound `|c| * A` at radius `r`. -/
lemma VectorBound.scale (a : VectorBound ι r A x) (c : ℝ) : VectorBound ι r (|c| * A) (c • x) :=
  ⟨a.x.scale c,a.y.scale c⟩
/-- Energy bounds at a common radius add: if `x` has bound `A` and `y` has bound `B`, then `x + y`
has bound `A + B`. -/
lemma VectorBound.add (a : VectorBound ι r A x) (b : VectorBound ι r B y) :
    VectorBound ι r (A+B) (x+y) := ⟨a.x.add b.x,a.y.add b.y⟩
/-- If `x` has energy bound `A` and `y` has energy bound `B` at radius `r`, then `x - y` has energy
bound `A + B` at radius `r`. -/
lemma VectorBound.sub (a : VectorBound ι r A x) (b : VectorBound ι r B y) :
    VectorBound ι r (A+B) (x-y) := ⟨a.x.sub b.x,a.y.sub b.y⟩
/-- The rotation `perp x = (-x₂, x₁)` has the same energy bound as `x`. -/
lemma VectorBound.perp (a : VectorBound ι r A x) : VectorBound ι r A (Fiber.perp x) :=
  ⟨a.y.neg,a.x⟩
/-- Embedding of the energy norm into the multiplier norm with loss of radius: if `x` has energy
bound `A` at radius `r`, `0 < s < r` and `‖ι‖ ≤ B`, then both components of `x` have multiplier
bound `embedCost r s B * A` at radius `s`. -/
lemma VectorBound.embed (a : VectorBound ι r A x) (hs : 0<s) (e : s<r) (k : ‖ι‖ ≤ B) :
    Uniform ι s (embedCost r s B*A) x := ⟨a.x.embed hs e k,a.y.embed hs e k⟩
/-- If `x` has energy bound `A` and the scalar field `f` has multiplier bound `B` at the same
radius `r`, then `byScalar f x = (f x₁, f x₂)` has energy bound `B * A`. -/
lemma VectorBound.byScalar (a : VectorBound ι r A x) (b : Mult ι r B f) :
    VectorBound ι r (B*A) (Fiber.byScalar f x) := ⟨a.x.mul b,a.y.mul b⟩
/-- If `x` has energy bound `A` and `y` has componentwise multiplier bound `B` at the same radius
`r`, then the dot product `y · x` satisfies the energy bound `Energy ι r (2 * B * A)`. -/
lemma VectorBound.pair (a : VectorBound ι r A x) (b : Uniform ι r B y) :
    Energy ι r (2*B*A) (Fiber.pair y x) :=
  ((a.x.mul b.x).add (a.y.mul b.y)).mono (le_of_eq (by ring))
/-- If `x` has energy bound `A` and the matrix field `F` has entrywise multiplier bound `B` at the
same radius `r`, then `F x` has energy bound `2 * B * A`. -/
lemma VectorBound.times (a : VectorBound ι r A x) (b : MatrixBound ι r B F) :
    VectorBound ι r (2*B*A) (Fiber.times F x) := ⟨a.pair b.x,a.pair b.y⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

/-- A vector field with a componentwise multiplier bound has smooth components. -/
lemma Uniform.good (a : Uniform ι r A x) : Good x := ⟨a.x.sup.smooth,a.y.sup.smooth⟩
/-- A componentwise multiplier bound `Uniform ι r A x` remains valid with any larger constant
`B ≥ A`. -/
lemma Uniform.mono (a : Uniform ι r A x) (e : A≤B) : Uniform ι r B x :=
  ⟨a.x.mono e,a.y.mono e⟩
/-- A componentwise multiplier bound at radius `r` remains valid, with the same constant, at every
radius `0 < s ≤ r`. -/
lemma Uniform.shrink (a : Uniform ι r A x) (hs : 0<s) (e : s≤r) : Uniform ι s A x :=
  ⟨a.x.shrink hs e,a.y.shrink hs e⟩
/-- Componentwise multiplier bounds at a common radius add: bounds `A` for `x` and `B` for `y` give
`A + B` for `x + y`. -/
lemma Uniform.add (a : Uniform ι r A x) (b : Uniform ι r B y) : Uniform ι r (A+B) (x+y) :=
  ⟨a.x.add b.x,a.y.add b.y⟩
/-- Componentwise multiplier bounds `A` for `x` and `B` for `y` at radius `r` give the bound `A + B`
for `x - y`. -/
lemma Uniform.sub (a : Uniform ι r A x) (b : Uniform ι r B y) : Uniform ι r (A+B) (x-y) :=
  ⟨a.x.sub b.x,a.y.sub b.y⟩
/-- The componentwise multiplier bound `Uniform ι r A` is preserved by negation. -/
lemma Uniform.neg (a : Uniform ι r A x) : Uniform ι r A (-x) :=
  ⟨a.x.neg,a.y.neg⟩
/-- If `x` has componentwise multiplier bound `A` at radius `r` and `c` is a real constant, then
`c • x` has bound `|c| * A`. -/
lemma Uniform.scale (a : Uniform ι r A x) (c : ℝ) : Uniform ι r (|c| * A) (c • x) :=
  ⟨a.x.scale c,a.y.scale c⟩
/-- The rotation `perp x = (-x₂, x₁)` has the same componentwise multiplier bound as `x`. -/
lemma Uniform.perp (a : Uniform ι r A x) : Uniform ι r A (Fiber.perp x) :=
  ⟨a.y.neg,a.x⟩
/-- If `x` has componentwise multiplier bound `A` and the scalar field `f` has multiplier bound `B`
at the same radius `r`, then `byScalar f x = (f x₁, f x₂)` has componentwise multiplier bound
`B * A`. -/
lemma Uniform.byScalar (a : Uniform ι r A x) (b : Mult ι r B f) :
    Uniform ι r (B*A) (Fiber.byScalar f x) := ⟨b.mul a.x,b.mul a.y⟩
/-- If `x` and `y` have componentwise multiplier bounds `A` and `B` at the same radius `r`, then
the dot product `x · y` has multiplier bound `2 * A * B`. -/
lemma Uniform.pair (a : Uniform ι r A x) (b : Uniform ι r B y) :
    Mult ι r (2*A*B) (Fiber.pair x y) :=
  ((a.x.mul b.x).add (a.y.mul b.y)).mono (le_of_eq (by ring))
/-- If `x` has componentwise multiplier bound `A` and the matrix field `F` has entrywise multiplier
bound `B` at the same radius `r`, then `F x` has componentwise multiplier bound `2 * B * A`. -/
lemma Uniform.times (a : Uniform ι r A x) (b : MatrixBound ι r B F) :
    Uniform ι r (2*B*A) (Fiber.times F x) := ⟨Uniform.pair b.x a,Uniform.pair b.y a⟩

/-- For every radius `r > 0` the constant identity matrix field has entrywise multiplier bound
`1`. -/
lemma MatrixBound.unit (hr : 0<r) : MatrixBound ι r 1 (Fiber.unit : Mat P T) :=
  ⟨⟨Mult.one hr,(Mult.zero hr).mono zero_le_one⟩,
    ⟨(Mult.zero hr).mono zero_le_one,Mult.one hr⟩⟩
/-- A matrix field with an entrywise multiplier bound has smooth entries. -/
lemma MatrixBound.reg (a : MatrixBound ι r A F) : RegularMat F :=
  ⟨Uniform.good a.x,Uniform.good a.y⟩
/-- An entrywise multiplier bound `MatrixBound ι r A F` remains valid with any larger constant
`B ≥ A`. -/
lemma MatrixBound.mono (a : MatrixBound ι r A F) (e : A≤B) : MatrixBound ι r B F :=
  ⟨Uniform.mono a.x e,Uniform.mono a.y e⟩
/-- An entrywise multiplier bound at radius `r` remains valid, with the same constant, at every
radius `0 < s ≤ r`. -/
lemma MatrixBound.shrink (a : MatrixBound ι r A F) (hs : 0<s) (e : s≤r) : MatrixBound ι s A F :=
  ⟨Uniform.shrink a.x hs e,Uniform.shrink a.y hs e⟩
/-- The transpose of a matrix field has the same entrywise multiplier bound. -/
lemma MatrixBound.turn (a : MatrixBound ι r A F) : MatrixBound ι r A (Fiber.turn F) :=
  ⟨⟨a.x.x,a.y.x⟩,⟨a.x.y,a.y.y⟩⟩
/-- The adjugate of a matrix field has the same entrywise multiplier bound. -/
lemma MatrixBound.cof (a : MatrixBound ι r A F) : MatrixBound ι r A (Fiber.cof F) :=
  ⟨⟨a.y.y,a.x.y.neg⟩,⟨a.y.x.neg,a.x.x⟩⟩
/-- Entrywise multiplier bounds at a common radius add: bounds `A` for `F` and `B` for `G` give
`A + B` for `F + G`. -/
lemma MatrixBound.add (a : MatrixBound ι r A F) (b : MatrixBound ι r B G) :
    MatrixBound ι r (A+B) (F+G) := ⟨Uniform.add a.x b.x,Uniform.add a.y b.y⟩
/-- Entrywise multiplier bounds `A` for `F` and `B` for `G` at radius `r` give the bound `A + B`
for `F - G`. -/
lemma MatrixBound.sub (a : MatrixBound ι r A F) (b : MatrixBound ι r B G) :
    MatrixBound ι r (A+B) (F-G) := ⟨Uniform.sub a.x b.x,Uniform.sub a.y b.y⟩
/-- If `F` has entrywise multiplier bound `A` at radius `r` and `c` is a real constant, then `c • F`
has bound `|c| * A`. -/
lemma MatrixBound.scale (a : MatrixBound ι r A F) (c : ℝ) :
    MatrixBound ι r (|c| * A) (c • F) := ⟨Uniform.scale a.x c,Uniform.scale a.y c⟩
/-- If `F` and `G` have entrywise multiplier bounds `A` and `B` at the same radius `r`, then the
matrix product `F G` has entrywise multiplier bound `2 * B * A`. -/
lemma MatrixBound.product (a : MatrixBound ι r A F) (b : MatrixBound ι r B G) :
    MatrixBound ι r (2*B*A) (Fiber.product F G) :=
  ⟨Uniform.times a.x b.turn,Uniform.times a.y b.turn⟩
/-- If `F` has entrywise multiplier bound `A` at radius `r`, then `det F` has multiplier bound
`2 * A * A`. -/
lemma MatrixBound.det (a : MatrixBound ι r A F) : Mult ι r (2*A*A) (Fiber.det F) :=
  ((a.x.x.mul a.y.y).sub (a.x.y.mul a.y.x)).mono (le_of_eq (by ring))

/-- The multiplier part of `Allows ι r A B F`: every entry of `F` has multiplier bound `A` at
radius `r`. -/
lemma Allows.base (a : Allows ι r A B F) : MatrixBound ι r A F :=
  ⟨⟨a.x.x.1,a.x.y.1⟩,⟨a.y.x.1,a.y.y.1⟩⟩
/-- The positive-order part of `Allows ι r A B F`: every entry of `F` satisfies `High r B`. -/
lemma Allows.high (a : Allows ι r A B F) : HighMat r B F :=
  ⟨⟨a.x.x.2,a.x.y.2⟩,⟨a.y.x.2,a.y.y.2⟩⟩
/-- An entrywise multiplier bound `A` at radius `r` implies the positive-order bound `HighMat r A F`
with the same constant. -/
lemma MatrixBound.high (a : MatrixBound ι r A F) : HighMat r A F :=
  ⟨⟨a.x.x.sup.high,a.x.y.sup.high⟩,⟨a.y.x.sup.high,a.y.y.sup.high⟩⟩
/-- An entrywise multiplier bound `A` and an entrywise positive-order bound `B` at the same radius
`r` combine to `Allows ι r A B F`. -/
lemma MatrixBound.allow (a : MatrixBound ι r A F) (b : HighMat r B F) : Allows ι r A B F :=
  ⟨⟨⟨a.x.x,b.x.x⟩,⟨a.x.y,b.x.y⟩⟩,⟨⟨a.y.x,b.y.x⟩,⟨a.y.y,b.y.y⟩⟩⟩
/-- An entrywise positive-order bound `HighMat r A F` remains valid with any larger constant
`B ≥ A`. -/
lemma HighMat.mono (a : HighMat r A F) (e : A ≤ B) : HighMat r B F :=
  ⟨⟨a.x.x.mono e,a.x.y.mono e⟩,⟨a.y.x.mono e,a.y.y.mono e⟩⟩
/-- Decreasing the radius from `r` to `0 < s ≤ r` improves an entrywise positive-order bound by the
factor `s / r`: `HighMat r A F` implies `HighMat s (s / r * A) F`. -/
lemma HighMat.shrink (a : HighMat r A F) (hs : 0<s) (e : s≤r) : HighMat s (s/r*A) F :=
  ⟨⟨a.x.x.shrink hs e,a.x.y.shrink hs e⟩,⟨a.y.x.shrink hs e,a.y.y.shrink hs e⟩⟩
/-- Entrywise positive-order bounds at a common radius add: `HighMat r A F` and `HighMat r B G`
give `HighMat r (A + B) (F + G)`. -/
lemma HighMat.add (a : HighMat r A F) (b : HighMat r B G) : HighMat r (A+B) (F+G) :=
  ⟨⟨a.x.x.add b.x.x,a.x.y.add b.x.y⟩,⟨a.y.x.add b.y.x,a.y.y.add b.y.y⟩⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

/-- If `x` and `z` have energy bounds at a common radius `r` (with any constants), then for every
parameter and time the gradient of their dot product `x · z`, restricted to the fiber, is
represented by an element of `freeᗮ`. In `repair_momentum` this disposes of the gradient
`∇(H · z)` of the companion's pull-back identity, which lies in `freeᗮ` and so does not affect the
momentum equation. -/
lemma VectorBound.grad_pair (a : VectorBound ι r A x) (b : VectorBound ι r B z) :
    Located ι freeᗮ (grad ι (Fiber.pair x z)) := by
  have e := a.rad
  have i : 0 < r/2 := by positivity
  exact (b.shrink i (by linarith) |>.pair (a.embed i (by linarith) le_rfl)).grad

/-- Algebraic identity over a commutative ring, for 2×2 matrices `F C Z` and vectors `H z a E`:
`(F + Z)ᵀ (H + a) - Zᵀ a = (Fᵀ H - E) + (Fᵀ a - Cᵀ z + E) + (Cᵀ z + Zᵀ H)`. With `Z = Dz` and
`C = DH` the last bracket is `∇(H · z)`. -/
lemma momentum_identity {R : Type*} [CommRing R] (F C Z : Quad R) (H z a E : Duo R) :
    times (turn (F+Z)) (H+a) - times (turn Z) a =
      (times (turn F) H - E) + (times (turn F) a - times (turn C) z + E) +
      (times (turn C) z + times (turn Z) H) := by
  simp only [turn_add,add_times,times_add]
  abel

/-- Exact update of the momentum defect. Let `x` have smooth components, let `H` and `z` have energy
bounds at a common radius `r`, and put `F = frame ι x`. If on every fiber and at every time both
`Fᵀ H - E` and `Fᵀ a - (DH)ᵀ z + E` are represented by elements of `freeᗮ`, then so is
`(frame ι (x + z))ᵀ (H + a) - (Dz)ᵀ a`. The vector field `a` is arbitrary. In
`Repair.momentum` of `Proof.Newton` the lemma is applied with `H` the net force, `E` the old
momentum error and `a = z_tt` the change of `H` under the correction `x ↦ x + z`, so that the new
momentum error is `(Dz)ᵀ z_tt`. -/
lemma repair_momentum {a H E : Vec P T}
    (sx : Good x) (sh : VectorBound ι r A H) (sz : VectorBound ι r B z)
    (e : Located ι freeᗮ (times (turn (frame ι x)) H - E))
    (j : Located ι freeᗮ (times (turn (frame ι x)) a - times (turn (D ι H)) z + E)) :
    Located ι freeᗮ
      (times (turn (frame ι (x+z))) (H+a) - times (turn (D ι z)) a) := by
  have g := sh.grad_pair sz
  rw [grad_pair ι sh.good sz.good] at g
  rw [frame_add _ sx sz.good,momentum_identity _ (D ι H) _ _ z _ E]
  exact (e.add j).add g

/-- Adding a solenoidal field does not change the divergence: if `u` has smooth components, `w` has
an energy bound and is represented on every fiber and at every time by an element of `free`, then
`div ι (u + w) = div ι u`. -/
lemma div_solve (ι : Hom Plane P) {u : Vec P T}
    (su : Good u) (b : VectorBound ι r A w) (d : Located ι free w) :
    div ι (u+w) = div ι u := by rw [div_add _ su b.good,b.div d,add_zero]

/-- Rearrangement of the linearized momentum equation: if
`jac F G L C x y z - (-E - jac F G L C a b c)` is represented on every fiber and at every time by an
element of `freeᗮ`, then so is `jac F G L C (a + x) (b + y) (c + z) + E`. -/
lemma jac_solve {a b c E : Vec P T}
    (j : Located ι freeᗮ (jac F G L C x y z - (-E - jac F G L C a b c))) :
    Located ι freeᗮ (jac F G L C (a+x) (b+y) (c+z) + E) := by
  rw [jac_add]
  convert j using 1
  abel

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

/-- The first basis vector `ex = (1,0)` of `ℝ × ℝ` has norm at most `1` in the sup norm. -/
lemma ex_le : ‖ex‖ ≤ 1 := by simp [ex,Prod.norm_def]
/-- The second basis vector `ey = (0,1)` of `ℝ × ℝ` has norm at most `1` in the sup norm. -/
lemma ey_le : ‖ey‖ ≤ 1 := by simp [ey,Prod.norm_def]
/-- If the operator norm of `ι` is at most `B`, then `‖ι ex‖ ≤ B`. This is Mathlib's
`ContinuousLinearMap.unit_le_opNorm` at the unit vector `ex`, combined with `‖ι‖ ≤ B`. -/
lemma ex_image (h : ‖ι‖ ≤ B) : ‖ι ex‖ ≤ B :=
  (ι.le_of_opNorm_le h _).trans (mul_le_of_le_one_right ((norm_nonneg _).trans h) ex_le)
/-- If the operator norm of `ι` is at most `B`, then `‖ι ey‖ ≤ B`. This is Mathlib's
`ContinuousLinearMap.unit_le_opNorm` at the unit vector `ey`, combined with `‖ι‖ ≤ B`. -/
lemma ey_image (h : ‖ι‖ ≤ B) : ‖ι ey‖ ≤ B :=
  (ι.le_of_opNorm_le h _).trans (mul_le_of_le_one_right ((norm_nonneg _).trans h) ey_le)

/-- Cauchy-type estimate for the gradient in the energy norm: if `f` has energy bound `A` at radius
`r`, `0 < s < r` and `‖ι‖ ≤ B`, then `grad ι f` has energy bound `B * (tax r s * A)` at radius `s`,
where `tax r s = 4 r / (r - s)²`. -/
lemma Energy.grad_bound (a : Energy ι r A f) (hs : 0<s) (e : s<r) (b : ‖ι‖ ≤ B) :
    VectorBound ι s (B*(tax r s*A)) (Fiber.grad ι f) :=
  ⟨a.col _ hs e (ex_image b),a.col _ hs e (ey_image b)⟩

/-- Cauchy-type estimate for the gradient in the multiplier norm: if `f` has multiplier bound `A`
at radius `r`, `0 < s < r` and `‖ι‖ ≤ B`, then both components of `grad ι f` have multiplier bound
`B * (tax r s * A)` at radius `s`. -/
lemma Mult.grad_bound (a : Mult ι r A f) (hs : 0<s) (e : s<r) (b : ‖ι‖ ≤ B) :
    Uniform ι s (B*(tax r s*A)) (Fiber.grad ι f) :=
  ⟨a.col _ hs e (ex_image b),a.col _ hs e (ey_image b)⟩

/-- If `x` has componentwise multiplier bound `A` at radius `r`, `0 < s < r` and `‖ι‖ ≤ B`, then
the Jacobian matrix `D ι x` has entrywise multiplier bound `B * (tax r s * A)` at radius `s`. -/
lemma Uniform.der (a : Uniform ι r A x) (hs : 0<s) (e : s<r) (b : ‖ι‖ ≤ B) :
    MatrixBound ι s (B*(tax r s*A)) (D ι x) :=
  ⟨a.x.grad_bound hs e b,a.y.grad_bound hs e b⟩

/-- The constant `dCost r s M = M * tax ((s + r) / 2) s * embedCost r ((s + r) / 2) M` paid for
bounding a Jacobian in the multiplier norm at radius `s` by the energy norm at radius `r`, when
`‖ι‖ ≤ M`: one embedding from `r` to the midpoint radius followed by one derivative from the
midpoint to `s` (see `VectorBound.der`). -/
def dCost (r s M : ℝ) := M * tax ((s+r)/2) s * embedCost r ((s+r)/2) M

/-- If `x` has energy bound `A` at radius `r`, `0 < s < r` and `‖ι‖ ≤ B`, then the Jacobian matrix
`D ι x` has entrywise multiplier bound `dCost r s B * A` at radius `s`. -/
lemma VectorBound.der (a : VectorBound ι r A x) (hs : 0<s) (e : s<r) (b : ‖ι‖ ≤ B) :
    MatrixBound ι s (dCost r s B*A) (D ι x) := by
  have := a.rad
  have m := a.embed (s:=(s+r)/2) (by positivity) (by linarith) b
  exact (m.der hs (by linarith) b).mono (le_of_eq (by unfold dCost;ring))

/-- If the Jacobian matrix `D ι x` has entrywise multiplier bound `A` at radius `r`, then `div ι x`
has multiplier bound `2 * A` at radius `r`. -/
lemma MatrixBound.div (a : MatrixBound ι r A (D ι x)) : Mult ι r (2*A) (Fiber.div ι x) :=
  (a.x.x.add a.y.y).mono (le_of_eq (by ring))

/-- If `x` has energy bound `A` and its Jacobian `D ι x` has entrywise multiplier bound `B` at the
same radius `r`, then the flux `flux ι x = (x₁ ∂₂ x₂, -(x₁ ∂₁ x₂))` has energy bound `B * A`. -/
lemma VectorBound.flux (a : VectorBound ι r A x) (b : MatrixBound ι r B (D ι x)) :
    VectorBound ι r (B*A) (Fiber.flux ι x) := by
  unfold Fiber.flux
  rw [mul_comm x.1,mul_comm x.1]
  exact ⟨a.x.mul b.y.y,(a.x.mul b.y.x).neg⟩

/-- If `x`, `y`, `z` have energy bound `A` and the matrix fields `F`, `G`, `L` have entrywise
multiplier bound `B`, all at radius `r`, then `acc F G L x y z = L x + 2 G y + F z` has energy
bound `8 * B * A`. -/
lemma VectorBound.acc (a : VectorBound ι r A x) (b : VectorBound ι r A y)
    (c : VectorBound ι r A z) (i : MatrixBound ι r B F)
    (j : MatrixBound ι r B G) (l : MatrixBound ι r B L) :
    VectorBound ι r (8*B*A) (Fiber.acc F G L x y z) :=
  (((a.times l).add (b.times j)).add ((b.times j).add (c.times i))).mono (le_of_eq (by ring))

/-- If `x`, `y`, `z` have energy bound `A` and the matrix fields `F`, `G`, `L`, `C` have entrywise
multiplier bound `B`, all at radius `r`, then
`jac F G L C x y z = Fᵀ (L x + 2 G y + F z) - Cᵀ (F x)` has energy bound `20 * B² * A`. -/
lemma VectorBound.jac (a : VectorBound ι r A x) (b : VectorBound ι r A y)
    (c : VectorBound ι r A z) (i : MatrixBound ι r B F)
    (j : MatrixBound ι r B G) (l : MatrixBound ι r B L) (d : MatrixBound ι r B C) :
    VectorBound ι r (20*B^2*A) (Fiber.jac F G L C x y z) :=
  (((a.acc b c i j l).times i.turn).sub
    ((a.times i).times d.turn)).mono (le_of_eq (by ring))

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]
/-- The zero field has time derivative zero, in the integrated sense of `Step`: `Step ht f g` says
that `f p t - f p 0 = ∫₀ᵗ g p` for every parameter `p` and every `t ∈ [0,T]`. -/
lemma Step.zero (ht : 0<T) : Step ht (0 : Field P T) 0 := fun _ => Rate.zero ht

/-- The constant field `1` has time derivative zero in the sense of `Step`. -/
lemma Step.one (ht : 0<T) : Step ht (1 : Field P T) 0 := fun _ => Rate.const ht 1

/-- If `g` is the time derivative of `f` and `k` that of `h`, in the sense of `Step`, then `g + k`
is the time derivative of `f + h`. -/
lemma Step.add (a : Step ht f g) (b : Step ht h k) : Step ht (f+h) (g+k) :=
  fun p => (a p).add (b p)

/-- If `g` is the time derivative of `f` and `k` that of `h`, in the sense of `Step`, then `g - k`
is the time derivative of `f - h`. -/
lemma Step.sub (a : Step ht f g) (b : Step ht h k) : Step ht (f-h) (g-k) :=
  fun p => (a p).sub (b p)

/-- If `g` is the time derivative of `f` in the sense of `Step`, then `-g` is the time derivative
of `-f`. -/
lemma Step.neg (a : Step ht f g) : Step ht (-f) (-g) := by
  simpa using (Step.zero ht).sub a

/-- Leibniz rule in time: if `g` is the time derivative of `f` and `k` that of `h`, in the sense of
`Step`, then `g * h + f * k` is the time derivative of the pointwise product `f * h`. -/
lemma Step.mul (a : Step ht f g) (b : Step ht h k) : Step ht (f*h) (g*h+f*k) :=
  fun p => (a p).mul (b p)

/-- If `g` is the time derivative of `f` in the sense of `Step` and `c` is a real constant, then
`c • g` is the time derivative of `c • f`. -/
lemma Step.scale (a : Step ht f g) (c : ℝ) : Step ht (c • f) (c • g) :=
  fun p => (a p).scale c

end

/-- Time and parameter derivatives commute: if `g` is the time derivative of `f` in the sense of
`Step` and both fields are smooth in the parameter, then `column v g` is the time derivative of
`column v f` for every direction `v`. -/
lemma Step.col (a : Step ht f g) (i : Reg f) (j : Reg g) (v : P) :
    Step ht (column v f) (column v g) := Rate.col i j a v

/-- If `g` is the time derivative of `f` in the sense of `Step` and both fields are smooth in the
parameter, then `grad ι g` is the componentwise time derivative of `grad ι f`. -/
lemma Step.grad (a : Step ht f g) (i : Reg f) (j : Reg g) (ι : Hom Plane P) :
    Moves ht (Fiber.grad ι f) (Fiber.grad ι g) := ⟨a.col i j _,a.col i j _⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The zero vector field has time derivative zero; `Moves ht x y` is `Step` in each of the two
components. -/
lemma Moves.zero (ht : 0<T) : Moves ht (0 : Vec P T) 0 := ⟨Step.zero ht,Step.zero ht⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `y` is the time derivative of `x` and `w` that of `z`, componentwise in the sense of
`Moves`, then `y + w` is the time derivative of `x + z`. -/
lemma Moves.add (a : Moves ht x y) (b : Moves ht z w) : Moves ht (x+z) (y+w) :=
  ⟨a.x.add b.x,a.y.add b.y⟩
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `y` is the time derivative of `x` and `w` that of `z`, componentwise in the sense of
`Moves`, then `y - w` is the time derivative of `x - z`. -/
lemma Moves.sub (a : Moves ht x y) (b : Moves ht z w) : Moves ht (x-z) (y-w) :=
  ⟨a.x.sub b.x,a.y.sub b.y⟩
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `y` is the time derivative of `x` in the sense of `Moves`, then `-y` is the time derivative
of `-x`. -/
lemma Moves.neg (a : Moves ht x y) : Moves ht (-x) (-y) := ⟨a.x.neg,a.y.neg⟩
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `y` is the time derivative of `x` in the sense of `Moves` and `c` is a real constant, then
`c • y` is the time derivative of `c • x`. -/
lemma Moves.scale (a : Moves ht x y) (c : ℝ) : Moves ht (c • x) (c • y) :=
  ⟨a.x.scale c,a.y.scale c⟩
/-- If `y` is the time derivative of `x` in the sense of `Moves` and both have smooth components,
then `div ι y` is the time derivative of `div ι x` in the sense of `Step`. -/
lemma Moves.div (a : Moves ht x y) (i : Good x) (j : Good y) (ι : Hom Plane P) :
    Step ht (Fiber.div ι x) (Fiber.div ι y) :=
  (a.x.col i.x j.x _).add (a.y.col i.y j.y _)
/-- If `y` is the time derivative of `x` in the sense of `Moves` and both have smooth components,
then the Jacobian `D ι y` is the entrywise time derivative of `D ι x`. -/
lemma Moves.D (a : Moves ht x y) (i : Good x) (j : Good y) (ι : Hom Plane P) :
    Evolves ht (Fiber.D ι x) (Fiber.D ι y) :=
  ⟨a.x.grad i.x j.x _,a.y.grad i.y j.y _⟩
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Leibniz rule in time for the dot product: if `y` is the time derivative of `x` and `w` that of
`z`, in the sense of `Moves`, then `y · z + x · w` is the time derivative of `x · z` in the sense
of `Step`. -/
lemma Moves.pair (a : Moves ht x y) (b : Moves ht z w) :
    Step ht (Fiber.pair x z) (Fiber.pair y z + Fiber.pair x w) := by
  unfold Fiber.pair
  rw [add_add_add_comm (y.1*z.1)]
  exact (a.x.mul b.x).add (a.y.mul b.y)
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The constant identity matrix field has time derivative zero; `Evolves ht F G` is `Step` in each
of the four entries. -/
lemma Evolves.unit (ht : 0<T) : Evolves ht (Fiber.unit : Mat P T) 0 :=
  ⟨⟨Step.one ht,Step.zero ht⟩,⟨Step.zero ht,Step.one ht⟩⟩
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `G` is the entrywise time derivative of `F` and `C` that of `L`, in the sense of `Evolves`,
then `G + C` is the time derivative of `F + L`. -/
lemma Evolves.add (a : Evolves ht F G) (b : Evolves ht L C) :
    Evolves ht (F+L) (G+C) := ⟨a.x.add b.x,a.y.add b.y⟩
/-- If `y` is the time derivative of the displacement `x` in the sense of `Moves` and both have
smooth components, then the deformation gradient `frame ι x = I + Dx` has entrywise time derivative
`D ι y`. -/
lemma Moves.frame (a : Moves ht x y) (i : Good x) (j : Good y) (ι : Hom Plane P) :
    Evolves ht (Fiber.frame ι x) (Fiber.D ι y) := by
  have m := (Evolves.unit ht).add (a.D i j ι)
  rwa [zero_add] at m
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Leibniz rule in time for a matrix-vector product: if `G` is the entrywise time derivative of
`F` and `y` is the time derivative of `x`, then `G x + F y` is the time derivative of `F x` in the
sense of `Moves`. -/
lemma Evolves.times (a : Evolves ht F G) (b : Moves ht x y) :
    Moves ht (Fiber.times F x) (Fiber.times G x + Fiber.times F y) :=
  ⟨a.x.pair b,a.y.pair b⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

section
omit [NormedSpace ℝ P]
/-- The zero field is invariant under translation by every element of any set `Γ ⊆ P`; `Repeats Γ f`
says `f (p + z) = f p` for all `z ∈ Γ` and all `p`. -/
lemma Repeats.zero : Repeats Γ (0:Field P T) := fun _ _ _ => rfl
/-- The constant field `1` is invariant under translation by every element of `Γ`. -/
lemma Repeats.one : Repeats Γ (1:Field P T) := fun _ _ _ => rfl
/-- The sum of two fields invariant under translations by `Γ` is invariant under translations by
`Γ`. -/
lemma Repeats.add (a : Repeats Γ f) (b : Repeats Γ g) : Repeats Γ (f+g) :=
  fun z e p => congrArg₂ (· + ·) (a z e p) (b z e p)
/-- The difference of two fields invariant under translations by `Γ` is invariant under
translations by `Γ`. -/
lemma Repeats.sub (a : Repeats Γ f) (b : Repeats Γ g) : Repeats Γ (f-g) :=
  fun z e p => congrArg₂ (· - ·) (a z e p) (b z e p)
/-- The pointwise product of two fields invariant under translations by `Γ` is invariant under
translations by `Γ`. -/
lemma Repeats.mul (a : Repeats Γ f) (b : Repeats Γ g) : Repeats Γ (f*g) :=
  fun z e p => congrArg₂ (· * ·) (a z e p) (b z e p)
/-- The negative of a field invariant under translations by `Γ` is invariant under translations by
`Γ`. -/
lemma Repeats.neg (a : Repeats Γ f) : Repeats Γ (-f) :=
  fun z e p => congrArg Neg.neg (a z e p)
/-- A real multiple of a field invariant under translations by `Γ` is invariant under translations
by `Γ`. -/
lemma Repeats.scale (a : Repeats Γ f) (c : ℝ) : Repeats Γ (c • f) :=
  fun z e p => congrArg (c • ·) (a z e p)

/-- The zero vector field is invariant under translations by `Γ`; `Periods Γ x` is `Repeats Γ` in
each of the two components. -/
lemma Periods.zero : Periods Γ (0:Vec P T) := ⟨Repeats.zero,Repeats.zero⟩
/-- The sum of two vector fields invariant under translations by `Γ` is invariant under
translations by `Γ`. -/
lemma Periods.add (a : Periods Γ x) (b : Periods Γ y) : Periods Γ (x+y) :=
  ⟨a.x.add b.x,a.y.add b.y⟩
/-- The difference of two vector fields invariant under translations by `Γ` is invariant under
translations by `Γ`. -/
lemma Periods.sub (a : Periods Γ x) (b : Periods Γ y) : Periods Γ (x-y) :=
  ⟨a.x.sub b.x,a.y.sub b.y⟩
/-- The negative of a vector field invariant under translations by `Γ` is invariant under
translations by `Γ`. -/
lemma Periods.neg (a : Periods Γ x) : Periods Γ (-x) := ⟨a.x.neg,a.y.neg⟩
/-- The rotation `perp x = (-x₂, x₁)` of a vector field invariant under translations by `Γ` is
invariant under translations by `Γ`. -/
lemma Periods.perp (a : Periods Γ x) : Periods Γ (Fiber.perp x) := ⟨a.y.neg,a.x⟩
/-- A real multiple of a vector field invariant under translations by `Γ` is invariant under
translations by `Γ`. -/
lemma Periods.scale (a : Periods Γ x) (c : ℝ) : Periods Γ (c • x) :=
  ⟨a.x.scale c,a.y.scale c⟩
/-- The dot product of two vector fields invariant under translations by `Γ` is a scalar field
invariant under translations by `Γ`. -/
lemma Periods.pair (a : Periods Γ x) (b : Periods Γ y) : Repeats Γ (Fiber.pair x y) :=
  (a.x.mul b.x).add (a.y.mul b.y)
/-- If the vector field `x` and the scalar field `f` are invariant under translations by `Γ`, then
so is `byScalar f x = (f x₁, f x₂)`. -/
lemma Periods.byScalar (a : Periods Γ x) (b : Repeats Γ f) : Periods Γ (Fiber.byScalar f x) :=
  ⟨b.mul a.x,b.mul a.y⟩
/-- If the vector field `x` and all entries of the matrix field `F` are invariant under
translations by `Γ`, then so is the product `F x`. -/
lemma Periods.times (a : Periods Γ x) (b : PeriodicMat Γ F) : Periods Γ (Fiber.times F x) :=
  ⟨b.x.pair a,b.y.pair a⟩
/-- The constant identity matrix field is invariant under translations by `Γ`; `PeriodicMat Γ F` is
`Repeats Γ` in each of the four entries. -/
lemma PeriodicMat.unit : PeriodicMat Γ (Fiber.unit : Mat P T) :=
  ⟨⟨Repeats.one,Repeats.zero⟩,⟨Repeats.zero,Repeats.one⟩⟩
/-- The transpose of a matrix field invariant under translations by `Γ` is invariant under
translations by `Γ`. -/
lemma PeriodicMat.turn (a : PeriodicMat Γ F) : PeriodicMat Γ (Fiber.turn F) :=
  ⟨⟨a.x.x,a.y.x⟩,⟨a.x.y,a.y.y⟩⟩
/-- The adjugate of a matrix field invariant under translations by `Γ` is invariant under
translations by `Γ`. -/
lemma PeriodicMat.cof (a : PeriodicMat Γ F) : PeriodicMat Γ (Fiber.cof F) :=
  ⟨⟨a.y.y,a.x.y.neg⟩,⟨a.y.x.neg,a.x.x⟩⟩
/-- The sum of two matrix fields invariant under translations by `Γ` is invariant under
translations by `Γ`. -/
lemma PeriodicMat.add (a : PeriodicMat Γ F) (b : PeriodicMat Γ G) : PeriodicMat Γ (F+G) :=
  ⟨a.x.add b.x,a.y.add b.y⟩
/-- If the vector fields `x`, `y`, `z` and the matrix fields `F`, `G`, `L` are invariant under
translations by `Γ`, then so is `acc F G L x y z = L x + 2 G y + F z`. -/
lemma Periods.acc (a : Periods Γ x) (b : Periods Γ y) (c : Periods Γ z)
    (i : PeriodicMat Γ F) (j : PeriodicMat Γ G) (l : PeriodicMat Γ L) :
    Periods Γ (Fiber.acc F G L x y z) :=
  ((a.times l).add (b.times j)).add ((b.times j).add (c.times i))
/-- If the vector fields `x`, `y`, `z` and the matrix fields `F`, `G`, `L`, `C` are invariant under
translations by `Γ`, then so is `jac F G L C x y z = Fᵀ (L x + 2 G y + F z) - Cᵀ (F x)`. -/
lemma Periods.jac (a : Periods Γ x) (b : Periods Γ y) (c : Periods Γ z)
    (i : PeriodicMat Γ F) (j : PeriodicMat Γ G) (l : PeriodicMat Γ L) (d : PeriodicMat Γ C) :
    Periods Γ (Fiber.jac F G L C x y z) :=
  ((a.acc b c i j l).times i.turn).sub ((a.times i).times d.turn)
end

/-- The gradient along `ι` of a scalar field invariant under translations by `Γ` is invariant under
translations by `Γ`. No regularity is assumed. -/
lemma Repeats.grad (a : Repeats Γ f) (ι : Hom Plane P) : Periods Γ (Fiber.grad ι f) :=
  ⟨a.col _,a.col _⟩
/-- The Jacobian matrix `D ι x` of a vector field invariant under translations by `Γ` is invariant
under translations by `Γ`. -/
lemma Periods.D (a : Periods Γ x) (ι : Hom Plane P) : PeriodicMat Γ (Fiber.D ι x) :=
  ⟨a.x.grad ι,a.y.grad ι⟩
/-- The deformation gradient `frame ι x = I + Dx` of a displacement invariant under translations by
`Γ` is invariant under translations by `Γ`. -/
lemma Periods.frame (a : Periods Γ x) (ι : Hom Plane P) : PeriodicMat Γ (Fiber.frame ι x) :=
  PeriodicMat.unit.add (a.D ι)
/-- The divergence along `ι` of a vector field invariant under translations by `Γ` is invariant
under translations by `Γ`. -/
lemma Periods.div (a : Periods Γ x) (ι : Hom Plane P) : Repeats Γ (Fiber.div ι x) :=
  (a.x.col _).add (a.y.col _)

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {t : Time T}

/-- The scalar field `f` vanishes identically at the time `t ∈ [0,T]`: `f p t = 0` for every
parameter `p`. This is the scalar analogue of `Vanishes` for vector fields. -/
def Gone (f : Field P T) (t : Time T) := ∀ p, f p t = 0

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]
/-- The zero field vanishes at every time `t`. -/
lemma Gone.zero : Gone (0 : Field P T) t := fun _ => rfl
/-- If `f` and `g` vanish identically at time `t`, so does `f + g`. -/
lemma Gone.add (a : Gone f t) (b : Gone g t) : Gone (f+g) t := by
  intro p
  change f p t + g p t = 0
  rw [a,b,add_zero]
/-- If `f` and `g` vanish identically at time `t`, so does `f - g`. -/
lemma Gone.sub (a : Gone f t) (b : Gone g t) : Gone (f-g) t := by
  intro p
  change f p t - g p t = 0
  rw [a,b,sub_zero]
/-- If `f` vanishes identically at time `t`, so does `-f`. -/
lemma Gone.neg (a : Gone f t) : Gone (-f) t := by simpa using (Gone.zero.sub a)
/-- If `f` vanishes identically at time `t`, so does `c • f` for every real constant `c`. -/
lemma Gone.scale (a : Gone f t) (c : ℝ) : Gone (c • f) t := by
  intro p
  change c • f p t = 0
  rw [a,smul_zero]
/-- If `f` vanishes identically at time `t`, so does the product `g * f` with an arbitrary field
`g`. -/
lemma Gone.mul (a : Gone f t) (g : Field P T) : Gone (g*f) t := by
  intro p
  change g p t * f p t = 0
  rw [a,mul_zero]
/-- If `f` vanishes identically at time `t`, so does the product `f * g` with an arbitrary field
`g`. -/
lemma Gone.mul' (a : Gone f t) (g : Field P T) : Gone (f*g) t := by rw [mul_comm];exact a.mul g

/-- If the vector field `x` vanishes identically at time `t`, so does its first component. -/
lemma Vanishes.fst (a : Vanishes x t) : Gone x.1 t := fun p => congrArg Prod.fst (a p)
/-- If the vector field `x` vanishes identically at time `t`, so does its second component. -/
lemma Vanishes.snd (a : Vanishes x t) : Gone x.2 t := fun p => congrArg Prod.snd (a p)
/-- A vector field whose two components vanish identically at time `t` vanishes identically at time
`t`. -/
lemma Vanishes.mk (a : Gone x.1 t) (b : Gone x.2 t) : Vanishes x t :=
  fun p => Prod.ext (a p) (b p)
/-- The zero vector field vanishes at every time `t`. -/
lemma Vanishes.zero : Vanishes (0:Vec P T) t := fun _ => rfl
/-- If the vector fields `x` and `y` vanish identically at time `t`, so does `x + y`. -/
lemma Vanishes.add (a : Vanishes x t) (b : Vanishes y t) : Vanishes (x+y) t :=
  Vanishes.mk (a.fst.add b.fst) (a.snd.add b.snd)
/-- If the vector fields `x` and `y` vanish identically at time `t`, so does `x - y`. -/
lemma Vanishes.sub (a : Vanishes x t) (b : Vanishes y t) : Vanishes (x-y) t :=
  Vanishes.mk (a.fst.sub b.fst) (a.snd.sub b.snd)
/-- If the vector field `x` vanishes identically at time `t`, so does `-x`. -/
lemma Vanishes.neg (a : Vanishes x t) : Vanishes (-x) t := Vanishes.mk a.fst.neg a.snd.neg
/-- If the vector field `x` vanishes identically at time `t`, so does `c • x` for every real
constant `c`. -/
lemma Vanishes.scale (a : Vanishes x t) (c : ℝ) : Vanishes (c • x) t :=
  Vanishes.mk (a.fst.scale c) (a.snd.scale c)
/-- If the vector field `x` vanishes identically at time `t`, then the dot product `y · x` with an
arbitrary vector field `y` vanishes identically at time `t`. -/
lemma Vanishes.pair (a : Vanishes x t) (y : Vec P T) : Gone (Fiber.pair y x) t :=
  (a.fst.mul _).add (a.snd.mul _)
/-- If the vector field `x` vanishes identically at time `t`, so does `F x` for an arbitrary matrix
field `F`. -/
lemma Vanishes.times (a : Vanishes x t) (F : Mat P T) : Vanishes (Fiber.times F x) t :=
  Vanishes.mk (a.pair _) (a.pair _)
/-- If the vector field `x` vanishes identically at time `t`, so does `byScalar f x = (f x₁, f x₂)`
for an arbitrary scalar field `f`. -/
lemma Vanishes.byScalar (a : Vanishes x t) (f : Field P T) : Vanishes (Fiber.byScalar f x) t :=
  Vanishes.mk (a.fst.mul _) (a.snd.mul _)
end

/-- If the vector field `x` vanishes identically at time `t`, so does its flux
`flux ι x = (x₁ ∂₂ x₂, -(x₁ ∂₁ x₂))`. No regularity is assumed. -/
lemma Vanishes.flux (a : Vanishes x t) (ι : Hom Plane P) : Vanishes (Fiber.flux ι x) t :=
  Vanishes.mk (a.fst.mul' _) (a.fst.mul' _).neg

/-- If a field `f`, smooth in the parameter, vanishes identically at time `t`, then so does every
directional derivative `column v f`. -/
lemma Gone.col (a : Gone f t) (b : Reg f) (v : P) : Gone (column v f) t := by
  have e : ⇑(timeEval t) ∘ f = 0 := funext fun p => a p
  have q := column_map b (timeEval t) v
  rw [e] at q
  intro p
  have m := congrFun q.symm p
  exact m.trans (by simp [column])

end
end BoussinesqWholePlane.Fiber
