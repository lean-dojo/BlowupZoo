/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Displacement

/-!
# Newton correction of the area and momentum defects in material coordinates

Throughout, `P` is a real normed space of independent parameters, `ι : Plane →L[ℝ] P` embeds the
physical plane so that the fibers `p + ι(ℝ²)` are copies of the plane, and a `Field P T` assigns
to each `p : P` a continuous real function of time on `[0,T]`. A displacement `X`, its velocity
and its acceleration are carried together as a triple (`Body`), with `F = 1 + DX` the deformation
gradient (`frame`), `H = X_tt - (0,θ)` the net force for the material temperature `θ` (`net`) and
`C = DH`.

A `Trial` is an approximate solution of the material equations `X(0) = 0`, `det F = 1`,
`Fᵀ H ∈ 𝒱^⊥` (`Exact`), together with a flux `U` with `div U = 1 - det F` and a momentum error `E`
with `Fᵀ H - E ∈ 𝒱^⊥`; here `𝒱` is the space `free` of solenoidal `L²` fields on each fiber. One
Newton step solves the projected Jacobi equation for `q = -E - 𝓛 U`, sets `W = U + v`, `Z = F W`
and replaces `X` by `X + Z`; the new defects `newFlux`, `newError` are quadratic in the old ones
and cost one spatial derivative, paid for by shrinking the Gevrey radius. Iterating on the radii
`sliceR r K n`, which decrease to half of `entryRadius r K`, the defects decay like `128⁻ⁿ` and
the increments like `2⁻ⁿ`, while the hypotheses of the Jacobi inverse persist.

## Main definitions

* `Triple`, `Jet`, `Body`, `Tensor`: a quantity with two time derivatives, for scalars, plane
  vectors and 2×2 matrices; `Varies`, `Motion`, `Changes` say the slots are time derivatives.
* `BodyEnergy`, `BodySup`, `TensorSup`, `Gain`: Gevrey energy and multiplier bounds on triples.
* `Trial`, `Errors`, `Exact`, `Repair`, `Correction`: the approximate and exact material equations
  and the output of one linear solve.
* `Base`, `Prepared`: pointwise and coefficient conditions under which the Jacobi inverse
  `Ready.inverse` applies, with slack `margin K` (`Base`) or exactly (`Prepared`).
* `Initial`, `Level`, `Initial.levels`: the starting data, the state after `n` corrections and
  the chosen infinite sequence of states.

## Main results

* `Trial.solve`: the linear correction `W`, `Z` with energy bounds `wCost K * e`, `zCost K * e`.
* `Repair.update`: `X + Z` with `newFlux`, `newError` is again a `Trial`.
* `Trial.advance`: one full step, with increment `fee * e` and new defects `fee * e ^ 2` at a
  smaller radius.
* `point_margin`, `Base.prepare`: the Jacobi inverse stays available after a perturbation of
  size `margin K`.
* `fee_step`, `Initial.step`, `Initial.levels_step`: all steps fit in a common positive radius
  and the `n`-th increment is at most `charge r K M e * 2⁻ⁿ`.

The module formalizes the section "Removing both nonlinear defects" of the companion (pages 21-22
for the correction and the stability of the inverse, and the constants `P_w`, `P_Z` of the
subsection "Counting the derivative loss" on page 23); `Trial` and `Exact` are the material
equations of page 9. The step costs `fee`, `budget` are this file's own explicit constants, with
growth `64ⁿ` and defect decay `128⁻ⁿ`. The limit of the sequence is taken in
`Proof/EndpointPlane.lean`.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

/-- A triple `(x, x', x'')` of elements of `R`. In this file the three slots hold a time-dependent
quantity, its first time derivative and its second time derivative; addition and scalar
multiplication are componentwise. -/
abbrev Triple (R : Type*) := R × R × R

/-- The predicate `Q` holds for each of the three components of the triple `x`. -/
structure Three {R : Type*} (Q : R → Prop) (x : Triple R) : Prop where
  /-- `Q` holds for the first component (the quantity itself). -/
  a : Q x.1
  /-- `Q` holds for the second component (the first time derivative). -/
  b : Q x.2.1
  /-- `Q` holds for the third component (the second time derivative). -/
  c : Q x.2.2

/-- The relation `Q` links consecutive components of the triple `x`: `Q x.1 x.2.1` and `Q x.2.1
x.2.2`. With `Q` the relation "is the time derivative of", it says that the triple consists of a
quantity and its first two time derivatives. -/
structure Runs {R : Type*} (Q : R → R → Prop) (x : Triple R) : Prop where
  /-- The first component is related to the second (position to velocity). -/
  pos : Q x.1 x.2.1
  /-- The second component is related to the third (velocity to acceleration). -/
  vel : Q x.2.1 x.2.2

/-- A scalar field on `P × [0,T]` together with two further scalar fields in the slots of its first
and second time derivatives. -/
abbrev Jet (P : Type) (T : ℝ) := Triple (Field P T)
/-- A plane vector field on `P × [0,T]` (two scalar components) together with two further vector
fields in the slots of its first and second time derivatives: displacement, velocity,
acceleration. -/
abbrev Body (P : Type) (T : ℝ) := Triple (Vec P T)
/-- A 2×2 matrix field on `P × [0,T]` (two rows) together with two further matrix fields in the
slots of its first and second time derivatives. -/
abbrev Tensor (P : Type) (T : ℝ) := Triple (Mat P T)
/-- The scalar triple `a = (f, f', f'')` really consists of time derivatives: for every `p`, `f p t
- f p 0 = ∫₀ᵗ f' p` and `f' p t - f' p 0 = ∫₀ᵗ f'' p` on `[0,T]` (`Step` twice). -/
abbrev Varies (ht : 0<T) (a : Jet P T) := Runs (Step ht) a
/-- The vector triple `a = (x, x', x'')` consists of time derivatives: each component of `x'` is the
time derivative of the corresponding component of `x`, and likewise `x''` of `x'`, in the integral
sense of `Step`. -/
abbrev Motion (ht : 0<T) (a : Body P T) := Runs (Moves ht) a
/-- The matrix triple `a = (F, F', F'')` consists of time derivatives, entry by entry, in the
integral sense of `Step`. -/
abbrev Changes (ht : 0<T) (a : Tensor P T) := Runs (Evolves ht) a
/-- Each of the six scalar components of the vector triple `a` has the energy bound `Energy ι r A`:
its restrictions to the fibers `p + ι(ℝ²)` are given by an `L²`-valued map of `p` with Gevrey-2
bound `A` at radius `r`. -/
abbrev BodyEnergy (ι : Hom Plane P) (r A : ℝ) (a : Body P T) := Three (VectorBound ι r A) a
/-- Each of the six scalar components of the vector triple `a` has the multiplier bound `Mult ι r
A`: a Gevrey-2 bound `A` at radius `r` in the supremum norm over time, with bounded continuous
restrictions to the fibers. -/
abbrev BodySup (ι : Hom Plane P) (r A : ℝ) (a : Body P T) := Three (Uniform ι r A) a
/-- Each of the twelve entries of the matrix triple `a` has the multiplier bound `Mult ι r A`
(Gevrey-2 supremum bound `A` at radius `r`). -/
abbrev TensorSup (ι : Hom Plane P) (r A : ℝ) (a : Tensor P T) := Three (MatrixBound ι r A) a
/-- All components of the vector triple `a` are invariant under translation of `p` by every element
of `Γ`. -/
abbrev Cyclic (Γ : Set P) (a : Body P T) := Three (Periods Γ) a
/-- All entries of the matrix triple `a` are invariant under translation of `p` by every element of
`Γ`. -/
abbrev CyclicMat (Γ : Set P) (a : Tensor P T) := Three (PeriodicMat Γ) a
/-- All six scalar components of the vector triple `a` are smooth (`C^∞`) as maps from `P` to
continuous functions of time. -/
abbrev Nice (a : Body P T) := Three Good a

section
variable {R : Type*}

/-- The triple of first components of a triple of pairs: for a vector triple `(x, x', x'')` it is
the scalar triple `(x₁, x₁', x₁'')`. -/
def parallel (a : Triple (Duo R)) : Triple R := (a.1.1,a.2.1.1,a.2.2.1)
/-- The triple of second components of a triple of pairs: for a vector triple `(x, x', x'')` it is
the scalar triple `(x₂, x₂', x₂'')`. -/
def acrossRow (a : Triple (Duo R)) : Triple R := (a.1.2,a.2.1.2,a.2.2.2)
/-- Assembles two triples `a`, `b` into the triple of pairs `((a, b), (a', b'), (a'', b''))`;
inverse to taking `parallel` and `acrossRow`. -/
def rows (a b : Triple R) : Triple (Duo R) := ((a.1,b.1),(a.2.1,b.2.1),(a.2.2,b.2.2))

variable [Mul R] [Add R]

/-- Product of two triples by the Leibniz rule to second order: `(a b, a' b + a b', (a'' b + a' b')
+ (a' b' + a b''))`, the value and first two time derivatives of the product `a b`. -/
def jetMul (a b : Triple R) : Triple R :=
  (a.1*b.1,a.2.1*b.1+a.1*b.2.1,
    (a.2.2*b.1+a.2.1*b.2.1)+(a.2.1*b.2.1+a.1*b.2.2))

/-- Product of a scalar triple `a` with a vector triple `x`, by `jetMul` in each of the two
components: the value and first two time derivatives of the vector `a x`. -/
def jetBy (a : Triple R) (x : Triple (Duo R)) :=
  rows (jetMul a (parallel x)) (jetMul a (acrossRow x))

/-- A matrix triple `a = (F, F', F'')` applied to a vector triple `x = (x, x', x'')` by the Leibniz
rule: `(F x, F' x + F x', F'' x + F' x' + (F' x' + F x''))`, the value and first two time
derivatives of `F x`. Matrices act on vectors by rows (`times`). -/
def actOn (a : Triple (Quad R)) (x : Triple (Duo R)) : Triple (Duo R) :=
  (times a.1 x.1,times a.2.1 x.1+times a.1 x.2.1,
    acc a.1 a.2.1 a.2.2 x.1 x.2.1 x.2.2)

end

/-- The spatial derivative matrix `D ι` along the fibers, applied to each of the three slots of a
vector triple. -/
def jetD (ι : Hom Plane P) (a : Body P T) : Tensor P T := (D ι a.1,D ι a.2.1,D ι a.2.2)
/-- The deformation gradient with its time derivatives: for a displacement triple `a = (X, X', X'')`
it is `(1 + D X, D X', D X'')`, written `(F, F_t, F_tt)` in the companion. -/
def frames (ι : Hom Plane P) (a : Body P T) : Tensor P T := (frame ι a.1,D ι a.2.1,D ι a.2.2)
/-- The divergence `div ι` along the fibers, applied to each of the three slots of a vector
triple. -/
def jetDiv (ι : Hom Plane P) (a : Body P T) : Jet P T := (div ι a.1,div ι a.2.1,div ι a.2.2)
/-- The directional derivative `column v` in the fixed direction `v : P`, applied to each of the
three slots of a scalar triple. -/
def jetCol (v : P) (a : Jet P T) : Jet P T := (column v a.1,column v a.2.1,column v a.2.2)
/-- The quadratic flux `𝒥(Z) = (Z₁ ∂_y Z₂, -(Z₁ ∂_x Z₂))` with its first two time derivatives
computed by the Leibniz rule (`jetMul`) from the triple `a = (Z, Z', Z'')`. Here `∂_x`, `∂_y` are
the derivatives in the directions `ι ex`, `ι ey`; the first slot is `flux ι Z`, whose divergence is
`det (D Z)`. -/
def jetFlux (ι : Hom Plane P) (a : Body P T) : Body P T :=
  rows (jetMul (parallel a) (jetCol (ι ey) (acrossRow a)))
    (-(jetMul (parallel a) (jetCol (ι ex) (acrossRow a))))

/-- The buoyancy force `(0, θ)` of the temperature field `θ`: it acts in the second (vertical)
coordinate with a plus sign. -/
def forcing (θ : Field P T) : Vec P T := (0,θ)
/-- The net force `H = X'' - (0, θ)`: the acceleration slot of the triple `x` minus the buoyancy of
`θ`. For an exact flow this is minus the pressure gradient at the moved point. -/
def net (θ : Field P T) (x : Body P T) := x.2.2 - forcing θ
/-- The pulled back force `Fᵀ H`, where `F = 1 + D X` is the deformation gradient of the first slot
of `x` (`turn` is the transpose) and `H = net θ x`. The momentum equation (`Exact.mom`) asks that
on every fiber it lie in `𝒱^⊥`, the orthogonal complement of the solenoidal fields, which is the
`L²` closure of the gradients. -/
def pull (ι : Hom Plane P) (θ : Field P T) (x : Body P T) :=
  times (turn (frame ι x.1)) (net θ x)
/-- The linearized momentum operator `𝓛_{F,C} x = Fᵀ (F x)_tt - Cᵀ F x` before projection, where `a
= (F, F', F'')`, the triple `x` supplies `x`, `x_t`, `x_tt`, and `(F x)_tt` is expanded by the
Leibniz rule (`jac`). -/
def linear (a : Tensor P T) (C : Mat P T) (x : Body P T) :=
  jac a.1 a.2.1 a.2.2 C x.1 x.2.1 x.2.2

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The first slot of `actOn a x` is the matrix `a.1` applied to the vector `x.1` (definitional). -/
lemma actOn_first (a : Tensor P T) (x : Body P T) : (actOn a x).1 = times a.1 x.1 := rfl
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The first slot of `jetBy a x` is the scalar `a.1` times the vector `x.1` (definitional). -/
lemma jetBy_first (a : Jet P T) (x : Body P T) : (jetBy a x).1 = byScalar a.1 x.1 := rfl
/-- The first slot of `jetFlux ι x` is the flux `flux ι x.1` of the first slot (definitional). -/
lemma jetFlux_first (ι : Hom Plane P) (x : Body P T) :
    (jetFlux ι x).1 = flux ι x.1 := rfl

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}

section
set_option linter.unusedSectionVars false

/-- The zero scalar triple satisfies the time derivative relations `Varies`, for `0 < T`. -/
lemma Varies.zero (ht : 0<T) : Varies ht (0 : Jet P T) := ⟨Step.zero ht,Step.zero ht⟩
/-- If the scalar triples `a` and `b` consist of time derivatives (`Varies`), so does `a + b`. -/
lemma Varies.add (h : Varies ht a) (k : Varies ht b) : Varies ht (a+b) :=
  ⟨h.pos.add k.pos,h.vel.add k.vel⟩
/-- If the scalar triples `a` and `b` consist of time derivatives (`Varies`), so does `a - b`. -/
lemma Varies.sub (h : Varies ht a) (k : Varies ht b) : Varies ht (a-b) :=
  ⟨h.pos.sub k.pos,h.vel.sub k.vel⟩
/-- If the scalar triple `a` consists of time derivatives (`Varies`), so does `-a`. -/
lemma Varies.neg (h : Varies ht a) : Varies ht (-a) := ⟨h.pos.neg,h.vel.neg⟩
/-- If the scalar triple `a` consists of time derivatives (`Varies`), so does `c • a` for a real
constant `c`. -/
lemma Varies.scale (h : Varies ht a) (c : ℝ) : Varies ht (c • a) :=
  ⟨h.pos.scale c,h.vel.scale c⟩
/-- If the scalar triples `a` and `b` consist of time derivatives (`Varies`), so does their Leibniz
product `jetMul a b`. -/
lemma Varies.mul (h : Varies ht a) (k : Varies ht b) : Varies ht (jetMul a b) :=
  ⟨h.pos.mul k.pos,(h.vel.mul k.pos).add (h.pos.mul k.vel)⟩

/-- The zero vector triple satisfies the time derivative relations `Motion`, for `0 < T`. -/
lemma Motion.zero (ht : 0<T) : Motion ht (0 : Body P T) := ⟨Moves.zero ht,Moves.zero ht⟩
/-- If the vector triples `X` and `Y` consist of time derivatives (`Motion`), so does `X + Y`. -/
lemma Motion.add (h : Motion ht X) (k : Motion ht Y) : Motion ht (X+Y) :=
  ⟨h.pos.add k.pos,h.vel.add k.vel⟩
/-- If the vector triples `X` and `Y` consist of time derivatives (`Motion`), so does `X - Y`. -/
lemma Motion.sub (h : Motion ht X) (k : Motion ht Y) : Motion ht (X-Y) :=
  ⟨h.pos.sub k.pos,h.vel.sub k.vel⟩
/-- If the vector triple `X` consists of time derivatives (`Motion`), so does `-X`. -/
lemma Motion.neg (h : Motion ht X) : Motion ht (-X) := ⟨h.pos.neg,h.vel.neg⟩
/-- If the vector triple `X` consists of time derivatives (`Motion`), so does `c • X` for a real
constant `c`. -/
lemma Motion.scale (h : Motion ht X) (c : ℝ) : Motion ht (c • X) :=
  ⟨h.pos.scale c,h.vel.scale c⟩
/-- If the vector triple `X` consists of time derivatives, so does the scalar triple of its first
components. -/
lemma Motion.fst (h : Motion ht X) : Varies ht (parallel X) := ⟨h.pos.x,h.vel.x⟩
/-- If the vector triple `X` consists of time derivatives, so does the scalar triple of its second
components. -/
lemma Motion.snd (h : Motion ht X) : Varies ht (acrossRow X) := ⟨h.pos.y,h.vel.y⟩
/-- Two scalar triples consisting of time derivatives assemble (`rows`) into a vector triple
consisting of time derivatives. -/
lemma Varies.rows (h : Varies ht a) (k : Varies ht b) : Motion ht (Fiber.rows a b) :=
  ⟨⟨h.pos,k.pos⟩,⟨h.vel,k.vel⟩⟩
/-- If the vector triple `X` and the scalar triple `a` consist of time derivatives, so does the
product triple `jetBy a X`. -/
lemma Motion.byJet (h : Motion ht X) (k : Varies ht a) : Motion ht (jetBy a X) :=
  (k.mul h.fst).rows (k.mul h.snd)
/-- If the vector triple `X` and the matrix triple `J` consist of time derivatives, so does `actOn J
X`, the triple of `J X`. -/
lemma Motion.act (h : Motion ht X) (k : Changes ht J) : Motion ht (actOn J X) :=
  ⟨k.pos.times h.pos,(k.vel.times h.pos).add (k.pos.times h.vel)⟩
end

/-- If all components of the vector triple `X` are smooth, then the three second components are
smooth. -/
lemma Nice.snd (h : Nice X) : Three Reg (acrossRow X) := ⟨h.a.y,h.b.y,h.c.y⟩

/-- If the scalar triple `a` consists of time derivatives and its three slots are smooth in `p`,
then the triple of directional derivatives `jetCol v a` consists of time derivatives:
differentiation in a direction `v : P` commutes with the time derivative. -/
lemma Varies.col (h : Varies ht a) (k : Three Reg a) (v : P) :
    Varies ht (jetCol v a) :=
  ⟨h.pos.col k.a k.b _,h.vel.col k.b k.c _⟩

/-- If the vector triple `X` consists of time derivatives and is smooth (`Nice`), then the triple of
divergences `jetDiv ι X` consists of time derivatives. -/
lemma Motion.div (h : Motion ht X) (k : Nice X) (ι : Hom Plane P) : Varies ht (jetDiv ι X) :=
  ⟨h.pos.div k.a k.b _,h.vel.div k.b k.c _⟩

/-- If the vector triple `X` consists of time derivatives and is smooth (`Nice`), then `jetFlux ι X`
consists of time derivatives, i.e. it is the quadratic flux of `X.1` with its first two time
derivatives. -/
lemma Motion.flux (h : Motion ht X) (k : Nice X) (ι : Hom Plane P) : Motion ht (jetFlux ι X) :=
  (h.fst.mul (h.snd.col k.snd _)).rows (h.fst.mul (h.snd.col k.snd _)).neg

/-- If the vector triple `X` consists of time derivatives and is smooth (`Nice`), then the
deformation gradient triple `frames ι X` consists of time derivatives (`Changes`). -/
lemma Motion.frames (h : Motion ht X) (k : Nice X) (ι : Hom Plane P) :
    Changes ht (Fiber.frames ι X) :=
  ⟨h.pos.frame k.a k.b _,h.vel.D k.b k.c _⟩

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}

/-- All three slots of the scalar triple `a` are invariant under translation of `p` by every element
of `Γ`. -/
abbrev Recurs (Γ : Set P) (a : Jet P T) := Three (Repeats Γ) a

section
omit [NormedSpace ℝ P]
/-- The sum of two `Γ`-periodic scalar triples is `Γ`-periodic. -/
lemma Recurs.add (h : Recurs Γ a) (k : Recurs Γ b) : Recurs Γ (a+b) :=
  ⟨h.a.add k.a,h.b.add k.b,h.c.add k.c⟩
/-- The difference of two `Γ`-periodic scalar triples is `Γ`-periodic. -/
lemma Recurs.sub (h : Recurs Γ a) (k : Recurs Γ b) : Recurs Γ (a-b) :=
  ⟨h.a.sub k.a,h.b.sub k.b,h.c.sub k.c⟩
/-- The negative of a `Γ`-periodic scalar triple is `Γ`-periodic. -/
lemma Recurs.neg (h : Recurs Γ a) : Recurs Γ (-a) := ⟨h.a.neg,h.b.neg,h.c.neg⟩
/-- The Leibniz product `jetMul a b` of two `Γ`-periodic scalar triples is `Γ`-periodic. -/
lemma Recurs.mul (h : Recurs Γ a) (k : Recurs Γ b) : Recurs Γ (jetMul a b) :=
  ⟨h.a.mul k.a,(h.b.mul k.a).add (h.a.mul k.b),
    ((h.c.mul k.a).add (h.b.mul k.b)).add ((h.b.mul k.b).add (h.a.mul k.c))⟩
/-- Two `Γ`-periodic scalar triples assemble (`rows`) into a `Γ`-periodic vector triple. -/
lemma Recurs.rows (h : Recurs Γ a) (k : Recurs Γ b) : Cyclic Γ (Fiber.rows a b) :=
  ⟨⟨h.a,k.a⟩,⟨h.b,k.b⟩,⟨h.c,k.c⟩⟩
/-- The zero vector triple is `Γ`-periodic. -/
lemma Cyclic.zero : Cyclic Γ (0 : Body P T) := ⟨Periods.zero,Periods.zero,Periods.zero⟩
/-- The first components of a `Γ`-periodic vector triple form a `Γ`-periodic scalar triple. -/
lemma Cyclic.fst (h : Cyclic Γ X) : Recurs Γ (parallel X) := ⟨h.a.x,h.b.x,h.c.x⟩
/-- The second components of a `Γ`-periodic vector triple form a `Γ`-periodic scalar triple. -/
lemma Cyclic.snd (h : Cyclic Γ X) : Recurs Γ (acrossRow X) := ⟨h.a.y,h.b.y,h.c.y⟩
/-- The sum of two `Γ`-periodic vector triples is `Γ`-periodic. -/
lemma Cyclic.add (h : Cyclic Γ X) (k : Cyclic Γ Y) : Cyclic Γ (X+Y) :=
  ⟨h.a.add k.a,h.b.add k.b,h.c.add k.c⟩
/-- The difference of two `Γ`-periodic vector triples is `Γ`-periodic. -/
lemma Cyclic.sub (h : Cyclic Γ X) (k : Cyclic Γ Y) : Cyclic Γ (X-Y) :=
  ⟨h.a.sub k.a,h.b.sub k.b,h.c.sub k.c⟩
/-- The negative of a `Γ`-periodic vector triple is `Γ`-periodic. -/
lemma Cyclic.neg (h : Cyclic Γ X) : Cyclic Γ (-X) := ⟨h.a.neg,h.b.neg,h.c.neg⟩
/-- A real multiple `c • X` of a `Γ`-periodic vector triple is `Γ`-periodic. -/
lemma Cyclic.scale (h : Cyclic Γ X) (c : ℝ) : Cyclic Γ (c • X) :=
  ⟨h.a.scale c,h.b.scale c,h.c.scale c⟩
/-- The product `jetBy a X` of a `Γ`-periodic scalar triple and a `Γ`-periodic vector triple is
`Γ`-periodic. -/
lemma Cyclic.byJet (h : Cyclic Γ X) (k : Recurs Γ a) : Cyclic Γ (jetBy a X) :=
  (k.mul h.fst).rows (k.mul h.snd)
/-- A `Γ`-periodic matrix triple applied (`actOn`) to a `Γ`-periodic vector triple is
`Γ`-periodic. -/
lemma Cyclic.act (h : Cyclic Γ X) (k : CyclicMat Γ J) : Cyclic Γ (actOn J X) :=
  ⟨h.a.times k.a,(h.a.times k.b).add (h.b.times k.a),h.a.acc h.b h.c k.a k.b k.c⟩
/-- If the vector triple `X`, the matrix triple `J` and the matrix `C` are `Γ`-periodic, then so is
the linearized momentum `linear J C X`. -/
lemma Cyclic.linear (h : Cyclic Γ X) (k : CyclicMat Γ J) (m : PeriodicMat Γ C) :
    Periods Γ (Fiber.linear J C X) := h.a.jac h.b h.c k.a k.b k.c m
/-- If the vector triple `X` and the temperature `θ` are `Γ`-periodic, then so is the net force `net
θ X`. -/
lemma Cyclic.net (h : Cyclic Γ X) (k : Repeats Γ θ) : Periods Γ (Fiber.net θ X) :=
  h.c.sub ⟨Repeats.zero,k⟩
end

/-- Directional derivatives in a direction `v : P` of a `Γ`-periodic scalar triple are
`Γ`-periodic. -/
lemma Recurs.col (h : Recurs Γ a) (v : P) : Recurs Γ (jetCol v a) :=
  ⟨h.a.col _,h.b.col _,h.c.col _⟩

/-- The divergence triple `jetDiv ι X` of a `Γ`-periodic vector triple is `Γ`-periodic. -/
lemma Cyclic.div (h : Cyclic Γ X) (ι : Hom Plane P) : Recurs Γ (jetDiv ι X) :=
  ⟨h.a.div _,h.b.div _,h.c.div _⟩

/-- The quadratic flux triple `jetFlux ι X` of a `Γ`-periodic vector triple is `Γ`-periodic. -/
lemma Cyclic.flux (h : Cyclic Γ X) (ι : Hom Plane P) : Cyclic Γ (jetFlux ι X) :=
  (h.fst.mul (h.snd.col _)).rows (h.fst.mul (h.snd.col _)).neg

/-- The deformation gradient triple `frames ι X` of a `Γ`-periodic vector triple is `Γ`-periodic. -/
lemma Cyclic.frames (h : Cyclic Γ X) (ι : Hom Plane P) : CyclicMat Γ (Fiber.frames ι X) :=
  ⟨h.a.frame _,h.b.D _,h.c.D _⟩

/-- If the vector triple `X` and the temperature `θ` are `Γ`-periodic, then so is the pulled back
force `pull ι θ X`. -/
lemma Cyclic.pull (h : Cyclic Γ X) (k : Repeats Γ θ) (ι : Hom Plane P) :
    Periods Γ (Fiber.pull ι θ X) := (h.net k).times (h.a.frame ι).turn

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}

/-- Each of the three slots of the scalar triple `a` has the energy bound `Energy ι r A` (Gevrey-2
bound `A` at radius `r` for the `L²` representative along the fibers). -/
abbrev JetEnergy (ι : Hom Plane P) (r A : ℝ) (a : Jet P T) := Three (Energy ι r A) a
/-- Each of the three slots of the scalar triple `a` has the multiplier bound `Mult ι r A` (Gevrey-2
supremum bound `A` at radius `r`). -/
abbrev JetSup (ι : Hom Plane P) (r A : ℝ) (a : Jet P T) := Three (Mult ι r A) a

/-- An energy bound `A` on a scalar triple may be weakened to any `B ≥ A`. -/
lemma JetEnergy.mono (h : JetEnergy ι r A a) (e : A≤B) : JetEnergy ι r B a :=
  ⟨h.a.mono e,h.b.mono e,h.c.mono e⟩
/-- An energy bound on a scalar triple at radius `r` holds at every radius `0 < s ≤ r` with the same
constant. -/
lemma JetEnergy.shrink (h : JetEnergy ι r A a) (hs : 0<s) (e : s≤r) : JetEnergy ι s A a :=
  ⟨h.a.shrink hs e,h.b.shrink hs e,h.c.shrink hs e⟩
/-- The negative of a scalar triple has the same energy bound. -/
lemma JetEnergy.neg (h : JetEnergy ι r A a) : JetEnergy ι r A (-a) :=
  ⟨h.a.neg,h.b.neg,h.c.neg⟩
/-- Energy bounds `A` and `B` at the same radius on two scalar triples give the bound `A + B` for
their sum. -/
lemma JetEnergy.add (h : JetEnergy ι r A a) (k : JetEnergy ι r B b) : JetEnergy ι r (A+B) (a+b) :=
  ⟨h.a.add k.a,h.b.add k.b,h.c.add k.c⟩
/-- Energy bounds `A` and `B` at the same radius on two scalar triples give the bound `A + B` for
their difference. -/
lemma JetEnergy.sub (h : JetEnergy ι r A a) (k : JetEnergy ι r B b) : JetEnergy ι r (A+B) (a-b) :=
  ⟨h.a.sub k.a,h.b.sub k.b,h.c.sub k.c⟩
/-- Two scalar triples with the energy bound `A` at radius `r` assemble (`rows`) into a vector
triple with the same bound. -/
lemma JetEnergy.rows (h : JetEnergy ι r A a) (k : JetEnergy ι r A b) :
    BodyEnergy ι r A (Fiber.rows a b) := ⟨⟨h.a,k.a⟩,⟨h.b,k.b⟩,⟨h.c,k.c⟩⟩
/-- If the scalar triple `a` has the energy bound `A` and `b` the multiplier bound `B` at radius
`r`, then the Leibniz product `jetMul b a` has the energy bound `4 B A` at radius `r`; the factor 4
counts the terms of the second derivative. -/
lemma JetEnergy.mul (h : JetEnergy ι r A a) (k : JetSup ι r B b) :
    JetEnergy ι r (4*B*A) (jetMul b a) := by
  have n := mul_nonneg k.a.sup.nn h.a.nn
  exact ⟨(h.a.mul k.a).mono (by nlinarith),
    ((h.a.mul k.b).add (h.b.mul k.a)).mono (by nlinarith),
    (((h.a.mul k.c).add (h.b.mul k.b)).add
      ((h.b.mul k.b).add (h.c.mul k.a))).mono (le_of_eq (by ring))⟩
/-- The Leibniz product of triples over a commutative ring is commutative. -/
lemma jetMul_comm {R : Type*} [CommRing R] (a b : Triple R) : jetMul a b = jetMul b a := by
  apply Prod.ext
  · exact mul_comm _ _
  apply Prod.ext <;> simp only [jetMul] <;> ring
/-- `JetEnergy.mul` with the factors in the other order: `jetMul a b` has the energy bound `4 B A`
when `a` has the energy bound `A` and `b` the multiplier bound `B` at radius `r`. -/
lemma JetEnergy.mul' (h : JetEnergy ι r A a) (k : JetSup ι r B b) :
    JetEnergy ι r (4*B*A) (jetMul a b) := by rw [jetMul_comm];exact h.mul k

/-- The first components of a vector triple with the energy bound `A` at radius `r` form a scalar
triple with the same bound. -/
lemma BodyEnergy.fst (h : BodyEnergy ι r A X) : JetEnergy ι r A (parallel X) :=
  ⟨h.a.x,h.b.x,h.c.x⟩
/-- The second components of a vector triple with the energy bound `A` at radius `r` form a scalar
triple with the same bound. -/
lemma BodyEnergy.snd (h : BodyEnergy ι r A X) : JetEnergy ι r A (acrossRow X) :=
  ⟨h.a.y,h.b.y,h.c.y⟩
/-- The constant `A` in an energy bound `BodyEnergy ι r A X` is nonnegative. -/
lemma BodyEnergy.nn (h : BodyEnergy ι r A X) : 0 ≤ A := h.a.nn
/-- The radius `r` in an energy bound `BodyEnergy ι r A X` is positive. -/
lemma BodyEnergy.rad (h : BodyEnergy ι r A X) : 0 < r := h.a.rad
/-- A vector triple with an energy bound is smooth in `p` in all components (`Nice`). -/
lemma BodyEnergy.nice (h : BodyEnergy ι r A X) : Nice X := ⟨h.a.good,h.b.good,h.c.good⟩
/-- The zero vector triple has the energy bound `0` at every radius `r > 0`. -/
lemma BodyEnergy.zero (hr : 0<r) : BodyEnergy ι r 0 (0:Body P T) :=
  ⟨VectorBound.zero hr,VectorBound.zero hr,VectorBound.zero hr⟩
/-- An energy bound `A` on a vector triple may be weakened to any `B ≥ A`. -/
lemma BodyEnergy.mono (h : BodyEnergy ι r A X) (e : A≤B) : BodyEnergy ι r B X :=
  ⟨h.a.mono e,h.b.mono e,h.c.mono e⟩
/-- An energy bound on a vector triple at radius `r` holds at every radius `0 < s ≤ r` with the same
constant. -/
lemma BodyEnergy.shrink (h : BodyEnergy ι r A X) (hs : 0<s) (e : s≤r) : BodyEnergy ι s A X :=
  ⟨h.a.shrink hs e,h.b.shrink hs e,h.c.shrink hs e⟩
/-- The negative of a vector triple has the same energy bound. -/
lemma BodyEnergy.neg (h : BodyEnergy ι r A X) : BodyEnergy ι r A (-X) :=
  ⟨h.a.neg,h.b.neg,h.c.neg⟩
/-- Energy bounds `A` and `B` at the same radius on two vector triples give the bound `A + B` for
their sum. -/
lemma BodyEnergy.add (h : BodyEnergy ι r A X) (k : BodyEnergy ι r B Y) :
    BodyEnergy ι r (A+B) (X+Y) := ⟨h.a.add k.a,h.b.add k.b,h.c.add k.c⟩
/-- Energy bounds `A` and `B` at the same radius on two vector triples give the bound `A + B` for
their difference. -/
lemma BodyEnergy.sub (h : BodyEnergy ι r A X) (k : BodyEnergy ι r B Y) :
    BodyEnergy ι r (A+B) (X-Y) := ⟨h.a.sub k.a,h.b.sub k.b,h.c.sub k.c⟩
/-- If the vector triple `X` has the energy bound `A` at radius `r`, then `c • X` has the bound `|c|
A`. -/
lemma BodyEnergy.scale (h : BodyEnergy ι r A X) (c : ℝ) : BodyEnergy ι r (|c| * A) (c • X) :=
  ⟨h.a.scale c,h.b.scale c,h.c.scale c⟩
/-- If the vector triple `X` has the energy bound `A` and the scalar triple `a` the multiplier bound
`B` at radius `r`, then the product triple `jetBy a X` has the energy bound `4 B A`. -/
lemma BodyEnergy.byJet (h : BodyEnergy ι r A X) (k : JetSup ι r B a) :
    BodyEnergy ι r (4*B*A) (jetBy a X) := (h.fst.mul k).rows (h.snd.mul k)
/-- If the vector triple `X` has the energy bound `A` and the matrix triple `J` the multiplier bound
`B` at radius `r`, then `actOn J X` (the triple of `J X`) has the energy bound `8 B A`. -/
lemma BodyEnergy.act (h : BodyEnergy ι r A X) (k : TensorSup ι r B J) :
    BodyEnergy ι r (8*B*A) (actOn J X) := by
  have n := mul_nonneg k.a.x.x.sup.nn h.a.nn
  exact ⟨(h.a.times k.a).mono (by nlinarith),
    ((h.a.times k.b).add (h.b.times k.a)).mono (by nlinarith),h.a.acc h.b h.c k.a k.b k.c⟩
/-- If the vector triple `X` has the energy bound `A`, and the matrix triple `J` and the matrix `C`
have the multiplier bound `B` at radius `r`, then the linearized momentum `linear J C X` has the
energy bound `20 B² A` in each component. -/
lemma BodyEnergy.linear (h : BodyEnergy ι r A X) (k : TensorSup ι r B J) (m : MatrixBound ι r B C) :
    VectorBound ι r (20*B^2*A) (Fiber.linear J C X) :=
  h.a.jac h.b h.c k.a k.b k.c m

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}

/-- If the temperature `θ` has the energy bound `A` at radius `r`, so does the buoyancy vector `(0,
θ)`. -/
lemma Energy.forcing (h : Energy ι r A θ) : VectorBound ι r A (Fiber.forcing θ) :=
  ⟨(Energy.zero h.rad).mono h.nn,h⟩
/-- If the vector triple `X` has the energy bound `A` and the temperature `θ` the energy bound `B`
at radius `r`, then the net force `net θ X` has the energy bound `A + B`. -/
lemma BodyEnergy.net (h : BodyEnergy ι r A X) (k : Energy ι r B θ) :
    VectorBound ι r (A+B) (Fiber.net θ X) := h.c.sub k.forcing

/-- From energy to supremum bounds with loss of radius: if `X` has the energy bound `A` at radius
`r`, `0 < s < r` and `‖ι‖ ≤ B`, then `X` has the multiplier bound `embedCost r s B * A` at radius
`s`. -/
lemma BodyEnergy.embed (a : BodyEnergy ι r A X) (hs : 0<s) (e : s<r) (k : ‖ι‖ ≤ B) :
    BodySup ι s (embedCost r s B*A) X :=
  ⟨a.a.embed hs e k,a.b.embed hs e k,a.c.embed hs e k⟩
/-- One spatial derivative with loss of radius: if `X` has the energy bound `A` at radius `r`, `0 <
s < r` and `‖ι‖ ≤ B`, then the derivative triple `jetD ι X` has the multiplier bound `dCost r s B *
A` at radius `s`. -/
lemma BodyEnergy.der (a : BodyEnergy ι r A X) (hs : 0<s) (e : s<r) (k : ‖ι‖ ≤ B) :
    TensorSup ι s (dCost r s B*A) (jetD ι X) :=
  ⟨a.a.der hs e k,a.b.der hs e k,a.c.der hs e k⟩
/-- If the derivative triple `jetD ι X` has the multiplier bound `A` at radius `r`, then the
divergence triple `jetDiv ι X` has the multiplier bound `2 A`. -/
lemma TensorSup.div (a : TensorSup ι r A (jetD ι X)) :
    JetSup ι r (2*A) (jetDiv ι X) := ⟨a.a.div,a.b.div,a.c.div⟩
/-- If the derivative triple `jetD ι X` has the multiplier bound `A` at radius `r`, then so do the
`x`-derivatives (direction `ι ex`) of the second components of `X`. -/
lemma TensorSup.ex (a : TensorSup ι r A (jetD ι X)) :
    JetSup ι r A (jetCol (ι Fiber.ex) (acrossRow X)) := ⟨a.a.y.x,a.b.y.x,a.c.y.x⟩
/-- If the derivative triple `jetD ι X` has the multiplier bound `A` at radius `r`, then so do the
`y`-derivatives (direction `ι ey`) of the second components of `X`. -/
lemma TensorSup.ey (a : TensorSup ι r A (jetD ι X)) :
    JetSup ι r A (jetCol (ι Fiber.ey) (acrossRow X)) := ⟨a.a.y.y,a.b.y.y,a.c.y.y⟩
/-- If the vector triple `X` has the energy bound `A` and its derivative triple `jetD ι X` the
multiplier bound `B` at radius `r`, then the quadratic flux triple `jetFlux ι X` has the energy
bound `4 B A`. -/
lemma BodyEnergy.flux (h : BodyEnergy ι r A X) (k : TensorSup ι r B (jetD ι X)) :
    BodyEnergy ι r (4*B*A) (jetFlux ι X) :=
  (h.fst.mul' k.ey).rows (h.fst.mul' k.ex).neg

variable {M N : ℝ} {J' : Tensor P T}

/-- A multiplier bound `A` on a matrix triple may be weakened to any `B ≥ A`. -/
lemma TensorSup.mono (h : TensorSup ι r A J) (e : A≤B) : TensorSup ι r B J :=
  ⟨h.a.mono e,h.b.mono e,h.c.mono e⟩
/-- A multiplier bound on a matrix triple at radius `r` holds at every radius `0 < s ≤ r` with the
same constant. -/
lemma TensorSup.shrink (h : TensorSup ι r A J) (hs : 0<s) (e : s≤r) : TensorSup ι s A J :=
  ⟨h.a.shrink hs e,h.b.shrink hs e,h.c.shrink hs e⟩
/-- Multiplier bounds `A` and `B` at the same radius on two matrix triples give the bound `A + B`
for their sum. -/
lemma TensorSup.add (h : TensorSup ι r A J) (k : TensorSup ι r B J') :
    TensorSup ι r (A+B) (J+J') := ⟨h.a.add k.a,h.b.add k.b,h.c.add k.c⟩
/-- A multiplier bound `A` on a vector triple may be weakened to any `B ≥ A`. -/
lemma BodySup.mono (h : BodySup ι r A X) (e : A≤B) : BodySup ι r B X :=
  ⟨h.a.mono e,h.b.mono e,h.c.mono e⟩
/-- A multiplier bound on a vector triple at radius `r` holds at every radius `0 < s ≤ r` with the
same constant. -/
lemma BodySup.shrink (h : BodySup ι r A X) (hs : 0<s) (e : s≤r) : BodySup ι s A X :=
  ⟨h.a.shrink hs e,h.b.shrink hs e,h.c.shrink hs e⟩
/-- Multiplier bounds `A` and `B` at the same radius on two vector triples give the bound `A + B`
for their sum. -/
lemma BodySup.add (h : BodySup ι r A X) (k : BodySup ι r B Y) :
    BodySup ι r (A+B) (X+Y) := ⟨h.a.add k.a,h.b.add k.b,h.c.add k.c⟩
/-- Multiplier bounds `A` and `B` at the same radius on two vector triples give the bound `A + B`
for their difference. -/
lemma BodySup.sub (h : BodySup ι r A X) (k : BodySup ι r B Y) :
    BodySup ι r (A+B) (X-Y) := ⟨h.a.sub k.a,h.b.sub k.b,h.c.sub k.c⟩

/-- The sum of two smooth vector triples is smooth. -/
lemma Nice.add (h : Nice X) (k : Nice Y) : Nice (X+Y) :=
  ⟨h.a.add k.a,h.b.add k.b,h.c.add k.c⟩
/-- The difference of two smooth vector triples is smooth. -/
lemma Nice.sub (h : Nice X) (k : Nice Y) : Nice (X-Y) :=
  ⟨h.a.sub k.a,h.b.sub k.b,h.c.sub k.c⟩

/-- The derivative triple is additive on smooth vector triples: `jetD ι (X + Y) = jetD ι X + jetD ι
Y`. -/
lemma jetD_add (ι : Hom Plane P) (h : Nice X) (k : Nice Y) : jetD ι (X+Y) = jetD ι X + jetD ι Y :=
  Prod.ext (D_add _ h.a k.a) (Prod.ext (D_add _ h.b k.b) (D_add _ h.c k.c))

/-- The derivative triple of a difference of smooth vector triples: `jetD ι (X - Y) = jetD ι X -
jetD ι Y`. -/
lemma jetD_sub (ι : Hom Plane P) (h : Nice X) (k : Nice Y) : jetD ι (X-Y) = jetD ι X - jetD ι Y :=
  Prod.ext (D_sub _ h.a k.a) (Prod.ext (D_sub _ h.b k.b) (D_sub _ h.c k.c))

/-- Adding a smooth vector triple `Y` to a smooth displacement triple `X` changes the deformation
gradient triple by the derivatives of `Y`: `frames ι (X + Y) = frames ι X + jetD ι Y`. -/
lemma frames_add (ι : Hom Plane P) (h : Nice X) (k : Nice Y) :
    frames ι (X+Y) = frames ι X + jetD ι Y :=
  Prod.ext (frame_add _ h.a k.a) (Prod.ext (D_add _ h.b k.b) (D_add _ h.c k.c))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Adding a vector triple `Y` to `X` changes the net force by the acceleration slot of `Y`: `net θ
(X + Y) = net θ X + Y.2.2`. -/
lemma net_add (θ : Field P T) (X Y : Body P T) : net θ (X+Y) = net θ X + Y.2.2 := by
  simp only [net,Prod.snd_add];abel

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}

/-- An approximate solution of the material equations with its two defects (the trial of the
companion). `X = (X, X_t, X_tt)` is the displacement triple, `U = (U, U_t, U_tt)` a flux triple
measuring the area defect and `E` the momentum error, for the fixed material temperature `θ` on
`[0,T]`: all fields are `Γ`-periodic, `X` and `U` vanish at time `0`, `div U = 1 - det F` and `Fᵀ H
- E ∈ 𝒱^⊥` with `F = 1 + D X`, `H = X_tt - (0, θ)`. No smallness of `U`, `E` is included; see
`Errors`. -/
structure Trial (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (θ : Field P T)
    (X U : Body P T) (E : Vec P T) : Prop where
  /-- `X.2.1` and `X.2.2` are the first and second time derivatives of the displacement `X.1`. -/
  path : Motion ht X
  /-- `U.2.1` and `U.2.2` are the first and second time derivatives of the flux `U.1`. -/
  fluxPath : Motion ht U
  /-- The displacement vanishes at time `0` for every `p`. -/
  init : Vanishes X.1 (start ht)
  /-- The flux vanishes at time `0` for every `p`. -/
  fluxInit : Vanishes U.1 (start ht)
  /-- The temperature `θ` is invariant under translation by `Γ`. -/
  repeatT : Repeats Γ θ
  /-- The displacement triple is invariant under translation by `Γ`. -/
  repeatX : Cyclic Γ X
  /-- The flux triple is invariant under translation by `Γ`. -/
  repeatU : Cyclic Γ U
  /-- The momentum error is invariant under translation by `Γ`. -/
  repeatE : Periods Γ E
  /-- Area defect equation: `div U = 1 - det (1 + D X)`. -/
  area : div ι U.1 = 1 - Fiber.area ι X.1
  /-- Momentum defect: on every fiber and at every time, `Fᵀ H - E` is the `L²` representative of an
  element of `𝒱^⊥`, the orthogonal complement of the solenoidal fields `free`. -/
  mom : Located ι freeᗮ (pull ι θ X - E)

/-- Smallness of the two defects of a trial: the flux triple `U` and the momentum error `E` have the
common energy bound `e` at radius `r`. -/
structure Errors (ι : Hom Plane P) (r e : ℝ) (U : Body P T) (E : Vec P T) : Prop where
  /-- The flux `U` and its two time derivative slots have the energy bound `e` at radius `r`. -/
  flux : BodyEnergy ι r e U
  /-- Both components of the momentum error `E` have the energy bound `e` at radius `r`. -/
  mom : VectorBound ι r e E

/-- The exact material equations for the displacement triple `X` and the fixed temperature `θ` on
`[0,T]`: `X(0) = 0`, `det F = 1` (area preservation) and `Fᵀ H ∈ 𝒱^⊥` (the pulled back force is
orthogonal to the solenoidal fields on every fiber), with `F = 1 + D X`, `H = X_tt - (0, θ)`,
together with the time derivative relations and `Γ`-periodicity of `X` and `θ`. These are the
conditions of a `Trial` with flux and momentum error equal to zero. -/
structure Exact (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (θ : Field P T)
    (X : Body P T) : Prop where
  /-- `X.2.1` and `X.2.2` are the first and second time derivatives of the displacement `X.1`. -/
  path : Motion ht X
  /-- The displacement vanishes at time `0` for every `p`. -/
  init : Vanishes X.1 (start ht)
  /-- The temperature `θ` is invariant under translation by `Γ`. -/
  repeatT : Repeats Γ θ
  /-- The displacement triple is invariant under translation by `Γ`. -/
  repeatX : Cyclic Γ X
  /-- Area preservation: `det (1 + D X) = 1`. -/
  area : Fiber.area ι X.1 = 1
  /-- Momentum equation: on every fiber and at every time, `Fᵀ H` is the `L²` representative of an
  element of `𝒱^⊥`, the orthogonal complement of the solenoidal fields `free`. -/
  mom : Located ι freeᗮ (pull ι θ X)

/-- The hypotheses `Ready` of the projected Jacobi inverse for the coefficients of the displacement
triple `X`: `F = 1 + D X`, `F_t = D X_t`, `F_tt = D X_tt` and `C = D (X_tt - (0, θ))`, at radius
`r`, with time and size constant `K` and positive-order allowance `B`. -/
abbrev Prepared (ι : Hom Plane P) (r K B : ℝ) (θ : Field P T) (X : Body P T) :=
  Ready ι r K B (frame ι X.1) (D ι X.2.1) (D ι X.2.2) (D ι (net θ X))

/-- The forcing of the Newton step, `q = -E - 𝓛_{F,C} U`, where `𝓛` is the linearized momentum
operator `linear` with coefficients `F = frames ι X` and `C = D (net θ X)`. -/
def rhs (ι : Hom Plane P) (θ : Field P T) (X U : Body P T) (E : Vec P T) :=
  -E-linear (frames ι X) (D ι (net θ X)) U

/-- The linearized momentum operator at the trial `X` applied to the vector triple `W`: `𝓛_{F,C} W =
Fᵀ (F W)_tt - Cᵀ F W` with `F = frames ι X`, `C = D (net θ X)`. -/
def jacobiForce (ι : Hom Plane P) (θ : Field P T) (X W : Body P T) :=
  linear (frames ι X) (D ι (net θ X)) W

/-- The flux of the area defect after a correction, with its two time derivatives: the triple of
`(div U) W - 𝒥(Z)`, where `𝒥(Z) = (Z₁ ∂_y Z₂, -(Z₁ ∂_x Z₂))`. -/
def newFlux (ι : Hom Plane P) (U W Z : Body P T) := jetBy (jetDiv ι U) W - jetFlux ι Z

/-- The momentum error after a correction: `(D Z)ᵀ Z_tt`, quadratic in the displacement increment
`Z`. -/
def newError (ι : Hom Plane P) (Z : Body P T) := times (turn (D ι Z.1)) Z.2.2

/-- A repair of the trial `(X, U, E)`: a vector triple `W` (the companion's `w
= U + v`) and the displacement increment `Z = F W` with its time derivatives. `W` keeps the
divergence of `U`, vanishes at time `0`, and removes the momentum error to first order: `𝓛_{F,C} W +
E ∈ 𝒱^⊥`. No condition is imposed at the final time. -/
structure Repair (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (θ : Field P T)
    (X U : Body P T) (E : Vec P T) (W Z : Body P T) : Prop where
  /-- `Z` is `F W` with its two time derivatives by the Leibniz rule, `F = frames ι X`. -/
  change : Z = actOn (frames ι X) W
  /-- `W.2.1`, `W.2.2` are the first and second time derivatives of `W.1`. -/
  pathW : Motion ht W
  /-- `Z.2.1`, `Z.2.2` are the first and second time derivatives of `Z.1`. -/
  pathZ : Motion ht Z
  /-- `W` is invariant under translation by `Γ`. -/
  repeatW : Cyclic Γ W
  /-- `Z` is invariant under translation by `Γ`. -/
  repeatZ : Cyclic Γ Z
  /-- `W` vanishes at time `0` for every `p`. -/
  init : Vanishes W.1 (start ht)
  /-- `W` has the same divergence as the old flux: `div W = div U`. -/
  div : Fiber.div ι W.1 = Fiber.div ι U.1
  /-- On every fiber and at every time, `𝓛_{F,C} W + E` represents an element of `𝒱^⊥`. -/
  mom : Located ι freeᗮ (jacobiForce ι θ X W + E)

/-- The output of one linear solve at the trial `(X, U, E)` for two Dirichlet conditions in time: a
`Repair` for which `W` also vanishes at the final time `T` whenever the old flux does. -/
structure Correction (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (θ : Field P T)
    (X U : Body P T) (E : Vec P T) (W Z : Body P T) : Prop extends Repair ι Γ ht θ X U E W Z where
  /-- If the old flux `U` vanishes at the final time `T`, so does `W`. -/
  terminal : Vanishes U.1 (finish ht) → Vanishes W.1 (finish ht)

variable {E : Vec P T} {e M N : ℝ}

/-- The defect size `e` in `Errors ι r e U E` is nonnegative. -/
lemma Errors.nn (h : Errors ι r e U E) : 0 ≤ e := h.flux.nn
/-- The radius `r` in `Errors ι r e U E` is positive. -/
lemma Errors.rad (h : Errors ι r e U E) : 0 < r := h.flux.rad

/-- A defect bound `e` may be weakened to any `B ≥ e`. -/
lemma Errors.mono (h : Errors ι r e U E) (b : e≤B) : Errors ι r B U E :=
  ⟨h.flux.mono b,h.mom.mono b⟩

/-- Under `Prepared ι r K B θ X`, the deformation gradient triple `frames ι X` has the multiplier
bound `K/4` at radius `r`. -/
lemma Prepared.coeff (h : Prepared ι r K B θ X) : TensorSup ι r (K/4) (frames ι X) :=
  ⟨h.f.base,h.g.base,h.l.base⟩

/-- If the defects have the energy bound `e` and the coefficients are `Prepared` with constant `K`
at radius `r`, then the Newton forcing `rhs = -E - 𝓛 U` has the energy bound `(1 + 20 (K/4)²) e` at
radius `r`. -/
lemma Errors.rhs (h : Errors ι r e U E) (d : Prepared ι r K B θ X) :
    VectorBound ι r ((1+20*(K/4)^2)*e) (Fiber.rhs ι θ X U E) :=
  (h.mom.neg.sub (h.flux.linear d.coeff d.c.base)).mono (le_of_eq (by ring))

/-- For a trial, the Newton forcing `rhs = -E - 𝓛 U` is `Γ`-periodic. -/
lemma Trial.rhs (h : Trial ι Γ ht θ X U E) : Periods Γ (Fiber.rhs ι θ X U E) :=
  h.repeatE.neg.sub (h.repeatU.linear (h.repeatX.frames ι) ((h.repeatX.net h.repeatT).D ι))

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}

/-- The constant `P_w = 1 + 1184 K¹⁴ (1 + 20 (K/4)²)` bounding the energy norm of the corrected flux
`W = U + v` per unit defect; `factor K = 1184 K¹⁴` is the constant of the Jacobi inverse. -/
def wCost (K : ℝ) := 1+factor K*(1+20*(K/4)^2)
/-- The constant `P_Z = 8 (K/4) P_w` bounding the energy norm of the displacement increment `Z = F
W` per unit defect. -/
def zCost (K : ℝ) := 8*(K/4)*wCost K

/-- `wCost K ≥ 1` for every real `K`. -/
lemma wCost_one (K : ℝ) : 1 ≤ wCost K := by
  have := factor_nn K
  unfold wCost
  exact le_add_of_nonneg_right (by positivity)
/-- `zCost K ≥ 1` when `K ≥ 1`. -/
lemma zCost_one (h : 1 ≤ K) : 1 ≤ zCost K :=
  one_le_mul_of_one_le_of_one_le (by linarith) (wCost_one K)

/-- Under `Prepared`, the deformation gradient triple `frames ι X` consists of time derivatives on
`[0,T]`. -/
lemma Prepared.changes (d : Prepared ι r K B θ X) (ht : 0<T) :
    Changes ht (frames ι X) := ⟨d.fg,d.gl⟩

/-- The linear Newton step. For a trial `(X, U, E)` whose coefficients are `Prepared ι r K B θ X`
and whose defects have the energy bound `e` at radius `r`, there are vector triples `W`, `Z` forming
a `Correction` of the trial, with energy bounds `wCost K * e` for `W` and `zCost K * e` for `Z` at
the same radius `r`. In the proof the Jacobi inverse `Ready.inverse` applied to `-E - 𝓛 U` gives a
solenoidal `v` vanishing at both endpoints, and `W = U + v`, `Z = F W`. -/
theorem Trial.solve (h : Trial ι Γ ht θ X U E) (d : Prepared ι r K B θ X)
    (k : Errors ι r e U E) :
    ∃ W Z, Correction ι Γ ht θ X U E W Z ∧
      BodyEnergy ι r (wCost K*e) W ∧ BodyEnergy ι r (zCost K*e) Z := by
  have b := k.rhs d
  obtain ⟨v,w,a,j,l,m,n⟩ := d.inverse b
  obtain ⟨pv,pw,pa⟩ := d.periods (h.repeatX.a.frame ι) (h.repeatX.b.D ι) (h.repeatX.c.D ι)
    ((h.repeatX.net h.repeatT).D ι) h.rhs b j l m n
  let V : Body P T := (v,w,a)
  let W := U+V
  let Z := actOn (frames ι X) W
  have mv : Motion ht V := ⟨j.first,j.second⟩
  have mw : Motion ht W := h.fluxPath.add mv
  have pw' : Cyclic Γ W := h.repeatU.add ⟨pv,pw,pa⟩
  have bv : BodyEnergy ι r (factor K*((1+20*(K/4)^2)*e)) V := ⟨l,m,n⟩
  have bw : BodyEnergy ι r (wCost K*e) W :=
    (k.flux.add bv).mono (le_of_eq (by unfold wCost;ring))
  have bz : BodyEnergy ι r (zCost K*e) Z :=
    (bw.act d.coeff).mono (le_of_eq (by unfold zCost;ring))
  exact ⟨W,Z,⟨⟨rfl,mw,mw.act (d.changes ht),pw',pw'.act (h.repeatX.frames ι),
    h.fluxInit.add j.initial,div_solve ι k.flux.a.good l j.one,jac_solve j.pressure⟩,
    fun e => e.add j.terminal⟩,bw,bz⟩

/-- The displacement increment `Z` of a correction vanishes at time `0`. -/
lemma Repair.initial (d : Repair ι Γ ht θ X U E W Z) : Vanishes Z.1 (start ht) := by
  rw [d.change,actOn_first]
  exact d.init.times _

/-- If the old flux `U` vanishes at the final time `T`, so does the displacement increment `Z` of a
correction. -/
lemma Correction.endValue (d : Correction ι Γ ht θ X U E W Z) (e : Vanishes U.1 (finish ht)) :
    Vanishes Z.1 (finish ht) := by
  rw [d.change,actOn_first]
  exact (d.terminal e).times _

/-- If the old flux `U` vanishes at the final time `T`, so does the new flux `(div U) W - 𝒥(Z)`. -/
lemma Correction.endFlux (d : Correction ι Γ ht θ X U E W Z) (e : Vanishes U.1 (finish ht)) :
    Vanishes (newFlux ι U W Z).1 (finish ht) :=
  ((d.terminal e).byScalar _).sub ((d.endValue e).flux _)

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}

/-- The area equation after a correction: for a trial `(X, U, E)` with correction `W`, `Z` and
smooth `X`, `W`, the new flux satisfies `div ((div U) W - 𝒥(Z)) = 1 - det (1 + D (X + Z))`. This is
the Piola identity in the form `repair_area`. -/
lemma Repair.area (d : Repair ι Γ ht θ X U E W Z) (h : Trial ι Γ ht θ X U E)
    (a : Nice X) (b : Nice W) :
    Fiber.div ι (newFlux ι U W Z).1 = 1 - Fiber.area ι (X+Z).1 := by
  change Fiber.div ι (byScalar (Fiber.div ι U.1) W.1 - flux ι Z.1) = 1 - Fiber.area ι (X.1+Z.1)
  rw [← d.div,d.change,actOn_first]
  exact repair_area a.a b.a (d.div.trans h.area)

/-- The momentum relation after a correction: for a trial `(X, U, E)` with correction `W`, `Z`,
energy bounds for `X`, `θ` and `Z` at a common radius `r`, the new pulled back force minus the new
error, `Fᵀ H - (D Z)ᵀ Z_tt` formed with `X + Z`, lies in `𝒱^⊥` on every fiber
(`repair_momentum`). -/
lemma Repair.momentum (d : Repair ι Γ ht θ X U E W Z)
    (h : Trial ι Γ ht θ X U E) (a : BodyEnergy ι r A X)
    (b : Energy ι r B θ) (c : BodyEnergy ι r M Z) :
    Located ι freeᗮ (pull ι θ (X+Z) - newError ι Z) := by
  unfold pull newError
  rw [net_add]
  apply repair_momentum a.a.good (a.net b) c.a h.mom
  rw [d.change]
  exact d.mom

/-- A correction turns a trial into a trial: if `(X, U, E)` is a `Trial` with correction `W`, `Z`,
the triples `X`, `Z` and the temperature `θ` have energy bounds at a common radius `r`, and `U`, `W`
are smooth, then `(X + Z, newFlux ι U W Z, newError ι Z)` is a `Trial` for the same `θ` and `Γ`. -/
theorem Repair.update (d : Repair ι Γ ht θ X U E W Z)
    (h : Trial ι Γ ht θ X U E) (a : BodyEnergy ι r A X)
    (b : Energy ι r B θ) (c : Nice U) (l : Nice W) (j : BodyEnergy ι r M Z) :
    Trial ι Γ ht θ (X+Z) (newFlux ι U W Z) (newError ι Z) := by
  exact ⟨h.path.add d.pathZ,
    (d.pathW.byJet (h.fluxPath.div c ι)).sub (d.pathZ.flux j.nice ι),
    h.init.add d.initial,(d.init.byScalar _).sub (d.initial.flux _),
    h.repeatT,h.repeatX.add d.repeatZ,
    (d.repeatW.byJet (h.repeatU.div ι)).sub (d.repeatZ.flux ι),
    d.repeatZ.c.times (d.repeatZ.a.D ι).turn,
    d.area h a.nice l,d.momentum h a b j⟩

/-- The constant `8 d P_w + 4 d P_Z²`, with `d = dCost r s M`, `P_w = wCost K`, `P_Z = zCost K`,
such that both new defects are at most this constant times `e²` at radius `s < r`
(`Errors.update`). -/
def defectCost (r s K M : ℝ) :=
  8*dCost r s M*wCost K + 4*dCost r s M*(zCost K)^2

/-- `dCost r s M ≥ 0` for `0 < s < r` and `M ≥ 0`. -/
lemma dCost_nn (h : 0<s) (i : s<r) (k : 0≤M) : 0 ≤ dCost r s M := by
  have := h.trans i
  unfold dCost embedCost tax
  positivity

/-- `wCost K ≥ 0` for every real `K`. -/
lemma wCost_nn (K : ℝ) : 0 ≤ wCost K := zero_le_one.trans (wCost_one K)

/-- Quadratic bound for the new defects. If the old defects have the energy bound `e` at radius `r`,
and `W`, `Z` have the energy bounds `wCost K * e`, `zCost K * e` there, then for `0 < s < r` and
`‖ι‖ ≤ M` the new flux and momentum error have the energy bound `defectCost r s K M * e²` at radius
`s`. The one spatial derivative in each product is paid by the loss of radius. -/
lemma Errors.update (i : Errors ι r e U E) (a : BodyEnergy ι r (wCost K*e) W)
    (b : BodyEnergy ι r (zCost K*e) Z) (hs : 0<s) (l : s<r) (m : ‖ι‖ ≤ M) :
    Errors ι s (defectCost r s K M*e^2) (newFlux ι U W Z) (newError ι Z) := by
  have d := i.flux.der hs l m
  have j := b.der hs l m
  have g := b.shrink hs l.le
  constructor
  · exact (((a.shrink hs l.le).byJet d.div).sub (g.flux j)).mono
      (le_of_eq (by unfold defectCost;ring))
  · apply (g.c.times j.a.turn).mono
    have q := dCost_nn hs l ((norm_nonneg _).trans m)
    have u := wCost_nn K
    unfold defectCost
    apply le_trans (b:=(4*dCost r s M*(zCost K)^2)*e^2)
    · nlinarith [show 0 ≤ dCost r s M * (zCost K)^2*e^2 by positivity]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}

/-- Control of an increment `Z` (a vector triple) by a single constant `c` at radius `s` in the
three norms used by the iteration: energy, supremum, and supremum of one spatial derivative. -/
structure Gain (ι : Hom Plane P) (s c : ℝ) (Z : Body P T) : Prop where
  /-- `Z` and its two time derivative slots have the energy bound `c` at radius `s`. -/
  energy : BodyEnergy ι s c Z
  /-- `Z` and its two time derivative slots have the multiplier bound `c` at radius `s`. -/
  sup : BodySup ι s c Z
  /-- The spatial derivatives `D Z`, `D Z_t`, `D Z_tt` have the multiplier bound `c` at radius
  `s`. -/
  der : TensorSup ι s c (jetD ι Z)

/-- The total cost of one Newton step from radius `r` to radius `s`, per unit defect: `P_Z (1 +
embedCost r s M + dCost r s M) + defectCost r s K M` with `P_Z = zCost K`. It dominates the three
constants in the `Gain` of the increment and the constant of the new defects. -/
def fee (r s K M : ℝ) :=
  zCost K + embedCost r s M*zCost K + dCost r s M*zCost K + defectCost r s K M

/-- `embedCost r s M ≥ 0` for `0 < s < r` and `M ≥ 0`. -/
lemma embedCost_nn (h : 0<s) (i : s<r) (k : 0≤M) : 0 ≤ embedCost r s M := by
  have := h.trans i
  unfold embedCost tax
  positivity

/-- `defectCost r s K M ≥ 0` for `0 < s < r` and `M ≥ 0`. -/
lemma defectCost_nn (h : 0<s) (i : s<r) (k : 0≤M) :
    0 ≤ defectCost r s K M := by
  have u := dCost_nn h i k
  have v := wCost_nn K
  unfold defectCost
  positivity

/-- For `K ≥ 1`, `0 < s < r` and `M ≥ 0`, each of `zCost K`, `embedCost r s M * zCost K`, `dCost r s
M * zCost K` and `defectCost r s K M` is at most `fee r s K M`. -/
lemma fee_bounds (o : 1≤K) (h : 0<s) (i : s<r) (k : 0≤M) :
    zCost K ≤ fee r s K M ∧ embedCost r s M*zCost K ≤ fee r s K M ∧
    dCost r s M*zCost K ≤ fee r s K M ∧ defectCost r s K M ≤ fee r s K M := by
  have a := mul_nonneg (dCost_nn h i k) (zero_le_one.trans (zCost_one o))
  have b := mul_nonneg (embedCost_nn h i k) (zero_le_one.trans (zCost_one o))
  have c := defectCost_nn (K:=K) h i k
  have d := zCost_one o
  unfold fee
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The constant in a `Gain` is nonnegative. -/
lemma Gain.nn (h : Gain ι r A X) : 0 ≤ A := h.energy.nn

/-- The constant `A` of a `Gain` may be weakened to any `B ≥ A`. -/
lemma Gain.mono (h : Gain ι r A X) (e : A≤B) : Gain ι r B X :=
  ⟨h.energy.mono e,h.sup.mono e,h.der.mono e⟩

/-- A `Gain` at radius `r` holds at every radius `0 < s ≤ r` with the same constant. -/
lemma Gain.shrink (h : Gain ι r A X) (hs : 0<s) (e : s≤r) : Gain ι s A X :=
  ⟨h.energy.shrink hs e,h.sup.shrink hs e,h.der.shrink hs e⟩

/-- Gains `A` and `B` at the same radius for `X` and `Y` give the gain `A + B` for `X + Y`. -/
lemma Gain.add (h : Gain ι r A X) (k : Gain ι r B Y) : Gain ι r (A+B) (X+Y) := by
  refine ⟨h.energy.add k.energy,h.sup.add k.sup,?_⟩
  rw [jetD_add _ h.energy.nice k.energy.nice]
  exact h.der.add k.der

/-- The zero vector triple has `Gain` with constant `0` at every radius `r > 0`. -/
lemma Gain.zero (hr : 0<r) : Gain ι r 0 (0:Body P T) := by
  have d : jetD ι (0:Body P T) = 0 := by
    have h : Nice (0:Body P T) := (BodyEnergy.zero (ι:=ι) hr).nice
    have v := jetD_add ι h h
    rw [zero_add] at v
    exact (left_eq_add.mp v)
  refine ⟨BodyEnergy.zero hr,?_,?_⟩
  · have q : Uniform ι r 0 (0 : Vec P T) := ⟨Mult.zero hr,Mult.zero hr⟩
    exact ⟨q,q,q⟩
  · rw [d]
    have q : MatrixBound ι r 0 (0 : Mat P T) :=
      ⟨⟨Mult.zero hr,Mult.zero hr⟩,⟨Mult.zero hr,Mult.zero hr⟩⟩
    exact ⟨q,q,q⟩

/-- From the energy bound of the increment to its full `Gain`: if `K ≥ 1`, `Z` has the energy bound
`zCost K * e` at radius `r` with `e ≥ 0`, `0 < s < r` and `‖ι‖ ≤ M`, then `Z` has `Gain` with
constant `fee r s K M * e` at radius `s`. -/
lemma Gain.of_bound (o : 1 ≤ K) (b : BodyEnergy ι r (zCost K*e) Z)
    (he : 0≤e) (hs : 0<s) (i : s<r) (k : ‖ι‖ ≤ M) :
    Gain ι s (fee r s K M * e) Z := by
  obtain ⟨a,l,m,_⟩ := fee_bounds o hs i ((norm_nonneg _).trans k)
  have v := b.embed hs i k
  have w := b.der hs i k
  rw [← mul_assoc] at v w
  exact ⟨(b.shrink hs i.le).mono (mul_le_mul_of_nonneg_right a he),
    v.mono (mul_le_mul_of_nonneg_right l he),w.mono (mul_le_mul_of_nonneg_right m he)⟩

/-- One full Newton step with loss of radius. Let `(X,U,E)` be a `Trial` with coefficients
`Prepared ι r K B θ X`, energy bounds at radius `r` for `X` (bound `A`) and `θ` (bound `N`), and
defects `Errors ι r e U E`; let `0 < s < r` and `‖ι‖ ≤ M`. Then there are a correction `Z` and new
defects `V`, `F` such that `(X+Z,V,F)` is a `Trial`, `Z` has `Gain ι s (fee r s K M * e)` (linear
in the old defect), `V`, `F` have `Errors ι s (fee r s K M * e ^ 2)` (quadratic), and if `U`
vanishes at the final time then so do `V` and `Z`. -/
theorem Trial.advance (h : Trial ι Γ ht θ X U E) (d : Prepared ι r K B θ X)
    (u : BodyEnergy ι r A X) (v : Energy ι r N θ) (b : Errors ι r e U E)
    (hs : 0<s) (i : s<r) (k : ‖ι‖ ≤ M) :
    ∃ Z V F, Trial ι Γ ht θ (X+Z) V F ∧
      Gain ι s (fee r s K M*e) Z ∧ Errors ι s (fee r s K M*e^2) V F ∧
      (Vanishes U.1 (finish ht) → Vanishes V.1 (finish ht) ∧ Vanishes Z.1 (finish ht)) := by
  obtain ⟨W,Z,g,a,j⟩ := h.solve d b
  have l := (fee_bounds d.one hs i ((norm_nonneg _).trans k)).2.2.2
  exact ⟨Z,_,_,g.update h u v b.flux.nice a.nice j,
    Gain.of_bound d.one j b.nn hs i k,
    (b.update a j hs i k).mono (mul_le_mul_of_nonneg_right l (sq_nonneg _)),
    fun t => ⟨g.endFlux t,g.endValue t⟩⟩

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}

/-- The radii of the iteration: `radius r n = r/2 + (r/2) 2⁻ⁿ`, decreasing from `r` at `n = 0` to
the limit `r/2`. -/
def radius (r : ℝ) (n : ℕ) := r/2+(r/2)*(1/2)^n
/-- The constant `1024/r` such that the derivative cost `tax u v` across a quarter of the `n`-th gap
of radii below `r` is at most `taxMax r * 4ⁿ` (`tax_le`). -/
def taxMax (r : ℝ) := 1024/r
/-- The constant `2 (1 + (M taxMax r)²)` bounding the embedding cost `embedCost` across half of the
`n`-th gap by `embMax r M * 16ⁿ` (`emb_le`). -/
def embMax (r M : ℝ) := 2*(1+M*taxMax r*(M*taxMax r))
/-- The constant `M taxMax r * embMax r M` bounding the derivative cost `dCost` of the `n`-th step
by `derMax r M * 64ⁿ` (`der_step`). -/
def derMax (r M : ℝ) := M*taxMax r * embMax r M
/-- The step-independent part of the cost of the `n`-th Newton step: the expression `fee` with
`embedCost`, `dCost` replaced by `embMax r M`, `derMax r M`, so that `fee (radius r n) (radius r
(n+1)) K M ≤ budget r K M * 64ⁿ` (`fee_step`). -/
def budget (r K M : ℝ) :=
  zCost K + embMax r M*zCost K + derMax r M*zCost K +
    (8*derMax r M*wCost K + 4*derMax r M*(zCost K)^2)

variable {n : ℕ}
/-- The iteration starts at the full radius: `radius r 0 = r`. -/
lemma radius_zero (r : ℝ) : radius r 0 = r := by unfold radius;ring
/-- For `r > 0` every `radius r n` is positive. -/
lemma radius_pos (hr : 0<r) (n : ℕ) : 0 < radius r n := by unfold radius;positivity
/-- For `r > 0`, `radius r n ≤ r`. -/
lemma radius_le (hr : 0<r) (n : ℕ) : radius r n ≤ r := by
  have g := pow_le_one₀ (a:=(1/2:ℝ)) (by norm_num) (by norm_num) (n:=n)
  unfold radius
  nlinarith
/-- For `r > 0`, `r/2 ≤ radius r n`: the radii stay above half of the initial one. -/
lemma radius_half (hr : 0<r) (n : ℕ) : r/2 ≤ radius r n :=
  le_add_of_nonneg_right (by positivity)
/-- The gap between consecutive radii: `radius r n - radius r (n+1) = (r/4) 2⁻ⁿ`. -/
lemma radius_gap (r : ℝ) (n : ℕ) : radius r n - radius r (n+1) = r/4*(1/2)^n := by
  unfold radius
  ring
/-- For `r > 0` the radii are strictly decreasing: `radius r (n+1) < radius r n`. -/
lemma radius_decreases (hr : 0<r) (n : ℕ) : radius r (n+1) < radius r n :=
  sub_pos.mp (by rw [radius_gap];positivity)

/-- `taxMax r > 0` for `r > 0`. -/
lemma taxMax_pos (hr : 0<r) : 0 < taxMax r := by unfold taxMax;positivity
/-- `embMax r M > 0` for `r > 0` and `M ≥ 0`. -/
lemma embMax_pos (hr : 0<r) (hm : 0≤M) : 0 < embMax r M := by
  have := taxMax_pos hr
  unfold embMax
  positivity
/-- `derMax r M ≥ 0` for `r > 0` and `M ≥ 0`. -/
lemma derMax_nn (hr : 0<r) (hm : 0≤M) : 0 ≤ derMax r M := by
  have := taxMax_pos hr
  have := embMax_pos hr hm
  unfold derMax
  positivity

/-- `budget r K M ≥ 1` for `r > 0`, `K ≥ 1` and `M ≥ 0`. -/
lemma budget_one (hr : 0<r) (o : 1≤K) (hm : 0≤M) : 1 ≤ budget r K M := by
  have d := derMax_nn hr hm
  have g := embMax_pos hr hm
  have j := wCost_nn K
  have q := zCost_one o
  have e := zero_le_one.trans q
  unfold budget
  exact q.trans (((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity)))

/-- If `r > 0`, `u ≤ r` and `u - v` is at least a quarter of the `n`-th gap `radius r n - radius r
(n+1)`, then the derivative cost `tax u v = 4u/(u-v)²` is at most `taxMax r * 4ⁿ`. -/
lemma tax_le {u v : ℝ} (hr : 0<r) (ku : u ≤ r)
    (kg : (radius r n-radius r (n+1))/4 ≤ u-v) :
    tax u v ≤ taxMax r * 4^n := by
  rw [radius_gap] at kg
  have y : 0 < r/4*(1/2:ℝ)^n/4 := by positivity
  have z := y.trans_le kg
  have w : 4*r = taxMax r * 4^n * (r/4*(1/2:ℝ)^n/4)^2 := by
    unfold taxMax
    have a : (4:ℝ)^n*((1/2:ℝ)^n)^2=1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
      norm_num
    calc
      _ = 4*r*(4^n*((1/2:ℝ)^n)^2) := by rw [a,mul_one]
      _ = _ := by field_simp;ring
  unfold tax
  rw [div_le_iff₀ (by positivity)]
  calc
    4*u ≤ 4*r := by linarith
    _ = _ := w
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y.le kg _)
      (by have := taxMax_pos hr;positivity)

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}

/-- If `r > 0`, `M ≥ 0`, `0 < v < u ≤ r` and `u - v` is at least half of the `n`-th gap `radius r n
- radius r (n+1)`, then `embedCost u v M ≤ embMax r M * 16ⁿ`. -/
lemma emb_le {u v : ℝ} {n : ℕ} (hr : 0<r) (hm : 0≤M) (hv : 0<v) (e : v<u) (ku : u ≤ r)
    (kg : (radius r n-radius r (n+1))/2 ≤ u-v) :
    embedCost u v M ≤ embMax r M * 16^n := by
  have l := tax_le (n:=n) (u:=(v+u)/2) (v:=v) hr (by linarith) (by linarith)
  have j := tax_le (n:=n) (u:=u) (v:=(v+u)/2) hr ku (by linarith)
  have hp := hv.trans e
  have ht := taxMax_pos hr
  have b : 0 ≤ tax u ((v+u)/2) := by unfold tax;positivity
  have q := one_le_pow₀ (by norm_num : (1:ℝ)≤16) (n:=n)
  unfold embedCost embMax
  calc
    _ ≤ 2*(16^n+M*(taxMax r*4^n)*(M*(taxMax r*4^n))) := by gcongr
    _ = _ := by rw [show (16:ℝ) = 4*4 by norm_num,mul_pow];ring

/-- For `r > 0` and `M ≥ 0`, the embedding cost of the `n`-th step satisfies `embedCost (radius r n)
(radius r (n+1)) M ≤ embMax r M * 64ⁿ`. -/
lemma emb_step (hr : 0<r) (hm : 0≤M) (n : ℕ) :
    embedCost (radius r n) (radius r (n+1)) M ≤ embMax r M * 64^n := by
  have e := radius_decreases hr n
  apply (emb_le (n:=n) hr hm (radius_pos hr _) e (radius_le hr _) (by linarith)).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (embMax_pos hr hm).le

/-- For `r > 0` and `M ≥ 0`, the derivative cost of the `n`-th step satisfies `dCost (radius r n)
(radius r (n+1)) M ≤ derMax r M * 64ⁿ`. -/
lemma der_step (hr : 0<r) (hm : 0≤M) (n : ℕ) :
    dCost (radius r n) (radius r (n+1)) M ≤ derMax r M * 64^n := by
  let v := (radius r (n+1)+radius r n)/2
  have e := radius_decreases hr n
  have i := radius_le hr n
  have y := radius_pos hr (n+1)
  have a : 0<v := by unfold v;linarith
  have b : v<radius r n := by unfold v;linarith
  have j := emb_le (n:=n) hr hm a b i (by unfold v;linarith)
  have k := tax_le (n:=n) (v:=radius r (n+1)) (u:=v) hr (by linarith) (by unfold v;linarith)
  have hn := embedCost_nn a b hm
  have ht := taxMax_pos hr
  calc
    _ = M*tax v (radius r (n+1))*embedCost (radius r n) v M := rfl
    _ ≤ M*(taxMax r*4^n)*(embMax r M*16^n) := by gcongr
    _ = _ := by unfold derMax;rw [show (64:ℝ)=4*16 by norm_num,mul_pow];ring

/-- Geometric growth of the cost of the Newton steps: for `r > 0`, `K ≥ 1` and `M ≥ 0`, `fee (radius
r n) (radius r (n+1)) K M ≤ budget r K M * 64ⁿ`. The factor `64ⁿ` is absorbed by the defect decay
`128⁻ⁿ` in `fee_payment`. -/
theorem fee_step (hr : 0<r) (o : 1≤K) (hm : 0≤M) (n : ℕ) :
    fee (radius r n) (radius r (n+1)) K M ≤ budget r K M * 64^n := by
  have d := der_step hr hm n
  have b := emb_step hr hm n
  have j := wCost_nn K
  have k := zero_le_one.trans (zCost_one o)
  have t : zCost K ≤ zCost K*64^n :=
    le_mul_of_one_le_right k (one_le_pow₀ (by norm_num))
  unfold fee defectCost budget
  calc
    _ ≤ zCost K*64^n + embMax r M*64^n*zCost K + derMax r M*64^n*zCost K +
        (8*(derMax r M*64^n)*wCost K + 4*(derMax r M*64^n)*(zCost K)^2) := by gcongr
    _ = _ := by ring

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}

section
variable {α β : Quad ℝ} {u v : Plane}

/-- The Euclidean square `sq v = v₁² + v₂²` of a plane vector is nonnegative. -/
lemma sq_nonnegative (v : Plane) : 0 ≤ sq v := by
  unfold sq pair
  nlinarith [sq_nonneg v.1,sq_nonneg v.2]

/-- The first coordinate of a plane vector is at most its norm in absolute value. The norm on `Plane
= ℝ × ℝ` is the supremum norm. This is Mathlib's `norm_fst_le` specialized to `ℝ × ℝ`. -/
lemma abs_fst (v : Plane) : |v.1| ≤ ‖v‖ := le_max_left _ _
/-- The second coordinate of a plane vector is at most its (supremum) norm in absolute value.
This is Mathlib's `norm_snd_le` specialized to `ℝ × ℝ`. -/
lemma abs_snd (v : Plane) : |v.2| ≤ ‖v‖ := le_max_right _ _

/-- The square of the supremum norm of a plane vector is at most its Euclidean square: `‖v‖² ≤ v₁² +
v₂²`. -/
lemma plane_norm_sq (v : Plane) : ‖v‖^2 ≤ sq v := by
  simp only [Prod.norm_def,Real.norm_eq_abs,sq,pair]
  rcases le_total |v.1| |v.2| with h|h
  · rw [max_eq_right h,sq_abs];nlinarith
  · rw [max_eq_left h,sq_abs];nlinarith

/-- The Euclidean inner product of plane vectors in terms of supremum norms: `|u · v| ≤ 2 ‖u‖
‖v‖`. -/
lemma pair_le (u v : Plane) : |pair u v| ≤ 2*‖u‖*‖v‖ := by
  unfold pair
  calc
    _ ≤ |u.1*v.1| + |u.2*v.2| := abs_add_le _ _
    _ ≤ ‖u‖*‖v‖ + ‖u‖*‖v‖ := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (abs_fst _) (abs_fst _) (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul (abs_snd _) (abs_snd _) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- A real 2×2 matrix `α` (a pair of rows, with the supremum norm of its four entries) satisfies `‖α
v‖ ≤ 2 ‖α‖ ‖v‖` in supremum norms. -/
lemma times_le (α : Quad ℝ) (v : Plane) : ‖times α v‖ ≤ 2*‖α‖*‖v‖ := by
  have a : ‖α.1‖ ≤ ‖α‖ := le_max_left _ _
  have b : ‖α.2‖ ≤ ‖α‖ := le_max_right _ _
  change max |pair α.1 v| |pair α.2 v| ≤ _
  exact max_le ((pair_le _ _).trans (by gcongr)) ((pair_le _ _).trans (by gcongr))

/-- If the entries of the real matrices `α`, `β` are at most `A`, `B` in absolute value, then `|(α
v) · (β v)| ≤ 8 A B |v|²` for every plane vector `v`, with `|v|² = sq v` the Euclidean square. -/
lemma form_le (a : ‖α‖ ≤ A) (b : ‖β‖ ≤ B) (v : Plane) :
    |pair (times α v) (times β v)| ≤ 8*A*B*sq v := by
  have p := (norm_nonneg _).trans a
  have q := (norm_nonneg _).trans b
  apply (pair_le _ _).trans
  calc
    _ ≤ 2*(2*A*‖v‖)*(2*B*‖v‖) := by
      gcongr
      · exact (times_le _ _).trans (by gcongr)
      · exact (times_le _ _).trans (by gcongr)
    _ = 8*A*B*‖v‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (plane_norm_sq v) (by positivity)

/-- Stability of the bilinear form `(α v) · (β v)` under entrywise perturbation: if `‖α‖ ≤ K`, `‖β'‖
≤ K`, `‖α' - α‖ ≤ e` and `‖β' - β‖ ≤ e` in the supremum norm of entries, then `(α v) · (β v) - (α'
v) · (β' v) ≤ 16 e K |v|²`. -/
lemma form_gap {α' β' : Quad ℝ} (a : ‖α‖ ≤ K) (b : ‖β'‖ ≤ K)
    (h : ‖α'-α‖ ≤ e) (k : ‖β'-β‖ ≤ e) (v : Plane) :
    pair (times α v) (times β v) - pair (times α' v) (times β' v) ≤ 16*e*K*sq v := by
  have i := neg_le_abs _ |>.trans (form_le h b v)
  have j := neg_le_abs _ |>.trans (form_le a k v)
  rw [sub_times] at i j
  simp only [pair,Prod.fst_sub,Prod.snd_sub] at i j ⊢
  linarith

end

/-- A field with the multiplier bound `A` satisfies `|f p t| ≤ A` at every `p` and every time
`t`. -/
lemma Mult.eval (a : Mult ι r A f) (p : P) (t : Time T) : ‖f p t‖ ≤ A :=
  ((f p).norm_coe_le_norm _).trans (a.sup.value p)
/-- A matrix field with the multiplier bound `A` has all four entries at most `A` in absolute value
at every `p` and every time `t`. -/
lemma MatrixBound.entries (a : MatrixBound ι r A F) (p : P) (t : Time T) :
    ‖Fiber.entries F p t‖ ≤ A :=
  MatrixView.quad_bound _ (a.x.x.eval p t) (a.x.y.eval p t)
    (a.y.x.eval p t) (a.y.y.eval p t)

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}

/-- The admissible entrywise perturbation `m_K = 1/(768000 K¹⁵)` of the coefficient matrices under
which the hypotheses of the Jacobi inverse survive; chosen so that `6000 K¹⁵ · 64 · 2 m_K = 1`. -/
def margin (K : ℝ) := 1/(768000*K^15)
/-- `margin K > 0` for `K ≥ 1`. -/
lemma margin_pos (o : 1≤K) : 0 < margin K := by
  have := zero_lt_one.trans_le o
  unfold margin
  positivity
/-- `margin K ≤ K/8` for `K ≥ 1`. -/
lemma margin_small (o : 1≤K) : margin K ≤ K/8 := by
  have a := one_le_pow₀ o (n:=15)
  have p := zero_lt_one.trans_le o
  unfold margin
  rw [div_le_iff₀ (by positivity)]
  nlinarith
/-- `16 margin K * K⁵ ≤ 1` for `K ≥ 1`. -/
lemma margin_bound (o : 1≤K) : 16*margin K*K^5 ≤ 1 := by
  have p := zero_lt_one.trans_le o
  unfold margin
  have b := one_le_pow₀ o (n:=10)
  field_simp
  linarith
/-- For `K ≥ 1`, `6000 K¹⁵ (64 (margin K + margin K)) ≤ 1` (with equality): the smallness condition
`Ready.small` for the allowance `B = 2 margin K`. -/
lemma margin_exact (o : 1≤K) : 6000*K^15*(64*(margin K+margin K)) ≤ 1 := by
  have p := zero_lt_one.trans_le o
  unfold margin
  apply le_of_eq
  field_simp
  ring

/-- If `K ≥ 1`, `0 ≤ v`, `0 ≤ t ≤ K` and `u ≤ 16 margin K * K * v`, then `K² t² u ≤ v`: a
perturbation of relative size `16 K margin K` is absorbed even after multiplication by `K² t²`. -/
lemma absorb_gap {u v : ℝ} (o : 1≤K) (a : u ≤ 16*margin K*K*v)
    (b : 0≤v) {t : ℝ} (t0 : 0≤t) (tk : t≤K) : K^2*t^2*u ≤ v := by
  have hp := zero_lt_one.trans_le o
  have md := margin_pos o
  calc
    _ ≤ K^2*t^2*(16*margin K*K*v) := mul_le_mul_of_nonneg_left a (by positivity)
    _ ≤ K^2*K^2*(16*margin K*K*v) := by gcongr
    _ = 16*margin K*K^5*v := by ring
    _ ≤ _ := mul_le_of_le_one_left b (margin_bound o)

/-- The pointwise lower bound for a real 2×2 matrix `α`: `|v|² ≤ K² |α v|²` for all plane vectors
`v` (Euclidean squares). -/
def lowerAt (K : ℝ) (α : Quad ℝ) := ∀ v, sq v ≤ K^2*sq (times α v)
/-- The pointwise pressure condition for real 2×2 matrices `α`, `β` and time scale `T`: `-|α v|² ≤
T² (α v) · (β v)` for all plane vectors `v`. -/
def upperAt (T : ℝ) (α β : Quad ℝ) := ∀ v,
    -sq (times α v) ≤ T^2*pair (times α v) (times β v)

/-- The pressure condition with a factor two in reserve: `-|α v|² ≤ 2 T² (α v) · (β v)` for all
plane vectors `v`. It is required of the base trial so that `upperAt` survives perturbation. -/
def cushion (T : ℝ) (α β : Quad ℝ) := ∀ v,
    -sq (times α v) ≤ 2*T^2*pair (times α v) (times β v)

/-- Pointwise stability of the conditions of the Jacobi inverse. Let `K ≥ 1` and `0 < T ≤ K`. If `α`
satisfies the lower bound with `K/2` and `α`, `β` the pressure condition with reserve (`cushion`),
the entries of `α`, `α'`, `β'` are at most `K`, and `α'`, `β'` differ from `α`, `β` by at most
`margin K` entrywise, then `α'` satisfies the lower bound with `K` and `α'`, `β'` the pressure
condition `upperAt T`. -/
lemma point_margin {α α' β β' : Quad ℝ} (o : 1≤K) (t : 0<T) (i : T≤K)
    (l : lowerAt (K/2) α) (c : cushion T α β)
    (a : ‖α‖ ≤ K) (a' : ‖α'‖ ≤ K) (b' : ‖β'‖ ≤ K)
    (h : ‖α'-α‖ ≤ margin K) (k : ‖β'-β‖ ≤ margin K) :
    lowerAt K α' ∧ upperAt T α' β' := by
  have m (v : Plane) : K^2*(sq (times α v)-sq (times α' v)) ≤ sq v := by
    have g := absorb_gap o (form_gap a a' h h v) (sq_nonnegative v) zero_le_one o
    simpa only [one_pow,mul_one,sq] using g
  constructor
  · intro v
    linarith only [m v,l v,sq_nonnegative v]
  · intro v
    have g := absorb_gap o (form_gap a b' h k v) (sq_nonnegative v) t.le i
    have q := mul_le_mul_of_nonneg_left (c v) (sq_nonneg K)
    have p := zero_lt_one.trans_le o
    apply le_of_mul_le_mul_left _ (by positivity : 0<K^2)
    linarith only [g,q,l v,m v]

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}

/-- The conditions on a starting displacement triple `X` and temperature `θ`, at radius `r` with
constant `K`, that keep the Jacobi inverse available for all perturbations of size `margin K`: the
hypotheses of `Ready` with half of the coefficient bound and with stronger pointwise inequalities.
Here `F = 1 + D X` and `C = D (X_tt - (0, θ))`. -/
structure Base (ι : Hom Plane P) (r K : ℝ) (θ : Field P T) (X : Body P T) : Prop where
  /-- The time horizon is positive: `0 < T`. -/
  time : 0<T
  /-- `K ≥ 1`. -/
  one : 1≤K
  /-- The time horizon is at most `K`: `T ≤ K`. -/
  span : T≤K
  /-- `1 ≤ K T`, that is `T⁻¹ ≤ K`. -/
  inv : 1≤K*T
  /-- The matrices `F`, `D X_t`, `D X_tt` have the multiplier bound `K/8` at radius `r`. -/
  frame : TensorSup ι r (K/8) (frames ι X)
  /-- The matrix `C = D (X_tt - (0, θ))` has the multiplier bound `K/8` at radius `r`. -/
  c : MatrixBound ι r (K/8) (D ι (net θ X))
  /-- At every `p` and time `t`, `|v|² ≤ (K/2)² |F v|²` for all plane vectors `v`. -/
  lower : ∀ p t, lowerAt (K/2) (entries (Fiber.frame ι X.1) p t)
  /-- At every `p` and time `t`, `-|F v|² ≤ 2 T² (F v) · (C v)` for all plane vectors `v`. -/
  pressure : ∀ p t, cushion T (entries (Fiber.frame ι X.1) p t) (entries (D ι (net θ X)) p t)

/-- The radius `r_* = r margin K / K` at which the iteration starts. Shrinking from `r` to `r_*`
makes the positive-order Gevrey sums of coefficients bounded by `K/8` at most `margin K`. -/
def entryRadius (r K : ℝ) := r * margin K / K

/-- `entryRadius r K > 0` for `r > 0` and `K ≥ 1`. -/
lemma entryRadius_pos (hr : 0<r) (o : 1≤K) : 0<entryRadius r K := by
  have := margin_pos o
  have := zero_lt_one.trans_le o
  unfold entryRadius
  positivity

/-- `entryRadius r K ≤ r` for `r > 0` and `K ≥ 1`. -/
lemma entryRadius_le (hr : 0<r) (o : 1≤K) : entryRadius r K ≤ r := by
  have p := zero_lt_one.trans_le o
  unfold entryRadius
  rw [div_le_iff₀ p]
  exact mul_le_mul_of_nonneg_left (by linarith [margin_small o]) hr.le

/-- If the matrix field `F` has the multiplier bound `K/8` at radius `r`, `G` has the multiplier
bound `margin K` at a radius `0 < s ≤ entryRadius r K`, and `K ≥ 1`, then every entry of `F + G` has
the multiplier bound `K/4` and positive-order bound `2 margin K` at radius `s` (`Allows`), as
required by `Ready`. -/
lemma MatrixBound.prepare (a : MatrixBound ι r (K/8) F) (b : MatrixBound ι s (margin K) G)
    (o : 1≤K) (hs : 0<s) (i : s ≤ entryRadius r K) :
    Allows ι s (K/4) (margin K+margin K) (F+G) := by
  have hr := a.x.x.sup.rad
  have e := i.trans (entryRadius_le hr o)
  have p := zero_lt_one.trans_le o
  have m : s/r*(K/8) ≤ margin K := by
    rw [entryRadius,le_div_iff₀ p] at i
    have y := margin_pos o
    field_simp
    nlinarith
  exact (((a.shrink hs e).add b).mono (by linarith [margin_small o])).allow
    (((a.high.shrink hs e).mono m).add b.high)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Pointwise evaluation of matrix fields is additive: the entries of `F + G` at `(p, t)` are the
sums of the entries of `F` and `G`. -/
lemma entries_add (F G : Mat P T) (p : P) (t : Time T) :
    entries (F+G) p t = entries F p t + entries G p t := rfl

/-- The radius `r` in `Base ι r K θ X` is positive. -/
lemma Base.rad (a : Base ι r K θ X) : 0<r := a.c.x.x.sup.rad

/-- The Jacobi inverse remains available after a perturbation. If `X`, `θ` satisfy `Base` at radius
`r` with constant `K`, `X` and `θ` are smooth, `Z` has `Gain` with constant `margin K` at a radius
`s ≤ entryRadius r K`, and `X + Z` consists of time derivatives, then the coefficients of `X + Z`
are `Prepared` at radius `s` with the same `K` and allowance `2 margin K`. -/
lemma Base.prepare (h : Base ι r K θ X) (i : s ≤ entryRadius r K)
    (x : Nice X) (d : Reg θ) (l : Gain ι s (margin K) Z) (a : Motion ht (X+Z)) :
    Prepared ι s K (margin K+margin K) θ (X+Z) := by
  have hs := l.energy.rad
  have z := l.energy.nice
  have q : Good (net θ X) := x.c.sub ⟨contDiff_const,d⟩
  have m : D ι (net θ (X+Z)) = D ι (net θ X) + D ι Z.2.2 := by
    rw [net_add,D_add ι q z.c]
  have f := h.frame.a.prepare l.der.a h.one hs i
  have g := h.frame.b.prepare l.der.b h.one hs i
  have u := h.frame.c.prepare l.der.c h.one hs i
  have c := h.c.prepare l.der.c h.one hs i
  have eq := frames_add ι x z
  have eqf : Fiber.frame ι (X+Z).1 = Fiber.frame ι X.1 + D ι Z.1 := congrArg Prod.fst eq
  have eqg : D ι (X+Z).2.1 = D ι X.2.1 + D ι Z.2.1 := congrArg (fun v => v.2.1) eq
  have eql : D ι (X+Z).2.2 = D ι X.2.2 + D ι Z.2.2 := congrArg (fun v => v.2.2) eq
  have o := h.one
  have k (p : P) (t : Time T) :=
    point_margin h.one h.time h.span (h.lower p t) (h.pressure p t)
      ((h.frame.a.entries p t).trans (by linarith))
      ((f.base.entries p t).trans (by linarith)) ((c.base.entries p t).trans (by linarith))
      (by simp only [entries_add,frames,add_sub_cancel_left];exact l.der.a.entries p t)
      (by rw [entries_add,add_sub_cancel_left];exact l.der.c.entries p t)
  have t := a.frames (x.add z) ι
  refine ⟨h.time,h.one,h.span,h.inv,margin_exact h.one,?_,?_,?_,?_,t.pos,t.vel,?_,?_⟩
  · rw [eqf];exact f
  · rw [eqg];exact g
  · rw [eql];exact u
  · rw [m];exact c
  · rw [eqf];exact fun p t => (k p t).1
  · rw [eqf,m];exact fun p t => (k p t).2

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
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}

/-- The size of the first increment and the scale of all later ones: `budget (entryRadius r K) K M *
e`, for a starting defect bound `e`. -/
def charge (r K M e : ℝ) := budget (entryRadius r K) K M * e
/-- The partial sum `2 q (1 - 2⁻ⁿ) = q (1 + 1/2 + ⋯ + 2⁻⁽ⁿ⁻¹⁾)`, bounding the accumulated correction
after `n` steps when the `k`-th increment is at most `q 2⁻ᵏ`. -/
def spent (q : ℝ) (n : ℕ) := 2*q*(1-(1/2)^n)
/-- The defect bound after `n` Newton steps: `e 128⁻ⁿ`. -/
def remainder (e : ℝ) (n : ℕ) := e*(1/128)^n
/-- The radius after `n` Newton steps: `radius (entryRadius r K) n`, decreasing from `entryRadius r
K` to half of it. -/
def sliceR (r K : ℝ) (n : ℕ) := radius (entryRadius r K) n

/-- `remainder e n ≥ 0` when `e ≥ 0`. -/
lemma remainder_pos (h : 0≤e) (n : ℕ) : 0≤remainder e n := by unfold remainder;positivity
/-- `spent A n ≤ 2 A` when `A ≥ 0`. -/
lemma spent_le (h : 0≤A) (n : ℕ) : spent A n ≤ 2*A := by
  unfold spent
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
/-- The recursion of the partial sums: `spent A n + A 2⁻ⁿ = spent A (n+1)`. -/
lemma spent_next (A : ℝ) (n : ℕ) :
    spent A n + A*(1/2)^n = spent A (n+1) := by unfold spent;ring

/-- `sliceR r K n > 0` for `r > 0` and `K ≥ 1`. -/
lemma sliceR_pos (hr : 0<r) (o : 1≤K) (n : ℕ) : 0 < sliceR r K n :=
  radius_pos (entryRadius_pos hr o) _
/-- `sliceR r K n ≤ r` for `r > 0` and `K ≥ 1`. -/
lemma sliceR_le (hr : 0<r) (o : 1≤K) (n : ℕ) : sliceR r K n ≤ r :=
  (radius_le (entryRadius_pos hr o) n).trans (entryRadius_le hr o)

/-- The `n`-th increment: for `r > 0`, `K ≥ 1`, `M ≥ 0`, `e ≥ 0`, the cost of the `n`-th step times
the current defect bound is `fee (sliceR r K n) (sliceR r K (n+1)) K M * remainder e n ≤ charge r K
M e * 2⁻ⁿ`. -/
lemma fee_payment (hr : 0<r) (o : 1≤K) (hm : 0≤M) (he : 0≤e) (n : ℕ) :
    fee (sliceR r K n) (sliceR r K (n+1)) K M * remainder e n ≤ charge r K M e * (1/2)^n := by
  apply (mul_le_mul_of_nonneg_right (fee_step (entryRadius_pos hr o) o hm n)
    (remainder_pos he n)).trans
  unfold charge remainder
  apply le_of_eq
  rw [mul_mul_mul_comm,← mul_pow]
  norm_num

/-- The defect recursion: for `r > 0`, `K ≥ 1`, `M ≥ 0`, `e ≥ 0`, if `charge r K M e ≤ 1/128` then
`fee (sliceR r K n) (sliceR r K (n+1)) K M * (remainder e n)² ≤ remainder e (n+1)`. -/
lemma fee_next (hr : 0<r) (o : 1≤K) (hm : 0≤M) (he : 0≤e)
    (small : charge r K M e ≤ 1/128) (n : ℕ) :
    fee (sliceR r K n) (sliceR r K (n+1)) K M * (remainder e n)^2 ≤ remainder e (n+1) := by
  have v := fee_payment hr o hm he n
  have g : charge r K M e * (1/2)^n ≤ 1/128 :=
    (mul_le_mul_of_nonneg_right small (by positivity)).trans
      (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
  rw [pow_two,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (v.trans g) (remainder_pos he n)).trans
  exact le_of_eq (by unfold remainder;ring)

/-- The hypotheses of the infinite Newton correction: a trial `(X, U, E)` for `θ` on `[0,T]` with
the stable coefficient conditions `Base` at radius `r`, defects of size `e`, energy bounds for `X`
and `θ`, `‖ι‖ ≤ M`, and two smallness conditions on `charge r K M e`. -/
structure Initial (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (r K M e : ℝ)
    (θ : Field P T) (X U : Body P T) (E : Vec P T) : Prop where
  /-- The coefficient conditions `Base` hold for `X`, `θ` at radius `r` with constant `K`. -/
  base : Base ι r K θ X
  /-- `(X, U, E)` is a trial for `θ`, periodic under `Γ`. -/
  trial : Trial ι Γ ht θ X U E
  /-- Both defects have the energy bound `e` at radius `r`. -/
  errors : Errors ι r e U E
  /-- The displacement triple `X` has some energy bound at radius `r`. -/
  energy : ∃ A, BodyEnergy ι r A X
  /-- The temperature `θ` has some energy bound at radius `r`. -/
  heat : ∃ N, Energy ι r N θ
  /-- `M` bounds the operator norm of the embedding `ι`. -/
  size : ‖ι‖ ≤ M
  /-- Smallness giving the defect decay `128⁻ⁿ`: `charge r K M e ≤ 1/128`. -/
  small : charge r K M e ≤ 1/128
  /-- The total correction stays within the margin: `2 charge r K M e ≤ margin K`. -/
  limit : 2*charge r K M e ≤ margin K

/-- Under `Initial`, `charge r K M e ≥ 0`. -/
lemma Initial.nonneg (a : Initial ι Γ ht r K M e θ X U E) : 0≤charge r K M e :=
  mul_nonneg (zero_le_one.trans (budget_one (entryRadius_pos a.base.rad a.base.one) a.base.one
    ((norm_nonneg _).trans a.size))) a.errors.nn

/-- The state after `n` Newton steps from an initial trial `(X, U, ·)`: the accumulated correction,
the current defects, and their bounds at the radius `sliceR r K n`. This is data, not a
proposition. -/
structure Level (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (r K M e : ℝ)
    (θ : Field P T) (X U : Body P T) (n : ℕ) where
  /-- The accumulated displacement correction (a vector triple), so that the current displacement is
  `X + dz`. -/
  dz : Body P T
  /-- The current flux triple. -/
  u : Body P T
  /-- The current momentum error. -/
  err : Vec P T
  /-- `(X + dz, u, err)` is a trial for `θ`. -/
  trial : Trial ι Γ ht θ (X+dz) u err
  /-- The accumulated correction has `Gain` with constant `spent (charge r K M e) n` at radius
  `sliceR r K n`. -/
  gain : Gain ι (sliceR r K n) (spent (charge r K M e) n) dz
  /-- The current defects have the energy bound `remainder e n = e 128⁻ⁿ` at radius `sliceR r K
  n`. -/
  errors : Errors ι (sliceR r K n) (remainder e n) u err
  /-- If the initial flux `U` vanishes at the final time `T`, so do the current flux and the
  accumulated correction. -/
  terminal : Vanishes U.1 (finish ht) → Vanishes u.1 (finish ht) ∧ Vanishes dz.1 (finish ht)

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
variable {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}

/-- A defect bound at radius `r` holds at every radius `0 < s ≤ r` with the same constant. -/
lemma Errors.shrink (a : Errors ι r e U E) (hs : 0<s) (i : s≤r) : Errors ι s e U E :=
  ⟨a.flux.shrink hs i,a.mom.shrink hs i⟩

namespace Initial

variable (a : Initial ι Γ ht r K M e θ X U E)
include a

/-- The state before any correction: zero accumulated correction and the initial defects `U`, `E`,
at radius `sliceR r K 0 = entryRadius r K`. -/
def first : Level ι Γ ht r K M e θ X U 0 where
  dz := 0
  u := U
  err := E
  trial := by rw [add_zero]; exact a.trial
  gain := by
    rw [show spent (charge r K M e) 0 = 0 by simp [spent]]
    exact Gain.zero (sliceR_pos a.base.rad a.base.one _)
  errors := by
    rw [show remainder e 0 = e by simp [remainder]]
    exact a.errors.shrink (sliceR_pos a.base.rad a.base.one _)
      (sliceR_le a.base.rad a.base.one _)
  terminal := fun i => ⟨i,Vanishes.zero⟩

/-- One Newton step of the iteration. Under `Initial`, every state `d` after `n` steps extends to a
state `d'` after `n + 1` steps whose increment `d'.dz - d.dz` has `Gain` with constant `charge r K M
e * 2⁻ⁿ` at radius `sliceR r K (n+1)`. It combines `Base.prepare`, `Trial.advance`, `fee_payment`
and `fee_next`. -/
theorem step (n : ℕ) (d : Level ι Γ ht r K M e θ X U n) :
    ∃ d' : Level ι Γ ht r K M e θ X U (n+1),
      Gain ι (sliceR r K (n+1)) (charge r K M e*(1/2)^n) (d'.dz-d.dz) := by
  have o := a.base.one
  have hr := a.base.rad
  have k := entryRadius_pos hr o
  have s := sliceR_pos hr o (n+1)
  have i := sliceR_pos hr o n
  have v : sliceR r K (n+1) < sliceR r K n := radius_decreases k n
  have q := sliceR_le hr o n
  have y := (norm_nonneg _).trans a.size
  obtain ⟨A,u⟩ := a.energy
  obtain ⟨N,f⟩ := a.heat
  have b := a.base.prepare (radius_le k n) u.nice f.smooth
    (d.gain.mono ((spent_le a.nonneg n).trans a.limit)) d.trial.path
  have l := (u.shrink i q).add d.gain.energy
  obtain ⟨Z,V,F,j,g,t,z⟩ := d.trial.advance b l (f.shrink i q) d.errors s v a.size
  have m := g.mono (fee_payment hr o y a.errors.nn n)
  have w := (d.gain.shrink s v.le).add m
  rw [spent_next] at w
  refine ⟨⟨d.dz+Z,V,F,?_,w,t.mono (fee_next hr o y a.errors.nn a.small n),?_⟩,?_⟩
  · rw [← add_assoc];exact j
  · intro p
    obtain ⟨b1,b2⟩ := d.terminal p
    obtain ⟨c1,c2⟩ := z b1
    exact ⟨c1,b2.add c2⟩
  · change Gain ι _ _ (d.dz+Z-d.dz)
    rw [add_sub_cancel_left]
    exact m

/-- A sequence of states of the Newton iteration under `Initial`, starting from `first` and chosen
step by step from `step` (by the axiom of choice). -/
def levels : ∀ n, Level ι Γ ht r K M e θ X U n :=
  Nat.rec a.first (fun n d => (a.step n d).choose)

/-- The chosen sequence starts with zero accumulated correction. -/
lemma levels_zero : (a.levels 0).dz = 0 := rfl

/-- Consecutive accumulated corrections of the chosen sequence differ by an increment with `Gain`
constant `charge r K M e * 2⁻ⁿ` at radius `sliceR r K (n+1)`; all these radii are at least half of
`entryRadius r K` (`radius_half`), which is what the convergence of the corrections in
`Proof/EndpointPlane.lean` uses. -/
lemma levels_step (n : ℕ) :
    Gain ι (sliceR r K (n+1)) (charge r K M e*(1/2)^n)
      ((a.levels (n+1)).dz-(a.levels n).dz) :=
  (a.step n (a.levels n)).choose_spec

end Initial

end
end BoussinesqWholePlane.Fiber
