/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.ExteriorHistory

/-!
# Reflections of the plane and the mixed Jacobi problem

The reflections `R (x, y) = (x, -y)` across the wall and `S (x, y) = (-x, y)` across the vertical
axis act on vector fields by `U ↦ m U(m ·)`. This action `push` is a self-adjoint involution of
`L²(ℝ²; ℝ²)` which preserves gradients, solenoidal fields and their orthogonal complement. It
carries the exterior projections, the exterior cutoff and the mixed terminal trace at a label to
those at the reflected label (`far_projection`, `band_move`, `trace_move`). A `Lift` is a linear map
of norm at most one on the label space that covers a reflection. It maps solutions of the mixed
Jacobi problem to solutions (`Lift.jacobi`), so by uniqueness invariant data have invariant
solutions (`Lift.fixed`). The embedding `pairDeck` adds two phases, one for a covector `n` and one
for its reflection `R n` across the wall. `Lift.extend` lifts both reflections to it by exchanging
the phases, with an additional change of both signs for `S`.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Mirror

noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped RealInnerProductSpace

/-- The two coordinate reflections of the plane: `R` is `(x, y) ↦ (x, -y)`, the reflection across
the wall `y = 0`, and `S` is `(x, y) ↦ (-x, y)`, the reflection across the vertical axis `x = 0`. -/
inductive Axis
  | R
  | S

open Axis

/-- The reflection of the plane named by `m`: `map R (x, y) = (x, -y)` and `map S (x, y) = (-x,
y)`. -/
def map : Axis → Plane → Plane
  | R => Prod.map id Neg.neg
  | S => Prod.map Neg.neg id

/-- The sign by which the reflection `m` multiplies the first coordinate: `1` for `R` and `-1` for
`S`. -/
def sx : Axis → ℝ
  | R => 1
  | S => -1

/-- The sign by which the reflection `m` multiplies the second coordinate: `-1` for `R` and `1` for
`S`. It is also the sign in the action on the temperature, because buoyancy acts in the second
direction. -/
def sy : Axis → ℝ
  | R => -1
  | S => 1

variable (m : Axis)

/-- In coordinates the reflection is `map m (x, y) = (sx m · x, sy m · y)`. -/
lemma coord (p : Plane) : map m p = (sx m * p.1, sy m * p.2) := by
  cases p; cases m <;> simp [map,sx,sy]

/-- Each reflection is an involution: `map m (map m p) = p`. -/
@[simp] lemma invol (p : Plane) : map m (map m p) = p := by
  cases p; cases m <;> simp [map]

/-- Each reflection preserves the maximum norm of the plane. -/
@[simp] lemma norm_map (p : Plane) : ‖map m p‖ = ‖p‖ := by
  cases m <;> simp [map,Prod.norm_def]

/-- Each reflection fixes the origin. -/
@[simp] lemma zero : map m 0 = 0 := by
  rw [coord]
  exact Prod.ext (mul_zero _) (mul_zero _)

/-- Each reflection is additive: `map m (p + q) = map m p + map m q`. -/
lemma add (p q : Plane) : map m (p+q) = map m p + map m q := by
  rw [coord,coord,coord]
  simp [mul_add]

/-- Each reflection respects differences: `map m (p - q) = map m p - map m q`. -/
lemma sub (p q : Plane) : map m (p-q) = map m p - map m q := by
  rw [coord,coord,coord]
  simp [mul_sub]

/-- Each reflection commutes with multiplication by a real number `c`: `map m (c p) = c · map m
p`. -/
lemma scale (c : ℝ) (p : Plane) : map m (c • p) = c • map m p := by
  rw [coord,coord]
  simp [mul_left_comm,smul_eq_mul]

/-- The first coordinate direction `ex = (1, 0)` is an eigenvector of the reflection: `map m ex = sx
m · ex`. -/
lemma on_ex : map m ex = sx m • ex := by
  rw [coord]
  simp [ex]

/-- The second coordinate direction `ey = (0, 1)` is an eigenvector of the reflection: `map m ey =
sy m · ey`. -/
lemma on_ey : map m ey = sy m • ey := by
  rw [coord]
  simp [ey]

/-- Each reflection preserves Lebesgue measure on the plane. -/
lemma mp : MeasurePreserving (map m) volume volume := by
  have e : MeasurePreserving id (volume : Measure ℝ) volume := ⟨measurable_id,Measure.map_id⟩
  have n := Measure.measurePreserving_neg (volume : Measure ℝ)
  cases m
  · exact e.prod n
  · exact n.prod e

/-- The reflection `map m` as a measurable equivalence of the plane, with itself as inverse. -/
def equiv : Plane ≃ᵐ Plane :=
  MeasurableEquiv.ofInvolutive (map m) (invol m) (mp m).measurable

/-- Composition with the reflection, `u ↦ u(m ·)`, as a continuous linear map of `H = L²(ℝ²)` to
itself. -/
def pull : Hom H H :=
  (Lp.compMeasurePreservingₗᵢ ℝ (map m) (mp m)).toContinuousLinearMap

/-- The class `pull m u` is represented by `x ↦ u(m x)` almost everywhere. -/
lemma pull_ae (u : H) : ⇑(pull m u) =ᵐ[volume] fun x => u (map m x) :=
  Lp.coeFn_compMeasurePreserving u (mp m)

/-- If `f` represents `u ∈ L²(ℝ²)` almost everywhere, then `x ↦ f(m x)` represents `pull m u` almost
everywhere. -/
lemma pull_eq {u : H} {f : Plane → ℝ} (h : ⇑u =ᵐ[volume] f) :
    ⇑(pull m u) =ᵐ[volume] fun x => f (map m x) :=
  (pull_ae m u).trans (h.comp_tendsto (mp m).quasiMeasurePreserving.tendsto_ae)

/-- Composing twice with the same reflection gives back the class: `pull m (pull m u) = u`. -/
@[simp] lemma pull_twice (u : H) : pull m (pull m u) = u := by
  apply Lp.ext
  simpa only [invol] using pull_eq m (pull_ae m u)

/-- Reflection intertwines translations: translating `u` by `m a` and then reflecting equals
reflecting `u` and then translating by `a`. Here `shift a u = u(· + a)`. -/
lemma pull_shift (a : Plane) (u : H) :
    pull m (shift (map m a) u) = shift a (pull m u) := by
  apply Lp.ext
  apply (pull_eq m (shift_ae _ u)).trans
  simpa only [add] using (shift_eq a (pull_ae m u)).symm

/-- Composition with a reflection preserves the inner product of `L²(ℝ²)`. -/
lemma pull_pair (u v : H) : ⟪pull m u,pull m v⟫ = ⟪u,v⟫ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (p:=2) (map m) (mp m)).inner_map_map u v

/-- Composition with a reflection is symmetric on `L²(ℝ²)`: `⟪pull m u, v⟫ = ⟪u, pull m v⟫`. -/
lemma pull_symm (u v : H) : ⟪pull m u,v⟫ = ⟪u,pull m v⟫ := by
  simpa only [pull_twice] using pull_pair m u (pull m v)

/-- Let the direction `a` satisfy `m a = c a` for a real `c`. If `d` is the strong `L²` derivative
of `u` along `a`, then `c · pull m d` is the strong `L²` derivative of `pull m u` along `a`. -/
lemma along {a : Plane} {c : ℝ} (e : map m a = c • a)
    {u d : H} (h : Along a u d) : Along a (pull m u) (c • pull m d) := by
  have b : HasDerivAt (fun t : ℝ => t*c) c 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const c
  have p : HasDerivAt ((pull m) ∘ (fun t : ℝ => shift (t • a) u))
      (pull m d) ((0:ℝ)*c) := by
    rw [zero_mul]
    exact (pull m).hasFDerivAt.comp_hasDerivAt _ h
  have k := p.scomp (0:ℝ) b
  simp only [Function.comp_def,mul_smul,← e,← scale,pull_shift] at k
  exact k

/-- The action of the reflection on square integrable vector fields, `U ↦ m U(m ·)`, as a continuous
linear map of `HV = L²(ℝ²; ℝ²)` to itself. The first component is composed with `m` and multiplied
by `sx m`, the second is composed with `m` and multiplied by `sy m`. -/
def push : Hom HV HV :=
  pack.comp (((sx m • pull m).comp left).prod ((sy m • pull m).comp right))

/-- In components, `push m u` is the vector field `(sx m · pull m u₁, sy m · pull m u₂)`. -/
lemma push_val (u : HV) : push m u =
    vector (sx m • pull m u.fst) (sy m • pull m u.snd) := rfl

/-- The action on vector fields is symmetric on `L²(ℝ²; ℝ²)`: `⟪push m u, v⟫ = ⟪u, push m v⟫`. -/
lemma push_symm (u v : HV) : ⟪push m u,v⟫ = ⟪u,push m v⟫ := by
  rw [dot,dot,push_val,push_val]
  simp only [vector_x,vector_y,real_inner_smul_left,real_inner_smul_right,pull_symm]

/-- The action maps gradient fields to gradient fields: if `u = ∇v` with `v ∈ H¹`, then `push m u =
∇(v(m ·))`. -/
lemma push_grad {u : HV} (h : u ∈ gradients) : push m u ∈ gradients := by
  obtain ⟨v,a,b⟩ := h
  exact ⟨pull m v,along m (on_ex m) a,along m (on_ey m) b⟩

/-- If the action maps a subspace `D` of `L²(ℝ²; ℝ²)` into itself, then it maps the orthogonal
complement of `D` into itself. -/
lemma push_perp {D : Submodule ℝ HV} (h : ∀ {u}, u ∈ D → push m u ∈ D)
    {u : HV} (e : u ∈ Dᗮ) : push m u ∈ Dᗮ := by
  apply (D.mem_orthogonal' _).mpr
  intro v j
  rw [push_symm]
  exact (D.mem_orthogonal' _).mp e _ (h j)

/-- The action maps solenoidal vector fields to solenoidal vector fields. -/
lemma push_free {u : HV} (e : u ∈ free) : push m u ∈ free :=
  push_perp m (push_grad m) e

/-- The action maps the orthogonal complement of the solenoidal fields, where the pressure gradients
lie, into itself. -/
lemma push_pressure {u : HV} (e : u ∈ freeᗮ) : push m u ∈ freeᗮ :=
  push_perp m (push_free m) e

/-- The action `U ↦ m U(m ·)` restricted to the space `Sol` of solenoidal `L²` fields, as a
continuous linear map of `Sol` to itself. -/
def sol : Hom Sol Sol :=
  ((push m).comp free.subtypeL).codRestrict free (fun y => push_free m y.property)

/-- The vector field underlying `sol m u` is `push m` applied to the vector field underlying `u`. -/
lemma sol_val (u : Sol) : (sol m u).val = push m u.val := rfl

/-- The action on solenoidal fields is symmetric: `⟪sol m u, v⟫ = ⟪u, sol m v⟫`. -/
lemma sol_symm (u v : Sol) : ⟪sol m u,v⟫ = ⟪u,sol m v⟫ :=
  push_symm m u.val v.val

end

end BoussinesqWholePlane.Fiber.CompactRepair.Mirror

namespace BoussinesqWholePlane.Fiber.CompactRepair.Mirror

noncomputable section

open Endpoint MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped RealInnerProductSpace

variable (m : Axis)

/-- For almost every point `y`, the value of `push m u` at `y` is `m (u(m y))`. -/
lemma position (u : HV) :
    pos (push m u) =ᵐ[volume] fun y => map m (pos u (map m y)) := by
  rw [push_val]
  have a := (Lp.coeFn_smul (sx m) (pull m u.fst)).trans ((pull_ae m u.fst).const_smul (sx m))
  have b := (Lp.coeFn_smul (sy m) (pull m u.snd)).trans ((pull_ae m u.snd).const_smul (sy m))
  filter_upwards [a,b] with y j k
  rw [coord m (pos _ _)]
  exact Prod.ext j k

/-- If a solenoidal field `z` vanishes almost everywhere on the ball of radius `r` about `c`, then
`sol m z` vanishes almost everywhere on the ball of radius `r` about `m c`. Balls are taken in the
maximum norm. -/
lemma far_mem (r : ℝ) (c : Plane) (z : Sol) (h : z ∈ farSpace r c) :
    sol m z ∈ farSpace r (map m c) := by
  apply (farSpace_iff _ _ _).mpr
  have i : ∀ᵐ y ∂volume, ‖map m y - c‖ < r → pos z.val (map m y) = 0 :=
    (mp m).quasiMeasurePreserving.ae ((farSpace_iff _ _ _).mp h)
  filter_upwards [position m z.val,i] with y a b
  intro e
  have f : ‖map m y - c‖ < r := by
    rw [← norm_map m (map m y - c),sub,invol]
    exact e
  rw [sol_val,a,b f,zero]

/-- The orthogonal projections onto the solenoidal fields that vanish on a ball are carried into
each other by the reflection: projecting `sol m z` for the ball about `m c` gives `sol m` of the
projection of `z` for the ball about `c`, with the same radius `r`. -/
theorem far_projection (r : ℝ) (c : Plane) (z : Sol) :
    projFar r (map m c) (sol m z) = sol m (projFar r c z) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact far_mem m r c _ ((farSpace r c).starProjection_apply_mem z)
  intro v hv
  have k := far_mem m r (map m c) v hv
  rw [invol] at k
  rw [← map_sub,sol_symm]
  exact Submodule.starProjection_inner_eq_zero _ _ k

/-- The one-dimensional bump function `Bump.bump` is even. -/
lemma bump_even (x : ℝ) : Bump.bump (-x) = Bump.bump x := by
  unfold Bump.bump
  rw [sub_neg_eq_add,← sub_eq_add_neg,mul_comm (expNegInvGlue (1-x))]

/-- The normalized averaging kernel `kernel`, a multiple of the product of two one-dimensional
bumps, is invariant under both reflections. -/
lemma kernel_invariant (x : Plane) : kernel (map m x) = kernel x := by
  cases m <;> simp [map,kernel,window,bump_even]

/-- Let `w` be a family of `L¹` weights representing the translated kernels (`Fits w`). Then the
averaged exterior projection `band w` satisfies `band w (m a) (sol m z) = sol m (band w a z)` for
every point `a` and every solenoidal field `z`. The proof applies `far_projection` under the
averaging integral. -/
theorem band_move {w : MassFn} (h : Fits w) (a : Plane) (z : Sol) :
    band w (map m a) (sol m z) = sol m (band w a z) := by
  rw [h.integral,h.integral,← (sol m).integral_comp_comm (h.integrable a z)]
  have e : MeasurePreserving (equiv m) volume volume := mp m
  rw [← e.integral_comp' (fun c => kernel (c + map m a) • projFar 3 c (sol m z))]
  apply integral_congr_ae
  refine Eventually.of_forall fun c => ?_
  change kernel (map m c + map m a) • projFar 3 (map m c) (sol m z) =
    sol m (kernel (c+a) • projFar 3 c z)
  rw [← add,kernel_invariant,far_projection,map_smul]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {π : Hom P Plane} {p q : P}

/-- If the labels `p` and `q` satisfy `π q = m (π p)`, then the operator `b b*` formed from the
exterior cutoff `b = cutoff π` at `q`, applied to `sol m z`, equals `sol m` of the operator formed
at `p`, applied to `z`. -/
theorem square_move (e : π q = map m (π p)) (z : Sol) :
    cutoff π q (adjoint (cutoff π q) (sol m z)) =
    sol m (cutoff π p (adjoint (cutoff π p) z)) := by
  simp only [cutoff,e,band_symm,band_move m weights_fit]

/-- Let the labels satisfy `π q = m (π p)`. If the paths `v`, `w`, `x` of solenoidal fields satisfy
the mixed endpoint conditions `Mixed.Trace` with the exterior cutoff at `p`, then their images under
`sol m` satisfy them with the exterior cutoff at `q`. -/
theorem trace_move {T : ℝ} {ht : 0<T} {v w x : Path T Sol}
    (e : π q = map m (π p)) (h : Mixed.Trace ht (cutoff π p) v w x) :
    Mixed.Trace ht (cutoff π q) (onPath _ (sol m) v) (onPath _ (sol m) w)
      (onPath _ (sol m) x) :=
  h.map (sol m) _ (square_move m e)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Mirror

namespace BoussinesqWholePlane.Fiber.CompactRepair.Mirror

noncomputable section

open Endpoint MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped RealInnerProductSpace ContDiff

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m : Axis} {ι : Hom Plane P} {π : Hom P Plane}
  {T A K B r s t ξ M : ℝ} {ht : 0<T} {f : Field P T}
  {F G L C : Mat P T} {x y z u : Vec P T}

/-- A lift of the plane reflection `m` to the label space `P`, relative to the embedding `ι` of the
physical plane and the projection `π` onto the slow physical coordinates. It is a continuous linear
map of norm at most one that covers `m` on both sides. The structure does not require the map to be
an involution or to preserve periods. -/
structure Lift (m : Axis) (ι : Hom Plane P) (π : Hom P Plane) where
  /-- The continuous linear map of the label space that lifts the reflection. -/
  label : Hom P P
  /-- The lifted map has operator norm at most one. -/
  bound : ‖label‖ ≤ 1
  /-- On the embedded physical plane the lifted map is the reflection: `label (ι a) = ι (m a)`. -/
  phys : ∀ a, label (ι a) = ι (map m a)
  /-- The projection to the slow physical coordinates intertwines the lifted map with the
  reflection: `π (label p) = m (π p)`. -/
  anchor : ∀ p, π (label p) = map m (π p)

/-- Composition with a reflection has operator norm at most one on `L²(ℝ²)`. -/
lemma pull_norm (m : Axis) : ‖pull m‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  exact ((Lp.compMeasurePreservingₗᵢ ℝ (p:=2) (map m) (mp m)).norm_map u).le

namespace Lift

variable (l : Lift m ι π)

/-- The composition `f ∘ l` of a scalar field on the label space with the lifted reflection, without
a sign. -/
def field (f : Field P T) : Field P T := f ∘ l.label

/-- The action of the lifted reflection on vector fields over the label space: `(x₁, x₂) ↦ (sx m ·
x₁ ∘ l, sy m · x₂ ∘ l)`. -/
def vec (x : Vec P T) : Vec P T :=
  (sx m • l.field x.1,sy m • l.field x.2)

/-- The action of the lifted reflection on `2 × 2` matrix fields: each entry is composed with `l`,
and the two off-diagonal entries change sign. For either reflection this is conjugation by the
diagonal matrix with entries `sx m` and `sy m`. -/
def mat (F : Mat P T) : Mat P T :=
  ((l.field F.1.1,-l.field F.1.2),(-l.field F.2.1,l.field F.2.2))

/-- The action on matrix fields commutes with transposition. -/
lemma mat_turn (F : Mat P T) : l.mat (turn F) = turn (l.mat F) := rfl

/-- The action on vector fields is additive. -/
lemma vec_add (x y : Vec P T) : l.vec (x+y) = l.vec x+l.vec y := by
  apply Prod.ext <;> simp only [vec,Prod.fst_add,Prod.snd_add,← smul_add] <;> rfl

/-- The action on vector fields respects differences. -/
lemma vec_sub (x y : Vec P T) : l.vec (x-y) = l.vec x-l.vec y := by
  apply Prod.ext <;> simp only [vec,Prod.fst_sub,Prod.snd_sub,← smul_sub] <;> rfl

/-- The action is compatible with matrix-vector products: the image of `F x` is the image of `F`
times the image of `x`. -/
lemma vec_times (F : Mat P T) (x : Vec P T) :
    l.vec (times F x) = times (l.mat F) (l.vec x) := by
  have h (a b : Field P T) : l.field (a+b) = l.field a + l.field b := rfl
  have j (a b : Field P T) : l.field (a*b) = l.field a * l.field b := rfl
  cases m <;> simp [vec,mat,times,pair,sx,sy,h,j]

/-- The action is compatible with the expanded second time derivative of a product, `acc F G L x y z
= L x + 2 G y + F z`: its image is `acc` of the images. -/
lemma vec_acc (F G L : Mat P T) (x y z : Vec P T) :
    l.vec (acc F G L x y z) = acc (l.mat F) (l.mat G) (l.mat L)
      (l.vec x) (l.vec y) (l.vec z) := by
  simp only [acc,vec_add,vec_times]

/-- The action is compatible with the Jacobi expression `jac F G L C x y z = Fᵀ (L x + 2 G y + F z)
- Cᵀ F x`: its image is `jac` of the images. -/
lemma vec_jac (F G L C : Mat P T) (x y z : Vec P T) :
    l.vec (jac F G L C x y z) = jac (l.mat F) (l.mat G) (l.mat L) (l.mat C)
      (l.vec x) (l.vec y) (l.vec z) := by
  simp only [jac,vec_sub,vec_times,vec_acc,mat_turn]

/-- If `y` is the time derivative of the vector field `x`, in integrated form, then the image of `y`
is the time derivative of the image of `x`. -/
lemma moves (h : Moves ht x y) : Moves ht (l.vec x) (l.vec y) :=
  ⟨fun p => (h.x (l.label p)).scale _,fun p => (h.y (l.label p)).scale _⟩

/-- If a vector field vanishes at time `t` for every label, then so does its image under the lifted
reflection. -/
lemma vanishes {t : Time T} (h : Vanishes x t) : Vanishes (l.vec x) t := by
  intro p
  have a : x.1 (l.label p) t = 0 := congrArg Prod.fst (h _)
  have b : x.2 (l.label p) t = 0 := congrArg Prod.snd (h _)
  simp [spot,vec,field,a,b]

/-- If `v ∈ L²(ℝ²)` represents `z ↦ f(l p + ι z)` at time `t`, then `pull m v` represents `z ↦ (f ∘
l)(p + ι z)` at time `t`. -/
lemma field_ae {t : Time T} {p : P} {v : H}
    (i : ⇑v =ᵐ[volume] fun z => f (l.label p+ι z) t) :
    ⇑(pull m v) =ᵐ[volume] fun z => l.field f (p+ι z) t := by
  simpa only [field,Function.comp_apply,map_add,l.phys] using pull_eq m i

/-- If `v ∈ L²(ℝ²; ℝ²)` is the restriction of the vector field `x` to the fiber through `l p` at
time `t`, then `push m v` is the restriction of the image of `x` to the fiber through `p` at time
`t`. -/
lemma realizes {p : P} {t : Time T} {v : HV} (h : Realizes ι x (l.label p) t v) :
    Realizes ι (l.vec x) p t (push m v) :=
  Realizes.mk ((Lp.coeFn_smul (sx m) (pull m v.fst)).trans
    ((l.field_ae (f:=x.1) h.fst).const_smul (sx m)))
    ((Lp.coeFn_smul (sy m) (pull m v.snd)).trans
    ((l.field_ae (f:=x.2) h.snd).const_smul (sy m)))

/-- Let `D` be a subspace of `L²(ℝ²; ℝ²)` that `push m` maps into itself. If all fiber restrictions
of a vector field lie in `D`, then so do all fiber restrictions of its image under the lifted
reflection. -/
lemma located {D : Submodule ℝ HV} (h : ∀ {v}, v ∈ D → push m v ∈ D)
    (i : Located ι D x) : Located ι D (l.vec x) := by
  intro p t
  obtain ⟨v,j,k⟩ := i (l.label p) t
  exact ⟨_,h j,l.realizes k⟩

/-- Composition with the lifted reflection preserves the Gevrey energy bound `Energy ι r A` of a
scalar field, with the same radius `r` and the same constant `A`. -/
lemma energy (i : Energy ι r A f) : Energy ι r A (l.field f) := by
  obtain ⟨v,b,j⟩ := i.rep
  have a := b.restrict l.label b.rad (mul_le_of_le_one_right b.rad.le l.bound)
  refine ⟨i.cont.comp l.label.continuous,_,a.contract (onPath (Time T) (pull m))
    (onPath_bound _ _ (pull_norm m)),?_⟩
  intro t p
  exact l.field_ae (f:=f) (t:=t) (p:=p) (j t (l.label p))

/-- The action on vector fields preserves the componentwise energy bound `VectorBound ι r A`, with
the same radius and constant. -/
lemma vector_bound (i : VectorBound ι r A x) : VectorBound ι r A (l.vec x) := by
  have a : |sx m| = 1 := by cases m <;> simp [sx]
  have b : |sy m| = 1 := by cases m <;> simp [sy]
  exact ⟨by simpa only [vec,a,one_mul] using (l.energy i.x).scale (sx m),
    by simpa only [vec,b,one_mul] using (l.energy i.y).scale (sy m)⟩

/-- The action on a family `X` of paths of solenoidal fields indexed by labels: the new path at `p`
is `sol m` applied at each time to the path `X (l p)`. -/
def paths (X : P → Path T Sol) (p : P) := onPath (Time T) (sol m) (X (l.label p))

/-- If the paths `X` are the fiber restrictions of the vector field `x`, then the paths `l.paths X`
are the fiber restrictions of the image of `x`. -/
lemma view {X : P → Path T Sol} (h : View ι x (unproject X)) :
    View ι (l.vec x) (unproject (l.paths X)) :=
  fun p t => l.realizes (h (l.label p) t)

/-- The lifted reflection maps solutions of the mixed Jacobi problem to solutions. If `x`, `y`, `z`
solve it with coefficient matrices `F`, `G`, `L`, `C`, force `u` and exterior cutoff `cutoff π`,
then their images solve it with the images of the coefficients and of the force, and with the same
cutoff. -/
theorem jacobi (h : Jacobi ι (cutoff π) ht F G L C u x y z) :
    Jacobi ι (cutoff π) ht (l.mat F) (l.mat G) (l.mat L) (l.mat C)
      (l.vec u) (l.vec x) (l.vec y) (l.vec z) := by
  refine ⟨l.moves h.first,l.moves h.second,l.vanishes h.initial,
    l.located (push_free m) h.one,l.located (push_free m) h.two,
    l.located (push_free m) h.three,?_,?_⟩
  · rw [← vec_jac,← vec_sub]
    exact l.located (push_pressure m) h.pressure
  obtain ⟨X,Y,Z,a,b,c,d⟩ := h.traces
  refine ⟨_,_,_,l.view a,l.view b,l.view c,?_⟩
  intro p
  have e : π p = map m (π (l.label p)) := by rw [l.anchor,invol]
  exact trace_move m e (d (l.label p))

/-- Symmetric data have symmetric solutions. Assume the hypotheses `Setup` of the mixed inverse for
`F`, `G`, `L`, `C` with the cutoff `cutoff π`, and let `x`, `y`, `z` be a solution with force `u`,
where `u` and the solution have finite energy bounds. If the four coefficients and `u` are invariant
under the lifted reflection, then `x`, `y` and `z` are invariant. The proof combines `Lift.jacobi`
with the uniqueness theorem `Setup.unique`. -/
theorem fixed (d : Setup ι (cutoff π) r K B ξ F G L C) (v : VectorBound ι t M u)
    (h : Jacobi ι (cutoff π) ht F G L C u x y z)
    (a : VectorBound ι s A x) (b : VectorBound ι s A y) (c : VectorBound ι s A z)
    (eF : l.mat F = F) (eG : l.mat G = G) (eL : l.mat L = L) (eC : l.mat C = C)
    (eu : l.vec u = u) : l.vec x = x ∧ l.vec y = y ∧ l.vec z = z := by
  have j := l.jacobi h
  rw [eF,eG,eL,eC,eu] at j
  exact d.unique v j h (l.vector_bound a) (l.vector_bound b) (l.vector_bound c) a b c

end Lift

end

end BoussinesqWholePlane.Fiber.CompactRepair.Mirror

namespace BoussinesqWholePlane.Fiber.CompactRepair.Mirror

noncomputable section

open ContinuousLinearMap Set

open Axis

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m : Axis} {ι : Hom Plane P} {π : Hom P Plane}

/-- The plane reflection `map m` as a continuous linear map. -/
def coordinate (m : Axis) : Hom Plane Plane where
  toFun := map m
  map_add' := add m
  map_smul' := scale m
  cont := by
    cases m <;> simp only [map] <;> fun_prop

/-- The lift of the reflection `m` for the initial label space, which is the physical plane itself
with the embedding `Rest.base` in both roles: the label map is the reflection. -/
def base (m : Axis) : Lift m Rest.base Rest.base where
  label := coordinate m
  bound := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (norm_map m x).le
  phys _ := rfl
  anchor _ := rfl

/-- The embedding of the physical plane after adding two phases, `x ↦ ((ι x, n · x / δ), (R n) · x /
δ)`. The first phase belongs to the covector `n` and the second to its reflection `R n = (n₁, -n₂)`
across the wall. No linear independence of `n` and `R n` is assumed. -/
def pairDeck (ι : Hom Plane P) (n : Plane) (δ : ℝ) :=
  tower (tower ι n δ) (map R n) δ

namespace Lift

variable (l : Lift m ι π)

/-- The extension of the lifted reflection to two added phases: `((p, a), b) ↦ ((l p, sx m · b), sx
m · a)`. Thus `R` exchanges the two phases, and `S` exchanges them and changes both signs. -/
def swap : Hom ((P × ℝ) × ℝ) ((P × ℝ) × ℝ) :=
  ((dropLabel l).prod (sx m • snd ℝ (P × ℝ) ℝ)).prod
    (sx m • (snd ℝ P ℝ).comp (fst ℝ (P × ℝ) ℝ))
where
  dropLabel (a : Lift m ι π) := (a.label.comp (fst ℝ P ℝ)).comp (fst ℝ (P × ℝ) ℝ)

/-- The value of the extended map at `((p, a), b)` is `((l p, sx m · b), sx m · a)`. -/
lemma swap_val (p : (P × ℝ) × ℝ) :
    l.swap p = ((l.label p.1.1, sx m * p.2),sx m * p.1.2) := rfl

/-- The extended map has operator norm at most one for the maximum norm on `(P × ℝ) × ℝ`. -/
lemma swap_norm : ‖l.swap‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro p
  have h : |sx m| = 1 := by cases m <;> simp [sx]
  have a := l.label.le_of_opNorm_le l.bound p.1.1
  rw [one_mul] at a
  rw [swap_val]
  simp only [Prod.norm_def,Real.norm_eq_abs,abs_mul,h,one_mul]
  exact max_le (max_le (a.trans ((le_max_left _ _).trans (le_max_left _ _))) (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_left _ _))

/-- The extended map covers the reflection along the embedded plane: it sends `pairDeck ι n δ x` to
`pairDeck ι n δ (m x)`. For the phases this uses `n · R x = (R n) · x` and `n · S x = -(R n) ·
x`. -/
lemma swap_phys (n : Plane) (δ : ℝ) (x : Plane) :
    l.swap (pairDeck ι n δ x) = pairDeck ι n δ (map m x) := by
  rw [swap_val]
  apply Prod.ext
  · apply Prod.ext
    · exact l.phys x
    · change sx m * (δ⁻¹ * carrier (map R n) x) = δ⁻¹ * carrier n (map m x)
      cases m <;> simp [carrier_val,pair,map,sx]
      ring
  · change sx m * (δ⁻¹ * carrier n x) = δ⁻¹ * carrier (map R n) (map m x)
    cases m <;> simp [carrier_val,pair,map,sx]
    ring

/-- The lift of the reflection `m` to the label space with the two phases of `n` and `R n`. Its
label map is `swap`, its embedding is `pairDeck ι n δ`, and its anchor is the old anchor `π`
composed with the projection that forgets both phases. -/
def extend (n : Plane) (δ : ℝ) : Lift m (pairDeck ι n δ) (liftAnchor (liftAnchor π)) where
  label := l.swap
  bound := l.swap_norm
  phys := l.swap_phys n δ
  anchor p := l.anchor p.1.1

/-- If the lifted reflection maps the period set `Γ` into itself, then the extended map sends `(Γ ×
ℤ) × ℤ`, the period set after adding two phases of period one, into itself. -/
lemma swap_periods {Γ : Set P} (h : ∀ v ∈ Γ, l.label v ∈ Γ)
    (p : (P × ℝ) × ℝ) (e : p ∈ nextPeriods (nextPeriods Γ)) :
    l.swap p ∈ nextPeriods (nextPeriods Γ) := by
  obtain ⟨⟨a,k,b⟩,j,c⟩ := e
  rw [swap_val]
  refine ⟨⟨h _ a,?_⟩,?_⟩
  · cases m
    · exact ⟨j,by simpa [sx] using c⟩
    · exact ⟨-j,by simp [sx,c]⟩
  · cases m
    · exact ⟨k,by simpa [sx] using b⟩
    · exact ⟨-k,by simp [sx,b]⟩

end Lift

end

end BoussinesqWholePlane.Fiber.CompactRepair.Mirror
