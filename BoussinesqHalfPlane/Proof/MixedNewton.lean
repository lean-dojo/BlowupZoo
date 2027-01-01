/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.MixedJacobi

/-!
# Parameter regularity and Newton iteration for the mixed problem

Gevrey estimates and the Newton scheme for the mixed endpoint problem. `Family.regular` bounds
position, velocity and acceleration at the same radius and with the same constant `1184 K¹⁴` as for
the Dirichlet problem. `Setup.inverse`, `Setup.unique` and `Setup.periods` apply the solver to
solenoidal fields on the fibers of the label space, read the solution as fields on that space, and
show that it is unique and periodic.

`Run` collects the hypotheses of the Newton iteration in which this solver replaces the Dirichlet
one, and `Run.endpoint` gives its limit, an exact solution of the material equations. `certify`
produces a `Run` from the hypotheses of the Dirichlet scheme together with conditions on the
coefficients of the trial in the exterior region (`Calm`): the matrices are small there and the
label gradient of the temperature vanishes.
-/

namespace BoussinesqWholePlane.Endpoint.Mixed

noncomputable section

open Set ContinuousLinearMap BoussinesqWholePlane.Fiber

variable {P V E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace V] [CompleteSpace E]
  {T K ξ r A : ℝ} {D : P → Data V E T K} {b : P → V →L[ℝ] V}

/-- A family of mixed endpoint problems depending on a parameter `p ∈ P`, with Jacobi data `D p` and
operators `b p`, satisfying the zeroth-order hypotheses at every parameter and Gevrey bounds at
radius `r` whose positive-order part has size `ξ`. -/
structure Family (D : P → Data V E T K) (b : P → V →L[ℝ] V) (r ξ : ℝ) : Prop where
  /-- At every parameter `p` the hypotheses `Exterior (D p) (b p)` hold. -/
  exterior : ∀ p, Exterior (D p) (b p)
  /-- The time interval is short: `T ≤ 1/8`. -/
  short : T ≤ 1/8
  /-- The positive-order size `ξ` is positive. -/
  positive : 0 < ξ
  /-- The smallness condition `6000 K¹⁵ ξ ≤ 1`. -/
  small : 6000 * K^15 * ξ ≤ 1
  /-- The coefficient blocks `(F, G, H, C)` of `D p` have positive-order Gevrey sums at most `ξ` at
  radius `r`. -/
  coeff : High r ξ (fun p => (D p).block)
  /-- The operators `b p` have positive-order Gevrey sums at most `ξ` at radius `r`. -/
  cut : High r ξ b
  /-- The adjoints `(b p)*` have positive-order Gevrey sums at most `ξ` at radius `r`. -/
  star : High r ξ (fun p => adjoint (b p))

/-- The operator `b p (b p)*` that occurs in the mixed endpoint condition at the parameter `p`. -/
def cutSquare (b : P → V →L[ℝ] V) (p : P) := (b p).comp (adjoint (b p))

namespace Family

variable (a : Family D b r ξ)

include a

/-- In a `Family`, every operator `b p` has norm at most `1`. -/
lemma contraction (p : P) : ‖b p‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun k => by rw [one_mul]; exact (a.exterior p).contract k

/-- In a `Family`, every adjoint `(b p)*` has norm at most `1`. -/
lemma adj_le (p : P) : ‖adjoint (b p)‖ ≤ 1 := by
  rw [adjoint.norm_map]
  exact a.contraction p

/-- In a `Family`, every operator `b p (b p)*` has norm at most `1`. -/
lemma cut_bound (p : P) : ‖cutSquare b p‖ ≤ 1 :=
  (opNorm_comp_le _ _).trans ((mul_le_mul (a.contraction p) (a.adj_le p) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul _))

/-- In a `Family`, `p ↦ b p (b p)*` has positive-order Gevrey sums at most `cutoffHigh ξ` at radius
`r`. -/
lemma cut_high : High r (cutoffHigh ξ) (cutSquare b) :=
  high_comp a.cut a.contraction a.star a.adj_le

/-- In a `Family`, the operators `operator (D p) (b p)` of the mixed problems have positive-order
Gevrey sums at most `operatorHigh K T ξ` at radius `r`, as a function of `p`. -/
lemma positive_orders :
    High r (operatorHigh K T ξ) (fun p => operator (D p) (b p)) := by
  have ht := (D 0).time
  have k := zero_le_one.trans (D 0).one
  have h : High r (2*blockHigh K ξ) (fun p => (D p).operator) := by
    have e := high_bilin a.coeff (fun p => (D p).block_le) a.coeff
      (fun p => (D p).block_le) (Endpoint.pair ht)
      ((pair_le ht).trans (short_cost ht a.short))
    simp_rw [pair_value] at e
    exact e
  have u : High r (3*blockHigh K ξ) (fun p => tilt ht (D p).block (D p).block) :=
    high_bilin a.coeff (fun p => (D p).block_le) a.coeff (fun p => (D p).block_le)
      (tiltPair ht) (tiltPair_le ht a.short)
  have v (p : P) : ‖tilt ht (D p).block (D p).block‖ ≤ 3*K^2 := by
    apply (tilt_bound ht _ _).trans
    rw [pow_two, ← mul_assoc]
    have l : 2*T+2 ≤ 3 := by linarith only [a.short]
    exact mul_le_mul (mul_le_mul l (D p).block_le (norm_nonneg _) (by norm_num))
      (D p).block_le (norm_nonneg _) (by positivity)
  have sh : ‖Endpoint.shift (V:=V) ht‖ ≤ T :=
    opNorm_le_bound _ ht.le (Endpoint.shift_bound ht)
  have i := fixed_right a.cut_high (Endpoint.shift ht) sh
  have j (p : P) : ‖(cutSquare b p).comp (Endpoint.shift ht)‖ ≤ T :=
    (opNorm_comp_le _ _).trans
      ((mul_le_mul (a.cut_bound p) sh (norm_nonneg (Endpoint.shift (V:=V) ht))
      zero_le_one).trans_eq (one_mul _))
  have z := h.add (high_comp u v i j)
  exact z

/-- Solution of a `Family` of mixed problems with parameter bounds. If the force paths `q p` have
Gevrey bound `4A` at radius `r`, there are families of position, velocity and acceleration paths
that satisfy the mixed endpoint conditions and the Jacobi equation with force `q p` at every
parameter and time, and each of the three has Gevrey bound `factor K · A = 1184 K¹⁴ A` at the same
radius `r`. -/
theorem regular (q : P → Path T V) (h : Bound r (4*A) q) :
    ∃ y w x : P → Path T V,
      (∀ p, Trace (D p).time (b p) (y p) (w p) (x p)) ∧
      (∀ p (t : Time T), (D p).value t.val (y p t) (w p t) (x p t) = q p t) ∧
      Bound r (factor K*A) y ∧ Bound r (factor K*A) w ∧ Bound r (factor K*A) x := by
  have ht := (D 0).time
  have hk := (D 0).one
  have k := zero_le_one.trans hk
  have ha : 0 ≤ A := by linarith only [h.nn]
  let L := fun p => operator (D p) (b p)
  let x := Gevrey.solve L q
  let X := 200*K^13*(4*A)
  have u : ∀ p, IsUnit (L p) := fun p => invertible (a.exterior p)
  have bx : Bound r X x := by
    have c := smooth_inverse u (by positivity : 0 ≤ 100*K^13)
      (fun p => inverse_bound (a.exterior p)) a.positive_orders
      (operator_small hk ht a.short a.positive a.small) h
    exact c.mono (le_of_eq (by unfold X; ring))
  have j := bx.map (Endpoint.shift ht) (opNorm_le_bound _ ht.le (Endpoint.shift_bound ht))
  have l := apply_bound (a.cut_high.full a.cut_bound) j
  have m := (bx.map (position ht) (pos_norm ht)).add (l.map (line ht) (line_bound ht))
  have n := (bx.map (velocity ht) (vel_norm ht)).add
    (l.contract (constPath T) (constPath_bound T))
  obtain ⟨e,f,i⟩ := output_budget hk ht a.short a.positive a.small ha bx.nn le_rfl
  refine ⟨fun p => path (D p) (b p) (x p),fun p => speed (D p) (b p) (x p),x,
    fun p => Trace.realize (D p) (b p) (x p),?_,?_,?_,bx.mono i⟩
  · intro p t
    rw [equation]
    exact DFunLike.congr_fun (Gevrey.solve_eq u q p) t
  · exact m.mono (by unfold positionCost at e; linarith only [e])
  · exact n.mono (by unfold velocityCost at f; linarith only [f])

end Family

end

end BoussinesqWholePlane.Endpoint.Mixed

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open Endpoint MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s ξ M : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {F G L C : Mat P T} {Γ : Set P}
  {D : P → Data Sol HV T K} {b : P → Hom Sol Sol}
  {X Y R : P → Path T Sol} {f : P → Path T HV}
  {x y z u x' y' z' : Vec P T}

/-- Translation covariance of the operators `b p (b p)*` of the endpoint condition: for every label
`p`, physical vector `z` and solenoidal field `k`, applying `b (p + ι z) b (p + ι z)*` to the
translate `k(· + z)` gives the translate by `z` of `b p (b p)* k`. Only the product `b b*` is
required to be covariant. -/
def Covaries (ι : Hom Plane P) (b : P → Hom Sol Sol) :=
  ∀ p z k, b (p+ι z) (adjoint (b (p+ι z)) (carrySol z k)) =
    carrySol z (b p (adjoint (b p) k))

/-- Hypotheses for solving the mixed Jacobi problem on fields over the label space `P`. The matrix
fields `F`, `G = F_t`, `L = F_tt` and `C` are the coefficients, and `b p` is the endpoint operator
on solenoidal fields of the fiber through `p`. The radius is `r`, the constant of the data is `K`,
`B` bounds the positive-order Gevrey sums of the coefficient entries, and `ξ` those of the operator
families. -/
structure Setup (ι : Hom Plane P) (b : P → Hom Sol Sol)
    (r K B ξ : ℝ) (F G L C : Mat P T) : Prop where
  /-- The coefficients satisfy the hypotheses `Ready` of the Dirichlet problem on fields at radius
  `r`. -/
  ready : Ready ι r K B F G L C
  /-- The time interval is short: `T ≤ 1/8`. -/
  short : T ≤ 1/8
  /-- The positive-order size `ξ` is positive. -/
  positive : 0 < ξ
  /-- The smallness condition `6000 K¹⁵ ξ ≤ 1`. -/
  small : 6000*K^15*ξ ≤ 1
  /-- The positive-order sums of the coefficients fit into `ξ`: `64 B ≤ ξ`. -/
  fits : 64*B ≤ ξ
  /-- The operators `b p` have positive-order Gevrey sums at most `ξ` at radius `r`. -/
  cut : High r ξ b
  /-- The adjoints `(b p)*` have positive-order Gevrey sums at most `ξ` at radius `r`. -/
  star : High r ξ (fun p => adjoint (b p))
  /-- The operators `b p (b p)*` are translation covariant (`Covaries`). -/
  move : Covaries ι b
  /-- For every family `D` of Jacobi data that represents `F, G, L, C` as multiplication operators
  on the fibers, the hypotheses `Mixed.Exterior (D p) (b p)` hold at every label `p`. -/
  exterior : ∀ D : P → Data Sol HV T K, ModelFor ι F G L C D →
    ∀ p, Mixed.Exterior (D p) (b p)

/-- The projected Jacobi problem with the mixed endpoint condition, for vector fields `x`, `y`, `z`
on `P × [0,T]` (position, velocity, acceleration), coefficients `F, G, L, C` and force `u`. On every
fiber the fields are solenoidal, `Fᵀ (F x)_tt - Cᵀ F x - u` is orthogonal to the solenoidal fields,
and the resulting paths in the solenoidal space satisfy `Mixed.Trace` with the operator `b p`. -/
structure Jacobi (ι : Hom Plane P) (b : P → Hom Sol Sol) (ht : 0<T)
    (F G L C : Mat P T) (u x y z : Vec P T) : Prop where
  /-- The field `y` is the time derivative of `x`. -/
  first : Moves ht x y
  /-- The field `z` is the time derivative of `y`. -/
  second : Moves ht y z
  /-- The position `x` vanishes at time `0` for every label. -/
  initial : Vanishes x (start ht)
  /-- On every fiber and at every time the position `x` represents a solenoidal `L²` field. -/
  one : Located ι free x
  /-- On every fiber and at every time the velocity `y` represents a solenoidal `L²` field. -/
  two : Located ι free y
  /-- On every fiber and at every time the acceleration `z` represents a solenoidal `L²` field. -/
  three : Located ι free z
  /-- On every fiber and at every time `Fᵀ (L x + 2 G y + F z) - Cᵀ F x - u` represents an element
  of the orthogonal complement of the solenoidal fields. -/
  pressure : Located ι freeᗮ (jac F G L C x y z - u)
  /-- There are paths `X p`, `Y p`, `R p` in the solenoidal space that represent `x`, `y`, `z` on
  the fiber through `p` and satisfy the mixed endpoint conditions with the operator `b p`, for every
  `p`. -/
  traces : ∃ X Y R, View ι x (unproject X) ∧ View ι y (unproject Y) ∧
    View ι z (unproject R) ∧ ∀ p, Mixed.Trace ht (b p) (X p) (Y p) (R p)

/-- Let `X p`, `Y p`, `R p` solve the mixed problems with operators `b p` and force the solenoidal
projection of `f p`, for data `D` that represent the matrix fields `F, G, L, C`. If `f` and `b b*`
are translation covariant and `Mixed.Exterior (D p) (b p)` holds for every `p`, then the three
solution families are translation covariant: moving the label by `ι z` translates the solution by
`z`. The proof uses uniqueness. -/
theorem follows (t : ∀ p, Mixed.Trace ht (b p) (X p) (Y p) (R p))
    (h : ∀ p (s : Time T), (D p).value s.val (X p s) (Y p s) (R p s) =
      free.orthogonalProjectionOnto (f p s)) (m : ModelFor ι F G L C D)
    (e : Follows ι f) (cb : Covaries ι b) (a : ∀ p, Mixed.Exterior (D p) (b p)) :
    Follows ι (unproject X) ∧ Follows ι (unproject Y) ∧ Follows ι (unproject R) := by
  have q (p : P) (z : Plane) :
      X (p+ι z) = onPath _ (carrySol z) (X p) ∧
      Y (p+ι z) = onPath _ (carrySol z) (Y p) ∧
      R (p+ι z) = onPath _ (carrySol z) (R p) := by
    apply (t _).unique ((t p).map (carrySol z) _ (cb p z)) (a (p+ι z))
    intro s
    rw [h,e,carrySol_projection,onPath_apply,onPath_apply,onPath_apply,m.move,h]
  refine ⟨?_,?_,?_⟩ <;> intro z p s <;> unfold unproject
  · rw [(q p z).1];rfl
  · rw [(q p z).2.1];rfl
  · rw [(q p z).2.2];rfl

attribute [local instance] opPathGroup opPathSpace

/-- Existence with estimates. Under `Setup`, every force `u` with energy bound `A` at radius `r`
admits a solution `(x,y,z)` of the mixed Jacobi problem on fields, and each of the three fields has
energy bound `factor K · A = 1184 K¹⁴ A` at the same radius. -/
theorem Setup.inverse (a : Setup ι b r K B ξ F G L C) (h : VectorBound ι r A u) :
    ∃ x y z, Jacobi ι b a.ready.time F G L C u x y z ∧
    VectorBound ι r (factor K*A) x ∧ VectorBound ι r (factor K*A) y ∧
    VectorBound ι r (factor K*A) z := by
  obtain ⟨f,i,k⟩ := h.input
  obtain ⟨D,d,c⟩ := a.ready.data
  let q (p : P) := onPath (Time T) free.orthogonalProjectionOnto (f p)
  have j : Bound r (4*A) q :=
    k.contract _ (onPath_bound (Time T) _ free.orthogonalProjectionOnto_norm_le)
  have fam : Mixed.Family D b r ξ :=
    ⟨a.exterior _ d,a.short,a.positive,a.small,c.mono a.fits,a.cut,a.star⟩
  obtain ⟨X,Y,R,t,eq,bx,by',bz⟩ := fam.regular q j
  have tr : ∀ p, Mixed.Trace a.ready.time (b p) (X p) (Y p) (R p) := t
  obtain ⟨af,bf,cf⟩ := follows (f:=f) tr eq d i.follows a.move fam.exterior
  have ax := unproject_bound bx
  have ay := unproject_bound by'
  have az := unproject_bound bz
  obtain ⟨x,sx⟩ := af.output ax
  obtain ⟨y,sy⟩ := bf.output ay
  obtain ⟨z,sz⟩ := cf.output az
  exact ⟨_,_,_,⟨rates ax ay (fun p => (tr p).first.map free.subtypeL),
    rates ay az (fun p => (tr p).second.map free.subtypeL),
    sx.vanishes x _ (fun p => (tr p).initial),
    unproject_in x,unproject_in y,unproject_in z,(d.equation i x y z).mpr eq,
    X,Y,R,x,y,z,tr⟩,sx,sy,sz⟩

/-- Uniqueness. Under `Setup`, two solutions of the mixed Jacobi problem with the same force `u`
coincide in position, velocity and acceleration, provided `u` and both solutions have energy bounds
at some radii. -/
theorem Setup.unique (d : Setup ι b r K B ξ F G L C) {t : ℝ} (q : VectorBound ι t M u)
    (j : Jacobi ι b ht F G L C u x y z) (k : Jacobi ι b ht F G L C u x' y' z')
    {r' N : ℝ} (a : VectorBound ι r' A x) (c : VectorBound ι r' A y) (e : VectorBound ι r' A z)
    (a' : VectorBound ι s N x') (c' : VectorBound ι s N y') (e' : VectorBound ι s N z') :
    x=x' ∧ y=y' ∧ z=z' := by
  obtain ⟨D,m,_⟩ := d.ready.data
  obtain ⟨f,i,_⟩ := q.input
  obtain ⟨X,Y,R,g,h,l,t⟩ := j.traces
  obtain ⟨X',Y',R',g',h',l',t'⟩ := k.traces
  have u := (m.equation i g h l).mp j.pressure
  have v := (m.equation i g' h' l').mp k.pressure
  have w (p : P) := (t p).unique (t' p) (d.exterior D m p)
    (fun s => (u p s).trans (v p s).symm)
  obtain rfl : X = X' := funext fun p => (w p).1
  obtain rfl : Y = Y' := funext fun p => (w p).2.1
  obtain rfl : R = R' := funext fun p => (w p).2.2
  exact ⟨g.unique g' a a',h.unique h' c c',l.unique l' e e'⟩

/-- If the paths `X p` represent the vector field `x` on the fibers, then `p ↦ X (p + w)` represents
the translated field `p ↦ x (p + w)`. -/
lemma view_slide (h : View ι x (unproject X)) (w : P) :
    View ι (slide w x) (unproject (fun p => X (p+w))) := by
  intro p t
  exact (show pos (unproject X (p+w) t) =ᵐ[volume] _ from h (p+w) t).trans
    (Eventually.of_forall fun y => by dsimp only; rw [add_right_comm];rfl)

/-- Translating the coefficients, the force and a solution of the mixed Jacobi problem by `w ∈ P`
gives again a solution, provided the operators satisfy `b (p + w) = b p` for every `p`. -/
lemma Jacobi.slide (h : Jacobi ι b ht F G L C u x y z) (w : P)
    (e : ∀ p, b (p+w) = b p) :
    Jacobi ι b ht (slides w F) (slides w G) (slides w L) (slides w C)
      (Fiber.slide w u) (Fiber.slide w x) (Fiber.slide w y) (Fiber.slide w z) := by
  obtain ⟨X,Y,R,i,j,k,q⟩ := h.traces
  exact ⟨h.first.slide w,h.second.slide w,fun p => h.initial (p+w),
    h.one.slide w,h.two.slide w,h.three.slide w,h.pressure.slide w,
    _,_,_,view_slide i w,view_slide j w,view_slide k w,fun p => e p ▸ q (p+w)⟩

/-- Under `Setup`, if the coefficients, the force `u` and the operators `b` are invariant under
translation by every `w ∈ Γ`, the force has an energy bound at some radius, and the solution
`(x,y,z)` of the mixed Jacobi problem has an energy bound at the radius `r` of `Setup`, then the
solution is `Γ`-periodic. -/
theorem Setup.periods (d : Setup ι b r K B ξ F G L C) (per : ∀ w ∈ Γ, ∀ p, b (p+w) = b p)
    (a : PeriodicMat Γ F) (g : PeriodicMat Γ G) (c : PeriodicMat Γ L) (l : PeriodicMat Γ C)
    (w : Periods Γ u) (v : VectorBound ι s M u) (h : Jacobi ι b ht F G L C u x y z)
    (i : VectorBound ι r A x) (j : VectorBound ι r A y) (k : VectorBound ι r A z) :
    Periods Γ x ∧ Periods Γ y ∧ Periods Γ z := by
  have q (p : P) (e : p ∈ Γ) : slide p x = x ∧ slide p y = y ∧ slide p z = z := by
    have t := h.slide p (per p e)
    rw [a.slides e,g.slides e,c.slides e,l.slides e,w.slide e] at t
    exact d.unique v t h (i.slide p) (j.slide p) (k.slide p) i j k
  exact ⟨Periods.of_slide fun p e => (q p e).1,
    Periods.of_slide fun p e => (q p e).2.1,Periods.of_slide fun p e => (q p e).2.2⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Endpoint

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

variable {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}

variable {E : Vec P T} {e M N : ℝ}

variable {d n : ℕ}

variable {δ : ℝ}

variable {bcut : P → Hom Sol Sol} {ξ : ℝ}

open Gevrey

/-- The hypotheses `Setup` for the coefficients of the displacement triple `X` with temperature `θ`:
`F = I + D X`, `G = D X_t`, `L = D X_tt` and `C = D (X_tt - (0,θ))`. -/
abbrev PreparedMixed (ι : Hom Plane P) (bcut : P → Hom Sol Sol) (r K B ξ : ℝ)
    (θ : Field P T) (X : Body P T) :=
  Setup ι bcut r K B ξ (frame ι X.1) (D ι X.2.1) (D ι X.2.2) (D ι (net θ X))

/-- The triple `V` solves the mixed Jacobi problem with coefficients `J = (F, F_t, F_tt)` and `C`,
force `E` and endpoint operators `bcut`. -/
abbrev Resolves (ι : Hom Plane P) (bcut : P → Hom Sol Sol) (ht : 0<T) (J : Tensor P T) (C : Mat P T)
    (E : Vec P T) (V : Body P T) :=
  Jacobi ι bcut ht J.1 J.2.1 J.2.2 C E V.1 V.2.1 V.2.2

/-- The linear solve in one Newton step: `W = U + V`, where `V` has finite energy and solves the
mixed Jacobi problem at the trial `X` with force `rhs ι θ X U E = -E - 𝓛 U`. -/
def TraceStep (ι : Hom Plane P) (bcut : P → Hom Sol Sol) (ht : 0<T) (θ : Field P T) (X U : Body P T)
    (E : Vec P T) (W : Body P T) :=
  ∃ V, W=U+V ∧
    Resolves ι bcut ht (frames ι X) (D ι (net θ X)) (rhs ι θ X U E) V ∧ FiniteBody ι V

/-- One complete Newton step from a trial `X` with defects `U`, `E`: for some `W` obtained by
`TraceStep`, the increment is `Z = F W`, the next flux defect is `U' = newFlux ι U W Z`, and the
next momentum error is `E' = newError ι Z`. -/
def Hop (ι : Hom Plane P) (bcut : P → Hom Sol Sol) (ht : 0<T) (θ : Field P T) (X U : Body P T)
    (E : Vec P T) (Z U' : Body P T) (E' : Vec P T) :=
  ∃ W, TraceStep ι bcut ht θ X U E W ∧ Z=actOn (frames ι X) W ∧
    U' = newFlux ι U W Z ∧ E' = newError ι Z

/-- Existence of one Newton correction. Let `X` be a trial with defects of energy size `e` at radius
`r`, let `PreparedMixed` hold, and let the operators `bcut` be `Γ`-periodic. Then there are `W` and
`Z` satisfying `Repair`, with energy bounds `wCost K · e` and `zCost K · e` at the same radius,
where `W` is obtained by `TraceStep`. -/
theorem resolve (h : Trial ι Γ ht θ X U E) (d : PreparedMixed ι bcut r K B ξ θ X)
    (per : ∀ w ∈ Γ, ∀ p, bcut (p+w) = bcut p)
    (k : Errors ι r e U E) :
    ∃ W Z, Repair ι Γ ht θ X U E W Z ∧
      BodyEnergy ι r (wCost K*e) W ∧ BodyEnergy ι r (zCost K*e) Z ∧
      TraceStep ι bcut ht θ X U E W := by
  have orig : Prepared ι r K B θ X := d.ready
  have b := k.rhs orig
  obtain ⟨v,w,a,j,l,m,n⟩ := d.inverse b
  obtain ⟨pv,pw,pa⟩ := d.periods per (h.repeatX.a.frame ι) (h.repeatX.b.D ι) (h.repeatX.c.D ι)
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
    (bw.act orig.coeff).mono (le_of_eq (by unfold zCost;ring))
  exact ⟨W,Z,⟨rfl,mw,mw.act (orig.changes ht),pw',pw'.act (h.repeatX.frames ι),
    h.fluxInit.add j.initial,
    div_solve ι k.flux.a.good l j.one,jac_solve j.pressure⟩,bw,bz,V,rfl,j,r,_,bv⟩

/-- One Newton step with estimates in a label space with mesh exponent `d`. At the radius `radius r
n`, with `0 < r ≤ 1` and `‖ι‖ ≤ M`, a trial with defects of size `e` satisfying `PreparedMixed` has
a correction `Z` such that `X + Z` is a trial. At the smaller radius `radius r (n+1)` the increment
has energy, supremum and derivative bounds `rateCost r K M d · (stride d)ⁿ · e`, and the defects
have size `rateCost r K M d · (stride d)ⁿ · e²`. At the radius `radius r n` the energy of `Z` is at
most `zCost K · e`. The step is recorded as a `Hop`. -/
theorem dense (h : Trial ι Γ ht θ X U E)
    (a : PreparedMixed ι bcut (radius r n) K B ξ θ X)
    (per : ∀ w ∈ Γ, ∀ p, bcut (p+w) = bcut p) (hr : 0<r) (l : r≤1)
    (D : Mesh ι Γ d) (k : ‖ι‖ ≤ M)
    (y : BodyEnergy ι (radius r n) A X) (v : Energy ι (radius r n) N θ)
    (b : Errors ι (radius r n) e U E) :
    ∃ Z V F, Trial ι Γ ht θ (X+Z) V F ∧
      Gain ι (radius r (n+1)) (rateCost r K M d * stride d^n * e) Z ∧
      Errors ι (radius r (n+1)) (rateCost r K M d * stride d^n * e^2) V F ∧
      BodyEnergy ι (radius r n) (zCost K*e) Z ∧ Hop ι bcut ht θ X U E Z V F := by
  obtain ⟨W,Z,c,f,g,p⟩ := resolve h a per b
  exact ⟨Z,_,_,c.update h y v b.flux.nice f.nice g,
    Gain.dense a.ready.one hr l k D c.repeatZ g b.nn,
    Errors.dense a.ready.one hr l k D h.repeatU c.repeatZ b f g,
    g,W,p,c.change,rfl,rfl⟩

/-- The hypotheses of the Newton iteration with mixed endpoint operators `bcut`: those of the
Dirichlet iteration (`Dense`), periodicity of the operators, and solvability of the mixed linear
problem at every state that the iteration can reach. -/
structure Run (ι : Hom Plane P) (bcut : P → Hom Sol Sol) (Γ : Set P) (ht : 0<T)
    (r K M e δ ξ : ℝ) (d : ℕ) (θ : Field P T) (X U : Body P T) (E : Vec P T) : Prop where
  /-- The trial `X` with defects `U`, `E` satisfies the hypotheses `Dense` of the iteration, with
  radius `r`, constant `K`, defect size `e` and rate `δ`. -/
  engine : Dense ι Γ ht r K M e δ d θ X U E
  /-- The operators `bcut` are invariant under translation of the label by every element of `Γ`. -/
  per : ∀ w ∈ Γ, ∀ p, bcut (p+w) = bcut p
  /-- For every `n` and every state `v` of the iteration after `n` steps, the hypotheses
  `PreparedMixed` hold at `X + v.z` with radius `sliceR r K n`, coefficient allowance `2 margin K`
  and operator allowance `ξ`. -/
  access : ∀ n (v : FrameStep ι Γ ht r K M e δ d θ X n),
    PreparedMixed ι bcut (sliceR r K n) K (margin K+margin K) ξ θ (X+v.z)

namespace Run

variable (a : Run ι bcut Γ ht r K M e δ ξ d θ X U E)

include a

/-- From every state `b` after `n` steps there is a state `b'` after `n + 1` steps such that `b'.z -
b.z` has energy bound `zCost K · debt e δ d n` at radius `sliceR r K n` and the passage from `b` to
`b'` is a `Hop` of the mixed Newton scheme. -/
theorem step (n : ℕ) (b : FrameStep ι Γ ht r K M e δ d θ X n) :
    ∃ b' : FrameStep ι Γ ht r K M e δ d θ X (n+1),
      BodyEnergy ι (sliceR r K n) (zCost K*debt e δ d n) (b'.z-b.z) ∧
      Hop ι bcut ht θ (X+b.z) b.u b.err (b'.z-b.z) b'.u b'.err := by
  have o := a.engine.base.one
  have hr := a.engine.base.rad
  have k := entryRadius_pos hr o
  have s := sliceR_pos hr o (n+1)
  have i := sliceR_pos hr o n
  have v : sliceR r K (n+1) < sliceR r K n := radius_decreases k n
  have q := sliceR_le hr o n
  obtain ⟨A,u⟩ := a.engine.energy
  obtain ⟨N,f⟩ := a.engine.heat
  have l := (u.shrink i q).add b.gain.energy
  obtain ⟨Z,V,F,j,g,t,y,z⟩ := dense b.trial (a.access n b) a.per k
    ((entryRadius_le hr o).trans a.engine.rad) a.engine.mesh a.engine.size l (f.shrink i q) b.errors
  have m := g.mono (debt_pay a.engine.nn a.engine.errors.nn a.engine.speed.le
      a.engine.fast d n)
  have w := (b.gain.shrink s v.le).add m
  rw [spent_next] at w
  refine ⟨⟨b.z+Z,V,F,?_,w,t.mono (debt_next a.engine.nn a.engine.errors.nn a.engine.speed.le
      a.engine.fast a.engine.small n)⟩,?_⟩
  · rw [← add_assoc];exact j
  · change BodyEnergy ι _ _ (b.z+Z-b.z) ∧ Hop ι bcut ht θ (X+b.z) b.u b.err (b.z+Z-b.z) V F
    rw [add_sub_cancel_left]
    exact ⟨y,z⟩

/-- A sequence of states of the iteration, starting with zero correction and obtained by choosing a
state from `Run.step` at every step. -/
def rounds : ∀ n, FrameStep ι Γ ht r K M e δ d θ X n :=
  Nat.rec a.engine.first (fun n b => (a.step n b).choose)

/-- The cumulative correction at step `0` is zero. -/
lemma rounds_zero : (a.rounds 0).z = 0 := rfl

/-- The flux defect at step `0` is the flux defect `U` of the given trial. -/
lemma rounds_flux : (a.rounds 0).u = U := rfl

/-- The momentum error at step `0` is the momentum error `E` of the given trial. -/
lemma rounds_error : (a.rounds 0).err = E := rfl

/-- The increment from step `n` to step `n + 1` has energy bound `zCost K · debt e δ d n` at radius
`sliceR r K n`. -/
lemma rounds_step (n : ℕ) : BodyEnergy ι (sliceR r K n) (zCost K*debt e δ d n)
    ((a.rounds (n+1)).z - (a.rounds n).z) := (a.step n (a.rounds n)).choose_spec.1

/-- The passage from step `n` to step `n + 1` of the chosen sequence is a `Hop` from the trial `X +
(rounds n).z`. -/
lemma rounds_hop (n : ℕ) :
    Hop ι bcut ht θ (X+(a.rounds n).z) (a.rounds n).u (a.rounds n).err
      ((a.rounds (n+1)).z-(a.rounds n).z) (a.rounds (n+1)).u (a.rounds (n+1)).err :=
  (a.step n (a.rounds n)).choose_spec.2

/-- Properties of a limit correction `Z` of the iteration `a`: it gives an exact solution, it is
bounded, and the chosen iterates converge to it at rate `δⁿ`. This is `Dense.Limit` for the states
`a.rounds` of the mixed problem. -/
abbrev Output (a : Run ι bcut Γ ht r K M e δ ξ d θ X U E) (Z : Body P T) : Prop :=
  a.engine.Limit a.rounds Z

/-- Every `Run` has a limit: there is a correction `Z` satisfying `Run.Output`. In particular `X +
Z` is an exact solution of the material equations. -/
theorem endpoint : ∃ Z, a.Output Z := a.engine.converge a.rounds a.rounds_zero a.rounds_step

end Run

end

end BoussinesqWholePlane.Fiber.CompactRepair

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open MeasureTheory Set Filter

open scoped RealInnerProductSpace

variable {A : Set Plane} (h : MeasurableSet A)

private def chop (x : H) : H := ((Lp.memLp x).indicator h.nullMeasurableSet).toLp _

private lemma chop_ae (x : H) : ⇑(chop h x) =ᵐ[volume] A.indicator x :=
  ((Lp.memLp x).indicator h.nullMeasurableSet).coeFn_toLp

private lemma chop_le (x : H) : ‖chop h x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [chop_ae h x] with y e
  rw [e]
  exact norm_indicator_le_norm_self _ _

private def chopL : H →ₗ[ℝ] H where
  toFun := chop h
  map_add' x y := by
    apply Lp.ext
    apply (chop_ae h _).trans
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    filter_upwards [chop_ae h x,chop_ae h y,Lp.coeFn_add x y] with t a b c
    by_cases k : t ∈ A
    · simp only [a,b,Pi.add_apply,indicator_of_mem k,c]
    · simp [a,b,k]
  map_smul' r x := by
    apply Lp.ext
    apply (chop_ae h _).trans
    rw [RingHom.id_apply]
    apply EventuallyEq.trans _ (Lp.coeFn_smul _ _).symm
    filter_upwards [chop_ae h x,Lp.coeFn_smul r x] with t a b
    by_cases k : t ∈ A <;> simp [a,b,k]

/-- For a measurable set `A` of the plane, multiplication of `L²` vector fields by the indicator
function of `A`, as a bounded operator. The result need not be solenoidal. This is not the time
restriction `Fiber.cut`. -/
def cut : Hom HV HV :=
  let L := (chopL h).mkContinuous 1 (fun x => by rw [one_mul]; exact chop_le h x)
  pack.comp ((L.comp left).prod (L.comp right))

/-- Almost everywhere, `cut h x` equals the field `x` on the set `A` and zero outside `A`. -/
lemma cut_ae (x : HV) : pos (cut h x) =ᵐ[volume] A.indicator (pos x) := by
  filter_upwards [chop_ae h x.fst,chop_ae h x.snd] with t a b
  change (chop h x.fst t,chop h x.snd t) = _
  by_cases k : t ∈ A <;> simp [a,b,k,pos]

/-- Multiplication by an indicator function does not increase the `L²` norm of a vector field. -/
lemma cut_restrict (x : HV) : ‖cut h x‖ ≤ ‖x‖ := by
  have i : ‖cut h x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (chop_le h x.fst) _)
      (pow_le_pow_left₀ (norm_nonneg _) (chop_le h x.snd) _)
  nlinarith only [i,norm_nonneg x]

/-- Multiplication by an indicator function is symmetric on `L²` vector fields. -/
lemma cut_symm (x y : HV) : ⟪cut h x,y⟫ = ⟪x,cut h y⟫ := by
  rw [(inner_plane _ _).2,(inner_plane x _).2]
  apply integral_congr_ae
  filter_upwards [cut_ae h x,cut_ae h y] with t a b
  by_cases k : t ∈ A <;> simp [a,b,k,pair]

end

end BoussinesqWholePlane.Fiber.CompactRepair

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open Endpoint MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s ξ M e δ : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {F G L C : Mat P T} {Γ Ω : Set P}
  {d n : ℕ} {b : P → Hom Sol Sol}
  {X U Z : Body P T} {θ : Field P T} {E : Vec P T}

open Classical in
/-- Relations between a set `Ω` of labels, operators `b p` on solenoidal fields and operators `cut
p` on all `L²` vector fields. On the fiber through `p` the relevant subset of the plane is `{y : p +
ι y ∈ Ω}`; fields in the range of `b p` vanish outside it, and `cut p` is multiplication by its
indicator function. -/
structure Mask (ι : Hom Plane P) (Ω : Set P) (b : P → Hom Sol Sol)
    (cut : P → Hom HV HV) : Prop where
  /-- Every `b p` is a contraction. -/
  norm : ∀ p z, ‖b p z‖ ≤ ‖z‖
  /-- For every `p` and `z`, the field `b p z` vanishes at almost every `y` with `p + ι y ∉ Ω`. -/
  van : ∀ p z, ∀ᵐ y ∂volume, p+ι y ∉ Ω → pos (b p z).val y = 0
  /-- For every `p` and `u`, at almost every `y` the field `cut p u` equals `u` if `p + ι y ∈ Ω` and
  zero otherwise. -/
  sharp : ∀ p u, ∀ᵐ y ∂volume, pos (cut p u) y =
    if p+ι y ∈ Ω then pos u y else 0
  /-- Every `cut p` is a contraction. -/
  restrict : ∀ p u, ‖cut p u‖ ≤ ‖u‖
  /-- Every `cut p` is symmetric. -/
  symm : ∀ p u v, ⟪cut p u,v⟫ = ⟪u,cut p v⟫

variable {cut : P → Hom HV HV}

/-- For a matrix `A` of bounded continuous functions and a solenoidal field `v`, the field
`restrictSol A v` equals `A(y) v(y)` at almost every `y`. -/
lemma point_matrix (A : Quad Coeff) (v : Sol) :
    pos (restrictSol A v) =ᵐ[volume] fun y => times (val A y) (pos v.val y) :=
  matrix_eq A v.val

/-- The representative of a difference of two `L²` vector fields is almost everywhere the difference
of their representatives. -/
lemma point_sub (v w : HV) : pos (v-w) =ᵐ[volume] pos v - pos w := by
  filter_upwards [Lp.coeFn_sub v.fst w.fst,Lp.coeFn_sub v.snd w.snd] with y h k
  exact Prod.ext h k

/-- Under `Mask`, multiplying a field `b p z` by a bounded continuous matrix gives a field that `cut
p` leaves unchanged. -/
lemma Mask.fix (h : Mask ι Ω b cut) (p : P) (A : Quad Coeff) (z : Sol) :
    cut p (restrictSol A (b p z)) = restrictSol A (b p z) := by
  apply pos_ext
  filter_upwards [h.sharp p (restrictSol A (b p z)),h.van p z,point_matrix A (b p z)] with y i j k
  rw [i]
  split
  · rfl
  · rename_i l
    rw [k,j l,times_zero]

/-- Under `Mask`, let `w(y) = H(y) v(y)` almost everywhere, where `v` is solenoidal and every entry
of the matrix `H(y)` is at most `1/1024` in absolute value when `p + ι y ∈ Ω`. Then `‖cut p w‖ ≤
‖cut p v‖/256`. -/
lemma Mask.local_bound (h : Mask ι Ω b cut) (p : P) (v : Sol) (w : HV) (H : Plane → Quad ℝ)
    (eq : pos w =ᵐ[volume] fun y => times (H y) (pos v.val y))
    (small : ∀ y, p+ι y ∈ Ω → ‖H y‖ ≤ 1/1024) :
    ‖cut p w‖ ≤ ‖cut p v.val‖ / 256 := by
  rw [div_eq_inv_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mass,mass,← integral_const_mul]
  refine integral_mono_ae (inner_plane _ _).1 ((inner_plane _ _).1.const_mul _) ?_
  filter_upwards [h.sharp p w,h.sharp p v.val,eq] with y i j k
  change pair (pos (cut p w) y) (pos (cut p w) y) ≤
    (256:ℝ)⁻¹^2 * pair (pos (cut p v.val) y) (pos (cut p v.val) y)
  rw [i,j,k]
  split
  · rename_i e
    exact (le_abs_self _).trans ((form_le (small y e) (small y e) _).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonnegative _)))
  · simp [pair]

/-- Pointwise conditions on the coefficient fields `F`, `G = F_t`, `L = F_tt`, `C` on a set `Ω` of
labels, with a bound `m`. The matrix norm is the maximum of the absolute values of the entries. -/
structure Quiet (Ω : Set P) (ht : 0<T) (m : ℝ) (F G L C : Mat P T) : Prop where
  /-- At time `0` the matrix `F` is the identity at every label, also outside `Ω`. -/
  init : ∀ p, entries F p (start ht) = unit
  /-- At labels in `Ω`, `L = C` at all times. For the coefficients of a displacement triple `X` this
  means `D X_tt = D (X_tt - (0,θ))`, that is, the label gradient of the temperature vanishes on
  `Ω`. -/
  flat : ∀ p ∈ Ω, ∀ t, entries L p t = entries C p t
  /-- At labels in `Ω`, `‖F - I‖ ≤ m` at all times. -/
  near : ∀ p ∈ Ω, ∀ t, ‖entries F p t - unit‖ ≤ m
  /-- At labels in `Ω`, `‖G‖ ≤ m` at all times. -/
  slow : ∀ p ∈ Ω, ∀ t, ‖entries G p t‖ ≤ m
  /-- At labels in `Ω`, `‖C‖ ≤ m` at all times. -/
  press : ∀ p ∈ Ω, ∀ t, ‖entries C p t‖ ≤ m

/-- If the coefficients are `Quiet` on `Ω` with bound `A ≤ 1/1024`, `T ≤ 1`, and the operators
satisfy `Mask` for `Ω`, then for every family `D` of Jacobi data that represents the coefficients on
the fibers, the hypotheses `Mixed.Exterior (D p) (b p)` of the mixed problem hold at every label
`p`. -/
theorem Quiet.exterior (h : Quiet Ω ht A F G L C) (small : A ≤ 1/1024)
    (a : Mask ι Ω b cut) (short : T ≤ 1)
    (D : P → Data Sol HV T K) (q : ModelFor ι F G L C D) (p : P) :
    Mixed.Exterior (D p) (b p) := by
  obtain ⟨U,V,W,Z,f,g,l,c,m⟩ := q.view
  have start_eq (u : Sol) : (D p).F 0 u = u.val := by
    rw [show (D p).F 0 = _ from m.f p (start ht)]
    apply pos_ext
    filter_upwards [point_matrix (U p (start ht)) u] with y i
    rw [i,f,h.init,unit_times]
  apply Mixed.Outside.exterior (cut:=cut p)
  refine ⟨short,a.norm p,a.restrict p,a.symm p,fun u v => ?_,?_,?_,?_,?_,?_⟩
  · rw [start_eq,start_eq];rfl
  · intro t ht' z
    let s : Time T := ⟨t,ht'⟩
    rw [show (D p).F t = _ from m.f p s,show (D p).G t = _ from m.g p s,
      show (D p).H t = _ from m.l p s]
    exact ⟨a.fix p _ _,a.fix p _ _,a.fix p _ _⟩
  · intro t ht' z
    let s : Time T := ⟨t,ht'⟩
    rw [show (D p).H t = _ from m.l p s,show (D p).C t = _ from m.c p s]
    apply pos_ext
    filter_upwards [point_matrix (W p s) (b p z),point_matrix (Z p s) (b p z),
      a.van p z] with y i j k
    rw [i,j,l,c]
    by_cases r : p+ι y ∈ Ω
    · rw [h.flat _ r]
    · rw [k r,times_zero,times_zero]
  · intro t ht' u
    let s : Time T := ⟨t,ht'⟩
    rw [start_eq,← map_sub,show (D p).F t = _ from m.f p s]
    apply le_trans _ (show ‖cut p u.val‖/256 ≤ ‖cut p u.val‖/2 from by
      linarith only [norm_nonneg (cut p u.val)])
    apply a.local_bound p u _ (fun y => val (U p s) y - unit)
    · filter_upwards [point_sub (restrictSol (U p s) u) u.val,point_matrix (U p s) u] with y i j
      rw [i,Pi.sub_apply,j,sub_times,unit_times]
    · intro y i;rw [f];exact (h.near _ i s).trans small
  · intro t ht' u
    let s : Time T := ⟨t,ht'⟩
    rw [start_eq,show (D p).G t = _ from m.g p s]
    exact a.local_bound p u _ _ (point_matrix _ u)
      (fun y i => by rw [g];exact (h.slow _ i s).trans small)
  · intro t ht' u
    let s : Time T := ⟨t,ht'⟩
    rw [start_eq,show (D p).C t = _ from m.c p s]
    exact a.local_bound p u _ _ (point_matrix _ u)
      (fun y i => by rw [c];exact (h.press _ i s).trans small)

/-- The conditions `Quiet` for the coefficients of a displacement triple `X` with temperature `θ`:
at time `0` the deformation gradient is the identity, and on `Ω` the matrices `D X`, `D X_t` and `D
(X_tt - (0,θ))` have entries at most `m` in absolute value and the label gradient of `θ`
vanishes. -/
abbrev Calm (ι : Hom Plane P) (Ω : Set P) (ht : 0<T) (m : ℝ) (θ : Field P T) (X : Body P T) :=
  Quiet Ω ht m (frame ι X.1) (D ι X.2.1) (D ι X.2.2) (D ι (net θ X))

/-- If the smooth vector field `x` vanishes at time `0`, then `I + D x` is the identity matrix at
time `0` at every label. -/
lemma frame_init {x : Vec P T} (i : Vanishes x (start ht)) (a : Good x) (p : P) :
    entries (frame ι x) p (start ht) = unit := by
    simp only [entries,spot,frame,unit,D,grad,dx,dy,Prod.fst_add,Prod.snd_add,
      Pi.add_apply,add_apply,i.fst.col a.x (ι ex) p,i.fst.col a.x (ι ey) p,
      i.snd.col a.y (ι ex) p,i.snd.col a.y (ι ey) p,add_zero]
    rfl

/-- Stability of `Calm`: if it holds for `X` on `Ω` with bound `A`, the label derivatives of `Z`,
`Z_t`, `Z_tt` have supremum bound `B`, and `X + Z` vanishes at time `0`, then it holds for `X + Z`
on `Ω` with bound `A + B` and the same temperature. The triples `X`, `Z` and the temperature are
assumed smooth. -/
lemma perturb (h : Calm ι Ω ht A θ X) (x : Nice X) (heat : Reg θ)
    (z : Nice Z) (g : TensorSup ι s B (jetD ι Z))
    (i : Vanishes (X+Z).1 (start ht)) : Calm ι Ω ht (A+B) θ (X+Z) := by
  have q : Good (net θ X) := x.c.sub ⟨contDiff_const,heat⟩
  have m : D ι (net θ (X+Z)) = D ι (net θ X) + D ι Z.2.2 := by
    rw [net_add,D_add ι q z.c]
  have eq := frames_add ι x z
  have eqf : Fiber.frame ι (X+Z).1 = Fiber.frame ι X.1 + D ι Z.1 := congrArg Prod.fst eq
  have eqg : D ι (X+Z).2.1 = D ι X.2.1 + D ι Z.2.1 := congrArg (fun v => v.2.1) eq
  have eql : D ι (X+Z).2.2 = D ι X.2.2 + D ι Z.2.2 := congrArg (fun v => v.2.2) eq
  constructor
  · intro p
    have a : Good (X+Z).1 := x.a.add z.a
    exact frame_init i a p
  · intro p u t;rw [eql,m,entries_add,entries_add,h.flat p u t]
  · intro p u t
    rw [eqf,entries_add,add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (h.near p u t) (g.a.entries p t))
  · intro p u t;rw [eqg,entries_add]
    exact (norm_add_le _ _).trans (add_le_add (h.slow p u t) (g.b.entries p t))
  · intro p u t;rw [m,entries_add]
    exact (norm_add_le _ _).trans (add_le_add (h.press p u t) (g.c.entries p t))

/-- The number `128 margin K = 1/(6000 K¹⁵)`: the bound allowed for the positive-order Gevrey sums
of the endpoint operators in the mixed Newton scheme. It satisfies `6000 K¹⁵ · allowance K = 1` for
`K ≥ 1`. -/
def allowance (K : ℝ) := 128 * margin K

/-- Construction of a mixed Newton iteration from conditions on the trial. Assume the hypotheses
`Dense` of the Dirichlet iteration for the trial `X`, `T ≤ 1/8`, and `Calm` for `X` on a set `Ω` of
labels with a bound `A` such that `A + margin K ≤ 1/1024`. Let the operators `b p` be self-adjoint
contractions whose values vanish outside `Ω` (whose fiber sections are measurable), translation
covariant, `Γ`-periodic, and with positive-order Gevrey sums at most `allowance K` at radius
`entryRadius r K`. Then `Run` holds with `ξ = allowance K`. The smallness conditions at the later
iterates follow from those at `X`, since the accumulated correction changes the coefficients by at
most `margin K`. -/
theorem certify (a : Dense ι Γ ht r K M e δ d θ X U E)
    (h : Calm ι Ω ht A θ X) (gap : A + margin K ≤ 1/1024) (short : T ≤ 1/8)
    (meas : ∀ p : P, MeasurableSet {y : Plane | p+ι y ∈ Ω})
    (norm : ∀ p z, ‖b p z‖ ≤ ‖z‖)
    (van : ∀ p z, ∀ᵐ y ∂volume, p+ι y ∉ Ω → pos (b p z).val y = 0)
    (sh : ∀ p, adjoint (b p) = b p)
    (high : High (entryRadius r K) (allowance K) b)
    (move : Covaries ι b) (per : ∀ w ∈ Γ, ∀ p, b (p+w) = b p) :
    Run ι b Γ ht r K M e δ (allowance K) d θ X U E := by
  have mask : Mask ι Ω b (fun p => CompactRepair.cut (meas p)) := by
    refine ⟨norm,van,?_,fun p => cut_restrict (meas p),fun p => cut_symm (meas p)⟩
    intro p u
    filter_upwards [cut_ae (meas p) u] with y i
    rw [i]
    by_cases j : p+ι y ∈ Ω <;> simp [indicator,j]
  refine ⟨a,per,?_⟩
  intro n v
  have o := a.base.one
  have k := zero_lt_one.trans_le o
  have hp : 0 < allowance K := mul_pos (by norm_num) (margin_pos o)
  have hs : 6000*K^15*allowance K ≤ 1 := by
    unfold allowance margin
    apply le_of_eq
    field_simp
    ring
  have i := sliceR_pos a.base.rad o n
  have y := high.reduce i (radius_le (entryRadius_pos a.base.rad o) n)
  have star : (fun p => adjoint (b p)) = b := funext sh
  have z := v.gain.mono ((spent_le a.charge_nn n).trans a.limit)
  have q := perturb h a.energy.choose_spec.nice a.heat.choose_spec.smooth
    z.energy.nice z.der v.trial.init
  exact ⟨a.prepared v,short,hp,hs,by unfold allowance;exact le_of_eq (by ring),
    y,by rw [star];exact y,move,q.exterior gap mask (by linarith only [short])⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair
