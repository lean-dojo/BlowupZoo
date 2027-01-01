/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.MixedNewton

/-!
# Curl at labels far from the core

Two facts about the curl at a material label. First, if the label gradient of the temperature
vanishes at the label, the transported curl is constant in time (`Exterior.conserved`,
`Slice.transported`). Second, if the endpoint operator fixes all solenoidal fields supported near
the label, the mixed Newton iteration does not change the initial curl there
(`Run.Output.preserve`).

For the second fact, compactly supported stream functions detect the pointwise curl of a smooth
field (`detect_rot`, `FixesNear.detects`), such fields are orthogonal to the initial velocity of a
mixed Jacobi solution (`fixed_test`), and the resulting identity passes through each step
(`Hop.propagate`) and to the limit (`Run.Output.initial_rot`). The curl is counterclockwise here,
`∂₁v₂ - ∂₂v₁`.
-/

namespace BoussinesqWholePlane.Fiber.Exterior

noncomputable section

open Endpoint

open scoped ContDiff

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T r A B K : ℝ} {ht : 0 < T} {ι : Hom Plane P}
  {Γ : Set P} {θ : Field P T} {X : Body P T}

/-- For `2 × 2` matrices `F`, `G` over a commutative ring, stored by rows, the number `N₂₁ - N₁₂`
with `N = spatial F G = G · adj F`. If `det F = 1`, `F` is a deformation gradient and `G` the label
gradient of the velocity, then `N` is the physical velocity gradient and `skew F G` is the
counterclockwise curl `∂₁v₂ - ∂₂v₁` in physical space. -/
def skew {R : Type*} [CommRing R] (F G : Quad R) :=
  (spatial F G).2.1 - (spatial F G).1.2

/-- Explicitly, `skew F G = (G₂₁ F₂₂ - G₂₂ F₂₁) + (G₁₁ F₁₂ - G₁₂ F₁₁)`, which is the `(1,2)` entry
minus the `(2,1)` entry of `Gᵀ F`. -/
lemma skew_formula {R : Type*} [CommRing R] (F G : Quad R) :
    skew F G = (G.2.1 * F.2.2 - G.2.2 * F.2.1) +
      (G.1.1 * F.1.2 - G.1.2 * F.1.1) := by
  simp only [skew, spatial, product, times, cof, turn, pair]
  ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If the matrix field `G` is the time derivative of `F` and `L` is the time derivative of `G`
(entrywise, in integral form), then `skew F L` is the time derivative of `skew F G`. The
contribution of the derivative of `F` is `skew G G`, which is zero. -/
lemma skew_step {F G L : Mat P T} (a : Evolves ht F G) (b : Evolves ht G L) :
    Step ht (skew F G) (skew F L) := by
  rw [skew_formula, skew_formula]
  have j := ((b.y.x.mul a.y.y).sub (b.y.y.mul a.y.x)).add
    ((b.x.x.mul a.x.y).sub (b.x.y.mul a.x.x))
  convert j using 1
  ring

/-- The transported curl of the displacement triple `X = (X, X_t, X_tt)`: the field `skew (I + D X)
(D X_t)` on `P × [0,T]`. When `det (I + D X) = 1` it is the counterclockwise curl of the velocity in
physical space, evaluated at the moved label. -/
def omega (ι : Hom Plane P) (X : Body P T) : Field P T :=
  skew (frame ι X.1) (D ι X.2.1)

/-- The part `skew (D X) (D X_t)` of the transported curl that is quadratic in the displacement
triple `X`. -/
def remainder (ι : Hom Plane P) (X : Body P T) : Field P T :=
  skew (D ι X.1) (D ι X.2.1)

/-- The transported curl is the label curl of the velocity plus the quadratic part: `omega ι X = rot
ι X_t + remainder ι X`, where `rot ι x = ∂₁x₂ - ∂₂x₁` along `ι`. -/
lemma split (ι : Hom Plane P) (X : Body P T) :
    omega ι X = rot ι X.2.1 + remainder ι X := by
  simp only [omega, remainder, skew_formula, frame, unit, D, grad, rot,
    Prod.fst_add, Prod.snd_add]
  ring

/-- For an exact solution `X` of the material equations whose components are smooth, the transported
curl at time `0` equals the label curl `rot ι X_t` at time `0`, at every label `p`, because the
displacement vanishes at time `0`. -/
lemma initial (h : Exact ι Γ ht θ X) (b : Nice X) (p : P) :
    omega ι X p (start ht) = rot ι X.2.1 p (start ht) := by
  have a := h.init.fst.col b.a.x (ι ex) p
  have c := h.init.fst.col b.a.x (ι ey) p
  have d := h.init.snd.col b.a.y (ι ex) p
  have e := h.init.snd.col b.a.y (ι ey) p
  simp only [split, remainder, skew_formula, D, grad, dx, dy, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply, add_apply, sub_apply, mul_apply,
    a, c, d, e, mul_zero, sub_zero, add_zero]

/-- Let `X` be an exact solution of the material equations with temperature `θ`, with multiplier
bounds on its stored coefficients and energy bounds on `X` and `θ`. If both derivatives `∂₁θ` and
`∂₂θ` along `ι` vanish at the label `p` (for all times), then the transported curl at `p` is
constant: at every time `t ∈ [0,T]` it equals the label curl of the initial velocity, `omega ι X p t
= rot ι X_t p 0`. The proof combines `skew_step` with the symmetry of the matrix `D (X_tt - (0,θ)) ·
adj (I + D X)`, the negative pressure Hessian in physical space (`Exact.aligned`). -/
theorem conserved (h : Exact ι Γ ht θ X) (q : Stored ι r A θ X)
    (b : BodyEnergy ι r B X) (c : Energy ι r K θ) (p : P)
    (hx : dx ι θ p = 0) (hy : dy ι θ p = 0) (t : Time T) :
    omega ι X p t = rot ι X.2.1 p (start ht) := by
  have j := h.path.frames b.nice ι
  have a := skew_step j.pos j.vel p
  have m : skew (frame ι X.1) (D ι (net θ X)) = 0 :=
    sub_eq_zero.mpr (h.aligned q b c)
  have e := congrFun m p
  have g : Good (forcing θ) := ⟨contDiff_const,c.smooth⟩
  rw [net, D_sub ι b.nice.c g, skew_formula] at e
  simp only [forcing, D, grad, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply, Pi.zero_apply, hx, hy, show dx ι (0 : Field P T) = 0 from col_zero _,
    show dy ι (0 : Field P T) = 0 from col_zero _, sub_zero] at e
  have z : skew (frame ι X.1) (D ι X.2.2) p = 0 := by
    rw [skew_formula]
    exact e
  change Rate ht (omega ι X p) (skew (frame ι X.1) (D ι X.2.2) p) at a
  rw [z] at a
  rw [← initial h b.nice p]
  have eq := (a t).trans (Rate.zero (E:=ℝ) ht t).symm
  exact sub_eq_zero.mp (eq.trans (sub_self (0:ℝ)))

end

end BoussinesqWholePlane.Fiber.Exterior

namespace BoussinesqWholePlane.Fiber.CompactRepair.Initial

noncomputable section

open Endpoint Filter Topology

open scoped ContDiff

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T r : ℝ} {ht : 0 < T} {ι : Hom Plane P}
  {X U W V Z : Body P T} {t s : Time T} {p : P}

/-- If the displacement `Z` is smooth in the label and vanishes at time `t`, then the first time
derivative of the quadratic flux `(Z₁ ∂₂Z₂, -(Z₁ ∂₁Z₂))` also vanishes at time `t`. Nothing is
assumed about the velocity slot of the triple at that time. -/
lemma jetFlux_slope (ι : Hom Plane P) (z : Vanishes Z.1 t) (a : Good Z.1) :
    Vanishes (jetFlux ι Z).2.1 t :=
  Vanishes.mk (((z.snd.col a.y (ι ey)).mul _).add (z.fst.mul' _))
    (((z.snd.col a.y (ι ex)).mul _).add (z.fst.mul' _)).neg

/-- If the displacement slots of `U`, `W` and `Z` vanish at time `t`, and those of `U` and `Z` are
smooth, then the area-defect flux `newFlux ι U W Z = (div U) W - 𝒥(Z)` obtained after a Newton
correction vanishes at time `t` together with its first time derivative. The velocity of `U` at time
`t` need not vanish. -/
theorem newFlux_initial (ι : Hom Plane P) (u : Vanishes U.1 t) (w : Vanishes W.1 t)
    (z : Vanishes Z.1 t) (a : Good U.1) (b : Good Z.1) :
    Vanishes (newFlux ι U W Z).1 t ∧ Vanishes (newFlux ι U W Z).2.1 t := by
  have h : Gone (div ι U.1) t := (u.fst.col a.x (ι ex)).add (u.snd.col a.y (ι ey))
  have v : Vanishes (jetBy (jetDiv ι U) W).2.1 t :=
    Vanishes.mk ((w.fst.mul _).add (h.mul' _)) ((w.snd.mul _).add (h.mul' _))
  exact ⟨(w.byScalar _).sub (z.flux ι),v.sub (jetFlux_slope ι z b)⟩

/-- If two smooth vector fields `x` and `y` agree as functions of the label when `x` is taken at
time `t` and `y` at time `s`, then their label curls agree at these times: `rot ι x p t = rot ι y p
s` for every label `p`. The two times may be different. -/
lemma rot_slice {x y : Vec P T} (ι : Hom Plane P) (a : Good x) (b : Good y)
    (u : ∀ q, spot x q t = spot y q s) (p : P) :
    rot ι x p t = rot ι y p s := by
  have equal {f g : Field P T} (d : Reg f) (e : Reg g) (v : P)
      (w : ∀ q, f q t = g q s) : column v f p t = column v g p s := by
    have j : ⇑(timeEval t) ∘ f = ⇑(timeEval s) ∘ g := funext w
    have h := column_map d (timeEval t) v
    rw [j, column_map e (timeEval s) v] at h
    exact congrFun h.symm p
  exact congrArg₂ (· - ·) (equal a.y b.y (ι ex) fun q => congrArg Prod.snd (u q))
    (equal a.x b.x (ι ey) fun q => congrArg Prod.fst (u q))

/-- Let the displacement of `X`, the flux `U` and its first time derivative, and the position of `V`
all vanish at time `t`, with the displacement of `X` smooth. Then the velocity of the increment `(I
+ D X)(U + V)` at time `t` equals the velocity of `V` at time `t`, at every label. -/
lemma initial_velocity (ι : Hom Plane P) (x : Vanishes X.1 t) (a : Good X.1)
    (u : Vanishes U.1 t) (d : Vanishes U.2.1 t) (v : Vanishes V.1 t) (q : P) :
    spot (actOn (frames ι X) (U + V)).2.1 q t = spot V.2.1 q t := by
  have e : entries (frame ι X.1) q t = unit := by
    simp only [entries,spot,frame,unit,D,grad,dx,dy,Prod.fst_add,Prod.snd_add,
      Pi.add_apply,add_apply,x.fst.col a.x (ι ex) q,x.fst.col a.x (ι ey) q,
      x.snd.col a.y (ι ex) q,x.snd.col a.y (ι ey) q,add_zero]
    rfl
  change times (entries (D ι X.2.1) q t) (spot U.1 q t + spot V.1 q t) +
    times (entries (frame ι X.1) q t) (spot U.2.1 q t + spot V.2.1 q t) = _
  rw [e, u q, v q, d q, zero_add, zero_add, times_zero, unit_times, zero_add]

/-- Invariant of a Newton iterate at the label `p`, for the displacement triple `X` and its
area-defect flux `U`: at time `0` the displacement, the flux and the first time derivative of the
flux vanish at all labels, and the label curl of the velocity of `X` at `p` has the prescribed value
`Ω`. It is preserved by the Newton steps (`Hop.propagate`). -/
structure State (ι : Hom Plane P) (p : P) (ht : 0 < T) (Ω : ℝ) (X U : Body P T) : Prop where
  /-- The displacement `X` vanishes at time `0` for every label. -/
  init : Vanishes X.1 (start ht)
  /-- The area-defect flux `U` vanishes at time `0` for every label. -/
  flux : Vanishes U.1 (start ht)
  /-- The first time derivative of the area-defect flux `U` vanishes at time `0` for every label. -/
  slope : Vanishes U.2.1 (start ht)
  /-- The label curl `∂₁v₂ - ∂₂v₁` of the velocity `v = X_t` at the label `p` and time `0` equals
  `Ω`. -/
  curl : rot ι X.2.1 p (start ht) = Ω

variable {Ω : ℝ}

/-- If the triples `m i` converge to `X` in the sense of `Near` (energy class at radius `r`, with
rates tending to zero) and the label curl of the velocity of every `m i` at `(p,t)` equals `Ω`, then
the label curl of the velocity of `X` at `(p,t)` equals `Ω`. -/
lemma curl_limit {a : ℕ → ℝ} {m : ℕ → Body P T} (d : Near ι r a m X)
    (h : ∀ i, rot ι (m i).2.1 p t = Ω) : rot ι X.2.1 p t = Ω := by
  have hr := d.rad
  have g := scalar_zero d.decay (dCost r (r/2) ‖ι‖)
  have q (i : ℕ) : MatrixBound ι (r/2) (dCost r (r/2) ‖ι‖*a i)
      (D ι X.2.1-D ι (m i).2.1) := by
    rw [←D_sub ι d.nice.b (d.approx i).b]
    exact (d.diff i).b.der (by positivity) (by linarith) le_rfl
  have x : Point (fun i => dx ι (m i).2.1.2) (dx ι X.2.1.2) :=
    Point.mult g fun i => (q i).y.x
  have y : Point (fun i => dy ι (m i).2.1.1) (dy ι X.2.1.1) :=
    Point.mult g fun i => (q i).x.y
  exact tendsto_nhds_unique_of_eventuallyEq ((x.sub y).eval p t) tendsto_const_nhds
    (Eventually.of_forall h)

variable {S : Set P} {ρ : Clock T} {A M H l e : ℝ} {β : P → ℝ} {d : Beam ht M H l β}
  {θ f : Field P T} {n : Plane} {w : 0 < e} {u v : Field (P × ℝ) T}

/-- Let `X` have displacement zero at time `0` and a smooth velocity, and insert the oscillation
`sound` of a beam `d`, carrier `n`, positive amplitude `e`, cutoff `f` and profiles `u`, `v`,
assumed to have some weighted size `A` (`Size`). Then for every `δ`, every label `p` and every value
`z` of the added angle, the trial path `X + δ Y` and its flux defect satisfy `State` at `(p,z)` for
the embedding `tower ι n δ`, with `Ω` equal to the initial label curl of `X` at `p`. Thus the
displacement, the flux and the slope of the flux start from zero and the inserted wave does not
change the initial curl. It uses that the amplitude jet of the beam starts with zero value and zero
slope. -/
theorem sound_start (s : (sound d ι θ X n w f u v).Size S ρ r A)
    (x : Vanishes X.1 (start ht)) (a : Good X.2.1) (p : P) (z δ : ℝ) :
    State (tower ι n δ) (p,z) ht (rot ι X.2.1 p (start ht))
      ((sound d ι θ X n w f u v).path X δ) ((sound d ι θ X n w f u v).defect ι δ) := by
  let m := tone d (frames ι X) (D ι (net θ X)) n w f
  let σ := m.emit u v
  have h : Ends ht false m.c := d.hit_ends w (e • f)
  have c : Gone m.c.2.1 (start ht) := h.other
  have y : Vanishes m.y.1 (start ht) := Vanishes.mk (h.init.mul' _) (h.init.mul' _)
  have dy : Vanishes m.y.2.1 (start ht) :=
    Vanishes.mk ((c.mul' _).add (h.init.mul' _)) ((c.mul' _).add (h.init.mul' _))
  have b : Gone m.crossing.2.1 (start ht) := (y.snd.mul _).add (y.fst.mul' _)
  have g : Gone m.crossing.1 (start ht) := y.snd.mul _
  have j : Gone σ.flow.2.1 (start ht) := (c.up.mul v).sub (b.up.mul (halfSq u))
  have k : Gone σ.flow.1 (start ht) := (h.init.up.mul v).sub (g.up.mul (halfSq u))
  have q : Vanishes σ.y.1 (start ht) := y.up.byScalar u
  have r' : Vanishes σ.y.2.1 (start ht) := dy.up.byScalar u
  refine ⟨x.up.add (q.scale δ), ((k.stream s.flow.reg.a _).sub (q.flux _)).scale _,
    ((j.stream s.flow.reg.b (still ι)).sub (jetFlux_slope (still ι) q s.y.reg.a)).scale _,?_⟩
  have e' : ∀ q, spot (σ.path X δ).2.1 q (start ht) = spot (upV X.2.1) q (start ht) := by
    intro q'
    change spot (upV X.2.1) q' (start ht) + spot (δ • σ.y.2.1) q' (start ht) = _
    rw [r'.scale δ q',add_zero]
  refine (rot_slice (tower ι n δ) (a.up.add (s.y.reg.b.scale δ)) a.up e' (p,z)).trans ?_
  change (D (tower ι n δ) (upV X.2.1)).2.1 (p,z) (start ht) -
    (D (tower ι n δ) (upV X.2.1)).1.2 (p,z) (start ht) = _
  rw [tower,D_up ι _ a]
  rfl

end

end BoussinesqWholePlane.Fiber.CompactRepair.Initial

namespace BoussinesqWholePlane.Fiber.CompactRepair.Slice

noncomputable section

open Endpoint Filter Topology Metric

section Stage

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T r A B K : ℝ} {ht : 0 < T} {ι : Hom Plane P}
  {Γ : Set P} {θ : Field P T} {X : Body P T} {p : P}

/-- At a label `p` where `∂₁θ` and `∂₂θ` vanish for all times, the counterclockwise curl `M₂₁ - M₁₂`
of the physical velocity gradient `M = F_t · adj F` of the exact solution `X` equals, at every time
`t ∈ [0,T]`, the label curl of the initial velocity at `p`. The hypotheses are those of
`Exterior.conserved`: exactness, multiplier bounds on the stored coefficients and energy bounds on
`X` and `θ`. -/
theorem transported (h : Exact ι Γ ht θ X) (q : Stored ι r A θ X)
    (b : BodyEnergy ι r B X) (c : Energy ι r K θ)
    (hx : dx ι θ p = 0) (hy : dy ι θ p = 0) (t : Time T) :
    Vortex.spin (atPath ι θ X p t).M = rot ι X.2.1 p (start ht) :=
  Exterior.conserved h q b c p hx hy t

end Stage

end

end BoussinesqWholePlane.Fiber.CompactRepair.Slice

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open Endpoint MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K r e M δ ξ Ω : ℝ} {ht : 0 < T} {ι : Hom Plane P} {Γ : Set P}
  {bcut : P → Hom Sol Sol} {p : P} {d : ℕ}
  {X U U' Z : Body P T} {θ : Field P T} {E E' : Vec P T}
  {F G L C : Mat P T} {x y z : Vec P T}

/-- The fields fixed by `b b*` detect the curl at the label `p` and time `t`: if `f` is a smooth
vector field whose restriction to the fiber through `p` at time `t` is a solenoidal field `w` in
`L²`, and `w` is orthogonal to every solenoidal `k` with `b b* k = k`, then the label curl `rot ι f`
vanishes at `(p,t)`. The condition involves only the operator `b` and the embedding `ι`, not a
solution. -/
def DetectsCurl (ι : Hom Plane P) (b : Hom Sol Sol) (p : P) (t : Time T) : Prop :=
  ∀ (f : Vec P T), Good f → ∀ w : Sol, Realizes ι f p t w.val →
    (∀ k : Sol, b (adjoint b k) = k → ⟪w,k⟫ = 0) → rot ι f p t = 0

/-- In a mixed trace for `b`, the initial velocity is orthogonal to every vector `k` with `b b* k =
k`. Indeed, pairing the endpoint condition with such a `k` cancels the final position. -/
theorem fixed_test {b : Hom Sol Sol} {v w a : Path T Sol}
    (h : Mixed.Trace ht b v w a) (k : Sol) (e : b (adjoint b k) = k) :
    ⟪w (start ht),k⟫ = 0 := by
  have eq (x : Sol) : ⟪b (adjoint b x),k⟫ = ⟪x,k⟫ := by
    rw [← adjoint_inner_right b,adjoint_inner_left,e]
  have j := congrArg (fun l : Sol => ⟪l,k⟫) h.terminal
  simp only [inner_sub_left,eq,real_inner_smul_left,sub_self] at j
  exact (mul_eq_zero.mp j.symm).resolve_left ht.ne'

/-- If `(x,y,z)` solves the mixed Jacobi problem, `y` is smooth, and the operator `bcut p` detects
the curl at the label `p` and time `0`, then the label curl of the velocity `y` vanishes at `p` at
time `0`. -/
theorem Jacobi.initial_rot (h : Jacobi ι bcut ht F G L C E x y z)
    (c : DetectsCurl ι (bcut p) p (start ht)) (m : Good y) :
    rot ι y p (start ht) = 0 := by
  obtain ⟨Q,W,R,_,w,_,t⟩ := h.traces
  exact c y m (W p (start ht)) (w p (start ht)) (fixed_test (t p))

/-- One Newton step preserves the invariant `Initial.State` at the label `p` when `bcut p` detects
the curl at `p` and time `0`: if `X` with flux defect `U` satisfies it with curl value `Ω`, then so
does `X + Z` with the next flux defect `U'`. Smoothness of `X`, `Z` and of the first slot of `U` is
assumed. -/
theorem Hop.propagate (h : Hop ι bcut ht θ X U E Z U' E')
    (c : DetectsCurl ι (bcut p) p (start ht))
    (i : Initial.State ι p ht Ω X U) (a : Nice X) (m : Good U.1) (j : Nice Z) :
    Initial.State ι p ht Ω (X+Z) U' := by
  obtain ⟨W,⟨V,w,l,_,_,v⟩,z,f,_⟩ := h
  subst W U'
  have g : Vanishes (U+V).1 (start ht) := i.flux.add l.initial
  have hZ : Vanishes Z.1 (start ht) := by rw [z,actOn_first]; exact g.times _
  have eq : ∀ q, spot Z.2.1 q (start ht) = spot V.2.1 q (start ht) := by
    rw [z]
    exact Initial.initial_velocity ι i.init a.a i.flux i.slope l.initial
  have t := Initial.newFlux_initial ι i.flux g hZ m j.a
  refine ⟨i.init.add hZ,t.1,t.2,?_⟩
  have u := (Initial.rot_slice ι j.b v.nice.b eq p).trans (l.initial_rot c v.nice.b)
  change rot ι (X.2.1+Z.2.1) p _ = _
  have q : rot ι (X.2.1+Z.2.1) = rot ι X.2.1 + rot ι Z.2.1 := by
    simp only [rot,dx,dy,Prod.fst_add,Prod.snd_add,col_add _ a.b.x j.b.x,col_add _ a.b.y j.b.y]
    abel
  rw [q,Pi.add_apply,add_apply,u,add_zero,i.curl]

namespace Run

variable {a : Run ι bcut Γ ht r K M e δ ξ d θ X U E}

/-- If the trial `X` with flux defect `U` satisfies `Initial.State` at the label `p` with value `Ω`,
and `bcut p` detects the curl at `p` and time `0`, then every iterate `X + (rounds n).z` with its
flux defect satisfies it with the same value. -/
theorem rounds_initial (a : Run ι bcut Γ ht r K M e δ ξ d θ X U E)
    (c : DetectsCurl ι (bcut p) p (start ht)) (i : Initial.State ι p ht Ω X U) (n : ℕ) :
    Initial.State ι p ht Ω (X+(a.rounds n).z) (a.rounds n).u := by
  induction n with
  | zero => rw [a.rounds_zero,a.rounds_flux,add_zero]; exact i
  | succ n ih =>
    have x := a.engine.energy.choose_spec.nice.add (a.rounds n).gain.energy.nice
    have q := (a.rounds_hop n).propagate c ih x (a.rounds n).errors.flux.nice.a
      (a.rounds_step n).nice
    rw [add_assoc,add_comm (a.rounds n).z,sub_add_cancel] at q
    exact q

/-- Under the hypotheses of `Run.rounds_initial`, every limit solution `X + Z` of the iteration has
initial label curl `Ω` at `p`: `rot ι (X + Z)_t p 0 = Ω`. -/
theorem Output.initial_rot (b : a.Output Z)
    (c : DetectsCurl ι (bcut p) p (start ht)) (i : Initial.State ι p ht Ω X U) :
    rot ι (X+Z).2.1 p (start ht) = Ω := by
  have s := limitRadius_pos a.engine.base.rad a.engine.base.one
  have l := limitRadius_le a.engine.base.rad a.engine.base.one
  have q : Near ι (limitRadius r K) (fun n : ℕ => 2*(zCost K*e)*δ^n)
      (fun n => X+(a.rounds n).z) (X+Z) := by
    refine ⟨a.engine.speed_zero _,?_,_,(a.engine.energy.choose_spec.shrink s l).add b.energy⟩
    intro n
    rw [add_sub_add_left_eq_sub]
    exact b.tail n
  exact Initial.curl_limit q fun n => (a.rounds_initial c i n).curl

/-- The mixed Newton correction does not change the initial curl at a label `p` where `bcut p`
detects it: if the first time derivative of the flux defect `U` vanishes at time `0`, then `rot ι (X
+ Z)_t p 0 = rot ι X_t p 0`. The remaining conditions of `Initial.State` are part of the trial. -/
theorem Output.preserve (b : a.Output Z)
    (c : DetectsCurl ι (bcut p) p (start ht)) (i : Vanishes U.2.1 (start ht)) :
    rot ι (X+Z).2.1 p (start ht) = rot ι X.2.1 p (start ht) :=
  b.initial_rot c ⟨a.engine.trial.init,a.engine.trial.fluxInit,i,rfl⟩

end Run

end

end BoussinesqWholePlane.Fiber.CompactRepair

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace Convolution

variable {g : Plane → ℝ} {a : Plane} {u v k : H}

/-- For `u, k` in `L²` of the plane with `k = g` almost everywhere, the convolution of `y ↦ u(-y)`
with `g` at the point `x` equals the inner product of `y ↦ u(y - x)` with `k`. -/
lemma conv_pair (u : H) (eg : ⇑k =ᵐ[volume] g) (x : Plane) :
    ((fun y : Plane => u (-y)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x =
      ⟪shift (-x) u,k⟫ := by
  rw [convolution_def,← integral_sub_left_eq_self _ _ x,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shift_ae (-x) u,eg] with y h e
  simp only [Real.inner_apply,h,e,neg_sub,sub_sub_cancel]
  rw [sub_eq_add_neg y x]
  rfl

/-- Integration by parts for strong `L²` derivatives: if `v` is the derivative of `u` in the
direction `a`, `g` is a smooth compactly supported function and `k = g` almost everywhere, then `⟪k,
v⟫ = -∫ u ∂ₐg`. -/
lemma weak_along (h : Along a u v) (s : ContDiff ℝ ∞ g)
    (c : HasCompactSupport g) (eg : ⇑k =ᵐ[volume] g) :
    ⟪k,v⟫ = -∫ y, u y * column a g y := by
  let f := fun y : Plane => u (-y)
  have l : LocallyIntegrable f volume :=
    ((Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_neg volume)).locallyIntegrable
      (by norm_num)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have m := (c.hasFDerivAt_convolution_right L l (s.of_le (by simp)) 0).hasLineDerivAt (-a)
  rw [map_neg,convolution_precompR_apply L l (c.fderiv ℝ)
    (s.continuous_fderiv (by simp))] at m
  unfold HasLineDerivAt at m
  have e (x : Plane) : (f ⋆[L, volume] g) x = ⟪shift (-x) u,k⟫ := conv_pair u eg x
  simp only [e,zero_add,smul_neg,neg_neg] at m
  have j := HasDerivAt.inner ℝ h (hasDerivAt_const (0:ℝ) k)
  rw [inner_zero_right,zero_add,real_inner_comm] at j
  rw [j.unique m,convolution_def,← integral_neg_eq_self]
  simp only [f,neg_neg,zero_sub]
  rfl

/-- For a smooth compactly supported stream function `g`, the vector field `(-∂₂g, ∂₁g)`, formed
from `L²` classes `u = ∂₂g` and `v = ∂₁g`, belongs to the solenoidal subspace. -/
lemma stream_test (s : ContDiff ℝ ∞ g) (c : HasCompactSupport g)
    (i : ⇑u =ᵐ[volume] column ey g) (j : ⇑v =ᵐ[volume] column ex g) :
    vector (-u) v ∈ free := by
  apply check_free
  intro w d e x y
  rw [vector_x,vector_y,inner_neg_left,
    weak_along x (column_smooth s _) (c.fderiv_apply ℝ ey) i,
    weak_along y (column_smooth s _) (c.fderiv_apply ℝ ex) j]
  simp_rw [column_swap s ex ey]
  abel

/-- The product of a continuous function and a continuous compactly supported function on the plane
is integrable. -/
lemma product_integrable {f : Plane → ℝ} (h : Continuous f)
    (i : Continuous g) (c : HasCompactSupport g) :
    Integrable (fun y => f y * g y) volume :=
  (h.mul i).integrable_of_hasCompactSupport c.mul_left

/-- If `u` represents a smooth function `f` and `v` represents the derivative `∂ₐg` of a smooth
compactly supported function `g`, then `⟪u, v⟫ = -∫ (∂ₐf) g`. The function `f` itself need not have
compact support. -/
lemma inner_weak {f : Plane → ℝ} (sf : ContDiff ℝ ∞ f) (ef : ⇑u =ᵐ[volume] f)
    (s : ContDiff ℝ ∞ g) (c : HasCompactSupport g) (e : ⇑v =ᵐ[volume] column a g) :
    ⟪u,v⟫ = -∫ y, column a f y * g y := by
  rw [L2.inner_def]
  calc
    _ = ∫ y, f y * column a g y := by
      apply integral_congr_ae
      filter_upwards [ef,e] with y i j
      rw [Real.inner_apply,i,j]
    _ = _ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f:=f) (g:=g) (v:=a)
      (product_integrable (column_smooth sf a).continuous s.continuous c)
      (product_integrable sf.continuous (column_smooth s a).continuous (c.fderiv_apply ℝ a))
      (product_integrable sf.continuous s.continuous c)
      (fun y _ => sf.differentiable (by simp) y) (fun y _ => s.differentiable (by simp) y)

variable {b : Hom Sol Sol} {U : Set Plane}

/-- The operator `b b*` fixes every solenoidal field that vanishes almost everywhere outside the set
`U` of the physical plane. -/
def FixesNear (b : Hom Sol Sol) (U : Set Plane) : Prop :=
  ∀ k : Sol, (∀ᵐ y ∂volume, y ∉ U → pos k.val y = 0) → b (adjoint b k) = k

/-- For a smooth compactly supported function `g` whose closed support lies in `U`, there are `L²`
classes `u = ∂₂g` and `v = ∂₁g`, and the vector field `(-u, v)` vanishes almost everywhere outside
`U`. -/
lemma stream_local (s : ContDiff ℝ ∞ g) (c : HasCompactSupport g)
    (h : tsupport g ⊆ U) :
    ∃ u v : H, (⇑u =ᵐ[volume] column ey g) ∧ (⇑v =ᵐ[volume] column ex g) ∧
      ∀ᵐ y ∂volume, y ∉ U → pos (vector (-u) v) y = 0 := by
  have m (d : Plane) : MemLp (column d g) 2 volume :=
    (column_smooth s d).continuous.memLp_of_hasCompactSupport (c.fderiv_apply ℝ d)
  let z (d : Plane) : H := (m d).toLp _
  have e (d : Plane) : ⇑(z d) =ᵐ[volume] column d g := (m d).coeFn_toLp
  refine ⟨z ey,z ex,e ey,e ex,?_⟩
  filter_upwards [e ex,e ey,Lp.coeFn_neg (z ey)] with y a f w
  intro i
  have q (d : Plane) : column d g y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun l => i (h (tsupport_fderiv_apply_subset ℝ d l)))
  change ((-(z ey) : H) y,(z ex) y) = (0,0)
  rw [a,w]
  change (-(z ey y),column ex g y) = _
  rw [f,q,q,neg_zero]

/-- The solenoidal field `k` is the rotated gradient `(-∂₂g, ∂₁g)` of a smooth compactly supported
stream function `g` whose closed support lies in `U`. -/
def StreamNear (U : Set Plane) (k : Sol) : Prop :=
  ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
    ∃ x y : H, (⇑x =ᵐ[volume] column ey g) ∧ (⇑y =ᵐ[volume] column ex g) ∧
      k.val = vector (-x) y

/-- A field with a stream function supported in `U`, in the sense of `StreamNear`, vanishes almost
everywhere outside `U`. -/
lemma StreamNear.support {k : Sol} (l : StreamNear U k) :
    ∀ᵐ y ∂volume, y ∉ U → pos k.val y = 0 := by
  obtain ⟨g,s,c,t,x,y,a,d,e⟩ := l
  obtain ⟨x',y',a',d',j⟩ := stream_local s c t
  have u : x = x' := Lp.ext (a.trans a'.symm)
  have v : y = y' := Lp.ext (d.trans d'.symm)
  rw [e,u,v]
  exact j

/-- Let `f` and `j` be smooth functions on the plane that represent the `L²` classes `u` and `v`,
and let `U` be an open set containing `0`. If the vector field `(u,v)` is orthogonal to every
rotated gradient of a stream function supported in `U`, then its classical curl `∂₁j - ∂₂f` vanishes
at `0`. -/
lemma detect_plane {f j : Plane → ℝ} (sf : ContDiff ℝ ∞ f) (sj : ContDiff ℝ ∞ j)
    (ef : ⇑u =ᵐ[volume] f) (ej : ⇑v =ᵐ[volume] j)
    (o : IsOpen U) (i : (0 : Plane) ∈ U)
    (z : ∀ k : Sol, StreamNear U k → ⟪vector u v,k.val⟫ = 0) :
    column ex j 0 - column ey f 0 = 0 := by
  let a := fun y => column ex j y - column ey f y
  have r : Continuous a :=
    (column_smooth sj _).continuous.sub (column_smooth sf _).continuous
  have w : ∀ᵐ y ∂volume, y ∈ U → a y = 0 := by
    apply o.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (r.continuousOn.locallyIntegrableOn o.measurableSet)
    intro g s c t
    obtain ⟨x,y,k,l,_⟩ := stream_local s c t
    have q := z ⟨_,stream_test s c k l⟩ ⟨g,s,c,t,x,y,k,l,rfl⟩
    change ⟪vector u v,vector (-x) y⟫ = 0 at q
    rw [dot,vector_x,vector_y,vector_x,vector_y,inner_neg_right,
        inner_weak sf ef s c k,inner_weak sj ej s c l] at q
    simp only [smul_eq_mul,a,mul_comm (g _),sub_mul]
    rw [integral_sub
      (product_integrable (column_smooth sj ex).continuous s.continuous c)
      (product_integrable (column_smooth sf ey).continuous s.continuous c)]
    linarith only [q]
  have m : a =ᵐ[volume.restrict U] fun _ => 0 := (ae_restrict_iff' o.measurableSet).mpr w
  exact Measure.eqOn_of_ae_eq m r.continuousOn continuousOn_const
    (by rw [o.interior_eq]; exact subset_closure) i

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T : ℝ} {ι : Hom Plane P} {p : P} {t : Time T} {f : Vec P T} {w : Sol}

/-- For a smooth scalar field `h`, the derivative at `0` in the direction `a` of the fiber
restriction `y ↦ h (p + ι y) t` equals the derivative of `h` in the direction `ι a` at `(p,t)`. -/
lemma along_plane (ι : Hom Plane P) (p : P) (t : Time T) {h : Field P T}
    (r : Reg h) (a : Plane) :
    column a (fun y => h (p + ι y) t) 0 = column (ι a) h p t := by
  let e := ⇑(timeEval t) ∘ h
  have de : Differentiable ℝ e := (timeEval t).differentiable.comp (r.differentiable (by simp))
  have di : HasFDerivAt (fun y => p + ι y) ι 0 := ι.hasFDerivAt.const_add p
  have d := (de _).hasFDerivAt.comp 0 di
  change column a (e ∘ (fun y => p + ι y)) 0 = _
  unfold column
  rw [d.fderiv,comp_apply,map_zero,add_zero]
  exact congrFun (column_map r (timeEval t) (ι a)) p

/-- Let the smooth vector field `f` restrict, on the fiber through `p` at time `t`, to the
solenoidal `L²` field `w`, and let `U` be an open neighborhood of `0`. If `w` is orthogonal to every
rotated gradient of a stream function supported in `U`, then the label curl `rot ι f` vanishes at
`(p,t)`. -/
theorem detect_rot (o : IsOpen U) (i : (0 : Plane) ∈ U)
    (m : Good f) (r : Realizes ι f p t w.val)
    (z : ∀ k : Sol, StreamNear U k → ⟪w,k⟫ = 0) : rot ι f p t = 0 := by
  have s {j : Field P T} (a : Reg j) : ContDiff ℝ ∞ (fun y => j (p + ι y) t) :=
    ((timeEval t).contDiff.comp a).comp (contDiff_const.add ι.contDiff)
  have q := detect_plane (s m.x) (s m.y) r.fst r.snd o i z
  rw [along_plane ι p t m.y,along_plane ι p t m.x] at q
  exact q

/-- If `b b*` fixes every solenoidal field supported in an open neighborhood `U` of `0`, then the
fields fixed by `b b*` detect the curl at every label `p` and time `t`. The conclusion is the
property `DetectsCurl ι b p t`, written out. -/
theorem FixesNear.detects (h : FixesNear b U) (o : IsOpen U) (i : (0 : Plane) ∈ U)
    (ι : Hom Plane P) (p : P) (t : Time T) :
    ∀ (f : Vec P T), Good f → ∀ w : Sol, Realizes ι f p t w.val →
      (∀ k : Sol, b (adjoint b k) = k → ⟪w,k⟫ = 0) → rot ι f p t = 0 :=
  fun _ m _ r z => detect_rot o i m r fun k e => z k (h k e.support)

end

end BoussinesqWholePlane.Fiber.CompactRepair
