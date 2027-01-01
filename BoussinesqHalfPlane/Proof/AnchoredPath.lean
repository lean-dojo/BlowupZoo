/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.PairedClass

/-!
# Test fields for the Jacobi problem with a mixed end condition

In the projected Jacobi problem used here the position at the final time is not required to vanish
everywhere. With `B` the cutoff operator `cutoff π` at the given label, the final position `v(T)`
and the initial velocity `v'(0)` satisfy `B B* v(T) - v(T) = T B B* v'(0)` (`Mixed.Trace`); this
forces `v(T) = 0` where the physical coordinate has norm less than two. `Tracks` is this end
condition for a vector triple, and `AnchoredPath` collects all conditions on a solution except the
equation. The module gives linearity, existence, energy bounds, uniqueness and periodicity of
solutions, in parallel with the statements for zero end positions in the whole-plane library.
`AnchoredPath.coil` shows that a rotated gradient whose scalar potential vanishes at both end times
is admissible if the velocity slot of the potential is supported where the physical coordinate has
norm less than two. `Split.anchored_ends` shows that the corrected transverse amplitude vanishes at
both end times when the coefficient has such a support.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Endpoint

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}

variable {E : Vec P T} {e M N : ℝ}

variable {d n : ℕ}

variable {π : Hom P Plane} {bcut : P → Hom Sol Sol} {ξ : ℝ}

/-- The mixed end condition for a vector triple `X = (x, x', x'')`: on every physical plane `p + ι
ℝ²` its three slots are represented by continuous paths `U p`, `V p`, `W p` of divergence-free `L²`
fields, `V p` is the time derivative of `U p` and `W p` that of `V p`, `U p` vanishes at time `0`,
and `B B* U(T) - U(T) = T B B* V(0)` with `B = bcut p` (`Mixed.Trace`). For `B = 0` this is the
condition `U(T) = 0`. The equation is not part of the definition. -/
def Tracks (ι : Hom Plane P) (bcut : P → Hom Sol Sol) (ht : 0<T) (X : Body P T) :=
  ∃ U V W, View ι X.1 (unproject U) ∧ View ι X.2.1 (unproject V) ∧
    View ι X.2.2 (unproject W) ∧ ∀ p, Mixed.Trace ht (bcut p) (U p) (V p) (W p)

/-- The mixed end condition with the cutoff `cutoff π` passes to the lift of `X` to one more angle,
for the embedding `ι.prod φ` with any linear phase `φ` and the projection `liftAnchor π`, which
ignores the new angle. -/
lemma Tracks.up (d : Tracks ι (cutoff π) ht X) (φ : Hom Plane ℝ) :
    Tracks (ι.prod φ) (cutoff (liftAnchor π)) ht (upB X) := by
  obtain ⟨U,V,W,i,j,k,t⟩ := d
  exact ⟨fun p => U p.1,fun p => V p.1,fun p => W p.1,fun p => i p.1,
    fun p => j p.1,fun p => k p.1,fun p => t p.1⟩

/-- The mixed end condition is preserved under sums of vector triples. -/
lemma Tracks.add (d : Tracks ι bcut ht X) (h : Tracks ι bcut ht Y) :
    Tracks ι bcut ht (X+Y) := by
  obtain ⟨U,V,W,i,j,k,t⟩ := d
  obtain ⟨U',V',W',i',j',k',t'⟩ := h
  exact ⟨U+U',V+V',W+W',fun p s => (i p s).add (i' p s),
    fun p s => (j p s).add (j' p s),fun p s => (k p s).add (k' p s),
    fun p => (t p).add (t' p)⟩

/-- The mixed end condition is preserved under differences of vector triples. -/
lemma Tracks.sub (d : Tracks ι bcut ht X) (h : Tracks ι bcut ht Y) :
    Tracks ι bcut ht (X-Y) := by
  obtain ⟨U,V,W,i,j,k,t⟩ := d
  obtain ⟨U',V',W',i',j',k',t'⟩ := h
  exact ⟨U-U',V-V',W-W',fun p s => (i p s).sub (i' p s),
    fun p s => (j p s).sub (j' p s),fun p s => (k p s).sub (k' p s),
    fun p => (t p).sub (t' p)⟩

/-- The mixed end condition is preserved under multiplication by a real constant. -/
lemma Tracks.scale (d : Tracks ι bcut ht X) (r : ℝ) : Tracks ι bcut ht (r • X) := by
  obtain ⟨U,V,W,i,j,k,t⟩ := d
  exact ⟨r • U,r • V,r • W,fun p s => (i p s).smul r,
    fun p s => (j p s).smul r,fun p s => (k p s).smul r,fun p => (t p).scale r⟩

/-- If `X` solves the projected Jacobi problem with the mixed end condition, with coefficients `J`,
`C` and force `x`, then the residual `linear J C X - x` restricts to an element of `freeᗮ`, the
orthogonal complement of the divergence-free fields, on every plane `p + ι ℝ²`. -/
lemma Resolves.eq (a : Resolves ι bcut ht J C x X) :
    Located ι freeᗮ (linear J C X - x) := a.pressure

/-- The slots of a solution `X` of the projected Jacobi problem with the mixed end condition are
consecutive time derivatives. -/
lemma Resolves.motion (a : Resolves ι bcut ht J C x X) : Motion ht X :=
  ⟨a.first,a.second⟩

/-- If `X` and `Y` solve the projected Jacobi problem with the mixed end condition for the same
coefficients and the forces `x` and `y`, then `X - Y` solves it for the force `x - y`. -/
lemma Resolves.sub (a : Resolves ι bcut ht J C x X) (b : Resolves ι bcut ht J C y Y) :
    Resolves ι bcut ht J C (x-y) (X-Y) := by
  refine ⟨a.first.sub b.first,a.second.sub b.second,a.initial.sub b.initial,
    a.one.sub b.one,a.two.sub b.two,a.three.sub b.three,?_,
    Tracks.sub (X:=X) (Y:=Y) a.traces b.traces⟩
  change Located ι freeᗮ (linear J C (X-Y) - (x-y))
  rw [linear_sub,sub_sub_sub_comm]
  exact a.eq.sub b.eq

/-- If `X` solves the projected Jacobi problem with the mixed end condition for the force `x`, then
`s • X` solves it for the force `s • x`, for every real `s`. -/
lemma Resolves.scale (a : Resolves ι bcut ht J C x X) (s : ℝ) :
    Resolves ι bcut ht J C (s • x) (s • X) := by
  refine ⟨a.first.scale s,a.second.scale s,a.initial.scale s,
    a.one.smul s,a.two.smul s,a.three.smul s,?_,Tracks.scale (X:=X) a.traces s⟩
  change Located ι freeᗮ (linear J C (s • X) - s • x)
  rw [linear_scale,← smul_sub]
  exact a.eq.smul s

/-- The hypotheses `Setup` of the Jacobi inverse with the mixed end condition, for the coefficient
triple `J = (F, F', F'')` and the matrix field `C`. The parameters are the Gevrey radius `r`, the
constant `K` of the coefficient bounds, the bound `B` for their variation in the labels and the
bound `ξ` for the variation of the cutoff operators `bcut`. -/
abbrev Stable (ι : Hom Plane P) (bcut : P → Hom Sol Sol) (r K B ξ : ℝ)
    (J : Tensor P T) (C : Mat P T) := Setup ι bcut r K B ξ J.1 J.2.1 J.2.2 C

/-- The hypotheses `Setup` at radius `r` hold at every smaller positive radius `s ≤ r`, with the
same constants. -/
lemma Setup.shrink (h : Setup ι bcut r K B ξ F G L C) (i : 0<s) (j : s≤r) :
    Setup ι bcut s K B ξ F G L C :=
  { h with ready := h.ready.shrink i j, cut := h.cut.reduce i j, star := h.star.reduce i j }

/-- Existence with an energy bound: under `Stable` at radius `r`, every force `x` with energy bound
`A` at radius `r` has a solution `V` of the projected Jacobi problem with the mixed end condition,
and `V` has energy bound `factor K * A` at the same radius, with `factor K = 1184 K¹⁴`. -/
lemma Stable.invert (h : Stable ι bcut r K B ξ J C) (v : VectorBound ι r A x) :
    ∃ V, Resolves ι bcut h.ready.time J C x V ∧ BodyEnergy ι r (factor K*A) V := by
  obtain ⟨y,z,w,e,u,g,b⟩ := h.inverse v
  exact ⟨(y,z,w),e,u,g,b⟩

/-- Uniqueness: under `Stable` at radius `r`, for a force with an energy bound at radius `r`, two
solutions `X` and `Y` of the projected Jacobi problem with the mixed end condition are equal if `X`
has some energy bound at the radius `r` and `Y` has some energy bound at some radius. -/
lemma Stable.unicity (h : Stable ι bcut r K B ξ J C) (v : VectorBound ι r A x)
    (i : Resolves ι bcut ht J C x X) (j : Resolves ι bcut ht J C x Y)
    (a : BodyEnergy ι r e X) (b : FiniteBody ι Y) : X = Y := by
  obtain ⟨s,t,c⟩ := b
  obtain ⟨m,n,l⟩ := h.unique v i j a.a a.b a.c c.a c.b c.c
  exact Prod.ext m (Prod.ext n l)

/-- Under `Stable` at radius `r`, if the force has energy bound `A` at radius `r`, then every
solution of the projected Jacobi problem with the mixed end condition that has some energy bound has
the energy bound `factor K * A` at radius `r`. -/
lemma Stable.bound (h : Stable ι bcut r K B ξ J C) (v : VectorBound ι r A x)
    (i : Resolves ι bcut ht J C x X) (b : FiniteBody ι X) :
    BodyEnergy ι r (factor K*A) X := by
  obtain ⟨V,j,f⟩ := h.invert v
  rwa [h.unicity v j i f b] at f

/-- Under `Stable` with the cutoff `cutoff π`, where `π` is an anchor for `ι` and `Γ`, let the
coefficients `J`, `C` and the force `x` be `Γ`-periodic and let `x` have an energy bound at the
radius of `Stable`. Then every solution with some energy bound is `Γ`-periodic. The projection `π`
vanishes on `Γ`, so the cutoff is periodic as well. -/
lemma Stable.cyclic (h : Stable ι (cutoff π) r K B ξ J C) (α : Anchor ι Γ π)
    (v : VectorBound ι r A x)
    (i : Resolves ι (cutoff π) ht J C x X) (b : FiniteBody ι X)
    (a : CyclicMat Γ J) (c : PeriodicMat Γ C) (k : Periods Γ x) : Cyclic Γ X := by
  have y := h.bound v i b
  have p : ∀ w ∈ Γ, ∀ u, cutoff π (u+w) = cutoff π u := by
    intro w e u
    simp only [cutoff,map_add,α.zero w e,add_zero]
  obtain ⟨u,m,n⟩ := h.periods p a.a a.b a.c c k v i y.a y.b y.c
  exact ⟨u,m,n⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair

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

variable {S : Set P} {ρ ν : Clock T}

variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}

variable {n : Plane} {δ : ℝ}

variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}

namespace Split

variable {c : Jet P T} {m : Tone P T}

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

end Split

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

variable {S : Set P} {ρ ν : Clock T}

variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}

variable {n : Plane} {δ : ℝ}

variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}

namespace Split

variable {c : Jet P T} {m : Tone P T}

namespace Flat

section

omit [NormedSpace ℝ P]

end

end Flat

end Split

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

variable {S : Set P} {ρ ν : Clock T}

variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}

variable {n : Plane} {δ : ℝ}

variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}

namespace Split

variable {c : Jet P T} {m : Tone P T}

variable {π : Hom P Plane}

/-- Vanishing of the corrected transverse amplitude at both end times. Let `V` solve the projected
Jacobi problem with the mixed end condition and have some energy bound, let the scalar triple `i`
satisfy `Ends ht true i`, let the slots of `c` be consecutive time derivatives and let `u` be
constant in time. Assume that the first slot of `c` vanishes outside a set `S` on which the physical
coordinate satisfies `‖π p‖ < 2`. Then `side n c u V i = i - u c (n · V)` satisfies `Ends ht true`.
The support condition is essential: the mixed condition makes `V` vanish at the final time only
where `‖π p‖ < 2`. -/
lemma anchored_ends (d : CompactRepair.Resolves ι (CompactRepair.cutoff π) ht J C x V)
    (good : FiniteBody ι V) (small : Inside S c.1) (mask : ∀ p ∈ S, ‖π p‖ < 2)
    (e : Ends ht true i)
    (q : Varies ht c) (h : Step ht u 0) (n : Plane) :
    Ends ht true (side n c u V i) := by
  have a : Varies ht (jdot (face n) V) := ⟨face_step d.first n,face_step d.second n⟩
  refine ⟨e.run.sub ((q.mul a).up.mark h),e.init.sub (((d.initial.pair _).mul c.1).up.mul u),?_⟩
  have g : Gone (c.1 * pair (face n) V.1) (finish ht) := by
    obtain ⟨_,_,en⟩ := good
    intro p
    change c.1 p (finish ht) * (pair (face n) V.1 p (finish ht)) = 0
    by_cases hp : p ∈ S
    · have w := CompactRepair.terminal_core d en.a.good p (mask p hp)
      have m : V.1.1 p (finish ht) = 0 := congrArg Prod.fst w
      have l : V.1.2 p (finish ht) = 0 := congrArg Prod.snd w
      simp [pair,m,l]
    simp [small p hp]
  exact Gone.sub (f:=i.1) (t:=finish ht) e.other (g.up.mul u)

/-- All conditions of the projected Jacobi problem with the mixed end condition except the equation:
the slots of `X` are consecutive time derivatives, the first vanishes at time `0`, the end condition
`Tracks` holds for the cutoff `cutoff π`, and all three slots are divergence-free on every physical
plane `p + ι ℝ²`. It takes the place of `FreePath` of the whole-plane library, where the first slot
vanishes at both end times. -/
structure AnchoredPath (ι : Hom Plane P) (π : Hom P Plane) (ht : 0<T) (X : Body P T) : Prop where
  /-- The second slot is the time derivative of the first and the third that of the second. -/
  motion : Motion ht X
  /-- The first slot vanishes at time `0`, for every label. -/
  left : Vanishes X.1 (start ht)
  /-- The mixed end condition for the cutoff `cutoff π` relates the first slot at time `T` to the
  second slot at time `0`. -/
  right : CompactRepair.Tracks ι (CompactRepair.cutoff π) ht X
  /-- The first slot restricts to a divergence-free `L²` field on every plane `p + ι ℝ²`. -/
  one : Located ι free X.1
  /-- The second slot restricts to a divergence-free `L²` field on every plane `p + ι ℝ²`. -/
  two : Located ι free X.2.1
  /-- The third slot restricts to a divergence-free `L²` field on every plane `p + ι ℝ²`. -/
  three : Located ι free X.2.2

/-- A solution of the projected Jacobi problem with the cutoff `cutoff π` satisfies
`AnchoredPath`. -/
lemma AnchoredPath.of_solution
    (d : CompactRepair.Resolves ι (CompactRepair.cutoff π) ht J C x V) : AnchoredPath ι π ht V :=
  ⟨d.motion,d.initial,d.traces,d.one,d.two,d.three⟩

/-- `AnchoredPath` passes to the lift of `V` to one more angle, for the embedding `ι.prod φ` with
any linear phase `φ` and the projection `liftAnchor π`. -/
lemma AnchoredPath.up (d : AnchoredPath ι π ht V) (φ : Hom Plane ℝ) :
    AnchoredPath (ι.prod φ) (CompactRepair.liftAnchor π) ht (upB V) :=
  ⟨d.motion.up,d.left.up,d.right.up φ,d.one.up _,d.two.up _,d.three.up _⟩

/-- `AnchoredPath` is closed under addition of vector triples. -/
lemma AnchoredPath.add (d : AnchoredPath ι π ht V) (e : AnchoredPath ι π ht X) :
    AnchoredPath ι π ht (V+X) :=
  ⟨d.motion.add e.motion,d.left.add e.left,d.right.add e.right,d.one.add e.one,
    d.two.add e.two,d.three.add e.three⟩

/-- `AnchoredPath` is closed under multiplication by a real constant. -/
lemma AnchoredPath.scale (d : AnchoredPath ι π ht V) (r : ℝ) : AnchoredPath ι π ht (r • V) :=
  ⟨d.motion.scale _,d.left.scale _,d.right.scale _,d.one.smul _,d.two.smul _,d.three.smul _⟩

/-- Rotated gradients are admissible test fields under a support condition. Let the scalar triple
`a` satisfy `Ends ht true a`, so that its first slot vanishes at both end times, and let each of
its slots have some energy bound. Let `π` be an anchor for `ι`, and let the second slot, the
velocity, vanish outside a closed set `S` on which `‖π p‖ < 2`. Then `coil ι a`, the triple of
rotated gradients along `ι` of the slots of `a`, satisfies `AnchoredPath`. The support condition
makes the cutoff annihilate the initial velocity, so that both sides of the mixed end condition are
zero. -/
lemma AnchoredPath.coil (e : Ends ht true a)
    (k : Three (fun f => ∃ r A, Energy ι r A f) a)
    (anchor : CompactRepair.Anchor ι Γ π)
    (closed : IsClosed S) (small : Inside S a.2.1) (mask : ∀ p ∈ S, ‖π p‖ < 2) :
    AnchoredPath ι π ht (Fiber.coil ι a) := by
  have z : Gone a.1 (finish ht) := e.other
  obtain ⟨_,_,p⟩ := k.a
  obtain ⟨_,_,q⟩ := k.b
  obtain ⟨_,_,r⟩ := k.c
  have b : Three Reg a := ⟨p.smooth,q.smooth,r.smooth⟩
  have motion := e.run.coil b ι
  have init := e.init.stream b.a ι
  refine ⟨motion,init,?_,p.stream,q.stream,r.stream⟩
  have ep := (p.grad_bound (half_pos p.rad) (half_lt_self p.rad) (le_refl ‖ι‖)).perp
  have eq := (q.grad_bound (half_pos q.rad) (half_lt_self q.rad) (le_refl ‖ι‖)).perp
  have er := (r.grad_bound (half_pos r.rad) (half_lt_self r.rad) (le_refl ‖ι‖)).perp
  obtain ⟨U,i⟩ := p.stream.sol ep
  obtain ⟨V,j⟩ := q.stream.sol eq
  obtain ⟨W,k⟩ := r.stream.sol er
  refine ⟨U,V,W,i,j,k,fun x => CompactRepair.local_trace (π x)
    (i.rate_sol j eq motion.pos x) (j.rate_sol k er motion.vel x)
    (i.zero_sol init x) (i.zero_sol (z.stream b.a ι) x) ?_⟩
  filter_upwards [j x (start ht)] with y l h
  have away : x+ι y ∉ S := by
    intro m
    have u := mask _ m
    rw [map_add,anchor.right,add_comm] at u
    exact h.not_gt u
  apply l.trans
  simp [spot,perp,Fiber.grad,dx,dy,small.col closed _ _ away]

/-- If `V` satisfies `AnchoredPath` and the residual `linear J C V - x` restricts to an element of
`freeᗮ` on every plane `p + ι ℝ²`, then `V` solves the projected Jacobi problem with the mixed end
condition for the coefficients `J`, `C` and the force `x`. -/
lemma AnchoredPath.project (d : AnchoredPath ι π ht V)
    (e : Located ι freeᗮ (linear J C V - x)) : CompactRepair.Resolves ι
      (CompactRepair.cutoff π) ht J C x V :=
  ⟨d.motion.pos,d.motion.vel,d.left,d.one,d.two,d.three,e,d.right⟩

end Split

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

variable {S : Set P} {ρ ν : Clock T}

variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}

variable {n : Plane} {δ : ℝ}

variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}

namespace Split

variable {c : Jet P T} {m : Tone P T}

section

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

end

end Split

end

end BoussinesqWholePlane.Fiber
