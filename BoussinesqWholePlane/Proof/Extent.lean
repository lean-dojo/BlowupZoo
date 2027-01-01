/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Steps

/-!
# Order classes of periodic fields for the most recent angles

This module sets up the bookkeeping for the part of the proof called "Separating the most recent
angles" (regularity before the singularity; companion pages 54 to 57). It defines classes of
families of periodic fields at a fixed depth of added angles, and proves that they are closed under
the algebraic operations, under adding an angle, under restriction in time, and that on early time
intervals their members keep a derivative estimate under arbitrarily many physical derivatives.

All statements are eventual statements along a `Horizon` `m` (a filter with an index `idx` tending
to infinity) about families `f i` of time-dependent fields on label spaces `P i`. Sizes are
measured by growth rates: `Growth m q a u` says that for every `b > a` eventually
`|u x| ≤ exp (b * λ_q ^ idx x)` with `λ_q = (101 + q) / 100`. Radii are measured at index `18`,
constants at index `19`. The Boolean `η` selects the mode: `false` for multiplier (sup norm)
bounds only, `true` for multiplier and energy (`L²` on physical slices) bounds.

The first sections restrict the ray and beam data of `Footprint` and the weighted local bounds
`Fast` from `[0, T]` to a shorter interval `[0, T']`; the rest of the file is in the namespace
`Phase`.

## Main definitions

* `Ray.crop`, `Beam.restrictData`, `Beam.terminal`, `trimClock`: restriction of rays, of the
  transverse scalar data of a beam and of time weights to a shorter interval, and the two-endpoint
  datum with terminal time `T'` and weight `N + e * b`.
* `Phase.Broad`, `Phase.Cost`: admissible radii (reciprocal of finite rate at index 18) and
  constants of rate at most `a` at index 19.
* `Phase.Gauge`, `Phase.Flexible`: a bound holding eventually at admissible radii with constants
  of a given rate, and stability of a bound under shrinking the radius and enlarging the constant.
* `Phase.Deck`, `Phase.Deck.push`, `Phase.Deck.through`: the sequence of label spaces, time
  intervals, physical translations and periods; adding an angle; changing the time intervals.
* `Phase.Order`: a family of periodic fields has order `a`.
* `Phase.Approx`: approximation by a class up to errors of every order.
* `Phase.Cover`, `Phase.Local`: support and time weight of one insertion, and its local terms.
* `Phase.Space`, `Phase.whole`, `Phase.Clean`, `Phase.raised`: closed classes of order-zero
  families, the class of all of them, and the class at the next angle (old term plus local term
  plus an error of arbitrary order).
* `Phase.Prefix`, `Phase.Folds`, `Phase.Quiet`: earlier time intervals, classes compatible with
  restriction to them, and weights negligible on them.
* `Phase.chain`, `Phase.derive`, `Phase.Frequency`, `Phase.Before`, `Phase.Calm`: iterated
  physical derivatives, their cost, and the derivative estimate on an earlier interval.

## Main results

* `Beam.Control.terminal`: the two-endpoint data on a shorter interval satisfy `ModeBound`.
* `Phase.Order.energy`: for periodic fields an energy bound yields order in the energy mode.
* `Phase.Order.times`, `Phase.Order.column`, `Phase.Order.up`, `Phase.Order.cut`: products add
  orders, label derivatives cost the rate of the direction, lifts and time restrictions are free.
* `Phase.Local.energy`, `Phase.Local.quiet`: local terms have order zero, and every order on a
  prefix where the weight is quiet.
* `Phase.Approx.close`, `Phase.Folds.raised`: repeated approximation does not enlarge a class, and
  the class at the next angle restricts to shorter intervals.
* `Phase.Order.derive`, `Phase.Calm.whole`, `Phase.Calm.raised`: the estimate for physical
  derivatives on an earlier interval and its persistence, with the same rate, under new angles.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T T' M H β l : ℝ} {ht : 0<T}
namespace Ray
variable (d : Ray ht M H β)

/-- Restriction of a ray to a shorter time interval: for a ray `d` on `[0, T]` and `0 < T' ≤ T`, the
ray on `[0, T']` whose six paths (the covector components `x, y`, their first time derivatives `v,
w` and second time derivatives `r, s`) are the restrictions of those of `d`, with the same constants
`M`, `H`, `β`. The derivative relations, the positivity of `x² + y²`, the initial bound `-M (x² +
y²) ≤ x v + y w` at time `0` and the bound `-H (x² + y²) ≤ x r + y s + β x` on `[0, T']` restrict,
and the budget `M T' + H T'² ≤ 1/2` follows from the one for `T` because `M, H ≥ 0`. -/
def crop (ht' : 0<T') (k' : T'≤T) : Ray ht' M H β where
  x := cutLine k' d.x
  y := cutLine k' d.y
  v := cutLine k' d.v
  w := cutLine k' d.w
  r := cutLine k' d.r
  s := cutLine k' d.s
  dx := d.dx.cut ht' k'
  dy := d.dy.cut ht' k'
  dv := d.dv.cut ht' k'
  dw := d.dw.cut ht' k'
  start_nn := d.start_nn
  load := d.load
  budget := by
    have a := d.start_nn
    have b := d.load
    apply le_trans _ d.budget
    gcongr
  nz t := d.nz (toTime k' t)
  resting := d.resting
  curvature t := d.curvature (toTime k' t)

variable {d}

/-- Restriction of a pulse to a shorter interval: if `(a, b)` is a pulse on the ray `d` (so `a' = x
b` and `b' = (β / (x² + y²)) a` on `[0, T]`, with `a 0 = 0` and `b 0 = 1`), then the restrictions of
`a` and `b` to `[0, T']`, `0 < T' ≤ T`, form a pulse on the restricted ray `d.crop ht' k'`. -/
def Pulse.crop (p : d.Pulse) (ht' : 0<T') (k' : T'≤T) : (d.crop ht' k').Pulse where
  a := cutLine k' p.a
  b := cutLine k' p.b
  da := p.da.cut ht' k'
  db := p.db.cut ht' k'
  unit := p.unit
  inactive := p.inactive

/-- The size bounds of a ray survive restriction in time. If `d.Size l` holds (that is `1 ≤ l`, `T ≤
l`, `1 ≤ l * mass`, `|rate| ≤ l`, `|β x| ≤ l` at all times and `2 √(mass t) ≤ l √(mass s)` for all
times `s, t`, where `mass = x² + y²` and `rate = 2 (x v + y w)`), then the ray restricted to `[0,
T']`, `0 < T' ≤ T`, satisfies `Size l` with the same constant. -/
lemma Size.crop (p : d.Size l) (ht' : 0<T') (k' : T'≤T) :
    (d.crop ht' k').Size l :=
  ⟨p.one,k'.trans p.span,fun t => p.lower (toTime k' t),fun t => p.change (toTime k' t),
    fun t => p.potential (toTime k' t),fun s t => p.ratio (toTime k' s) (toTime k' t)⟩

end Ray

open Transverse.Positive

/-- For transverse data `y : Transverse.Positive T l` with positive homogeneous solution `b`, and
constants `e > 0`, `N ≥ 0`, the weight `t ↦ N + e * b t` is admissible for `y`
(`Transverse.Positive.Admissible`): it is continuous, positive on `[0, T]`, almost increasing, and
its quotient by `b` is almost decreasing, both up to the factor `l`. This weight with the floor `N`
is the one used in `Beam.terminal`. -/
lemma floor_ok {e N : ℝ} (y : Transverse.Positive T l) (u : 0<e) (z : 0≤N) :
    y.Admissible (fun t => N+e*y.b t) := by
  have a := y.proportional u
  refine ⟨continuous_const.add a.cw,fun t ht => add_pos_of_nonneg_of_pos z (a.pos t ht),?_,?_⟩
  · intro s hs t ht st
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left z y.one) (a.inc s hs t ht st)
  intro s hs t ht st
  rw [mul_add,mul_add (y.b s),mul_add]
  apply add_le_add _ (a.ratio s hs t ht st)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (y.compare t ht s hs st) z

/-- The constant `Transverse.price T K` of the weighted scalar estimates is monotone in the length
of the time interval: for `K ≥ 0` and `0 < T' ≤ T`, `Transverse.price T' K ≤ Transverse.price T K`.
-/
lemma shorter_price {K : ℝ} (v : 0≤K) (p : 0<T') (k : T'≤T) :
    Transverse.price T' K ≤ Transverse.price T K := by
  unfold Transverse.price Transverse.accCost Transverse.velCost Transverse.charge
    Transverse.penalty Transverse.budget
  have o := p.trans_le k
  gcongr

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
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

variable {T' T'' : ℝ}


namespace Beam

variable (d : Beam ht M H l β)
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The transverse scalar data of a beam on a shorter interval. For a beam `d` (a family of rays
`d.ray p` indexed by the labels `p : P`, with common size constant `l`), `0 < T' ≤ T` and a label
`p`, this is the `Transverse.Positive T' l` built by `Ray.Pulse.datum` from the ray `d.ray p` and
its chosen pulse, both restricted to `[0, T']`. -/
def restrictData (ht' : 0<T') (k : T'≤T) (p : P) :=
  ((d.ray p).pulse.crop ht' k).datum ((d.size p).crop ht' k)

/-- The coefficient triple `(-q, p', p)` of the restricted data `d.restrictData ht' k p` is the
value at the label `p` of the restriction to `[0, T']` of the coefficient jet `d.coeff` of the beam.
-/
lemma restrict_coeff (ht' : 0<T') (k : T'≤T) (p : P) :
    (d.restrictData ht' k p).coeff = encode (cutJ k d.coeff) p :=
  ((d.ray p).pulse.crop ht' k).datum_coeff ((d.size p).crop ht' k)

/-- The homogeneous solution of the restricted data is the amplitude of the beam: for every `t ∈ [0,
T']`, `(d.restrictData ht' k p).b t = d.amp p t`, with `t` regarded as a time in `[0, T]`. -/
lemma restrict_b (ht' : 0<T') (k : T'≤T) (p : P) (t : Time T') :
    (d.restrictData ht' k p).b t = d.amp p (toTime k t) :=
  ((d.ray p).pulse.crop ht' k).datum_b ((d.size p).crop ht' k) t

/-- The two-endpoint datum of a beam on a shorter interval, with a floored weight. For `0 < T' ≤ T`,
`e > 0`, `N ≥ 0` and a label `p`, this is the `Transverse.Datum T' (3 l⁴) true` (zero boundary
values at the times `0` and `T'`) obtained by `Transverse.Positive.two_ends` from the restricted
data `d.restrictData ht' k p` and the admissible weight `N + e * b` of `floor_ok`. -/
def terminal (ht' : 0<T') (k : T'≤T) (u : 0<e) (z : 0≤N) (p : P) :=
  Transverse.Positive.two_ends (floor_ok (d.restrictData ht' k p) u z)

/-- The weight of the terminal datum: at every `t ∈ [0, T']` the gauge of `d.terminal ht' k u z` at
the label `p` equals `N + e * d.amp p t`. -/
lemma terminal_w (ht' : 0<T') (k : T'≤T) (u : 0<e) (z : 0≤N) (p : P) (t : Time T') :
    (gauges (d.terminal ht' k u z) p).w t = N + e * d.amp p (toTime k t) :=
  congrArg (fun v => N+e*v) (d.restrict_b ht' k p t)

end Beam

/-- The terminal data of a controlled beam satisfy the hypotheses `ModeBound` under which the
two-endpoint scalar problem is solved in weighted local classes, now on the shorter interval `[0,
T']`. Assume `c : d.Control r A B`, `0 < T' ≤ T`, `S` closed, that `d.amp p ≤ 2 * d.amp 0` and
`d.amp 0 ≤ 2 * d.amp p` at every time of `[0, T]` for every `p ∈ S` (`Beam.Control.Local d S`),
`e > 0` and `N ≥ 0`. Then `ModeBound` holds on `S` for the data `d.terminal ht' k u z`, with
reference weight their gauge `N + e * d.amp 0` at the label `0`, radius `r`, coefficient bound `B`,
comparison constant `2`, and coefficient jet the restriction of `d.coeff` to `[0, T']`. -/
lemma Beam.Control.terminal {d : Beam ht M H l β} (c : d.Control r A B)
    (ht' : 0<T') (k : T'≤T) (s : IsClosed S) (a : Beam.Control.Local d S) (u : 0<e) (z : 0≤N) :
    ModeBound S (gauges (d.terminal ht' k u z) 0) r B 2
      (cutJ k d.coeff) (d.terminal ht' k u z) := by
  have y := d.data 0
  have i := y.lp.le.trans y.large
  refine ⟨s,ht',i,by norm_num,d.restrict_coeff ht' k,
    ⟨c.high.a.cut k,c.high.b.cut k,c.high.c.cut k⟩,?_,?_,?_⟩
  · have j := shorter_price i ht' k
    have l := c.high.a.nn
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j (by norm_num))
      (show 0 ≤ 3*B by positivity)).trans c.small
  · intro p h t
    rw [d.terminal_w,d.terminal_w]
    linarith only [z,mul_le_mul_of_nonneg_left (a p h (toTime k t)).2 u.le]
  intro p h t
  rw [d.terminal_w,d.terminal_w]
  linarith only [z,mul_le_mul_of_nonneg_left (a p h (toTime k t)).1 u.le]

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
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

variable {T' T'' : ℝ}


/-- Restriction of a time weight `ρ` on `[0, T]` (a positive continuous function) to the shorter
interval `[0, T']`, `T' ≤ T`. -/
def trimClock (k : T'≤T) (ρ : Clock T) : Clock T' :=
  ⟨cutLine k ρ.w,fun t => ρ.pos (toTime k t)⟩

/-- Restriction in time preserves weighted local bounds: if `f` vanishes outside `S` and `f` divided
by the weight `ρ` has the Gevrey bound of radius `r` and size `A` (`Fast S ρ r A f`), then the
restriction of `f` to `[0, T']`, `T' ≤ T`, satisfies `Fast S (trimClock k ρ) r A`. -/
lemma Fast.cut (a : Fast S ρ r A f) (k : T'≤T) :
    Fast S (trimClock k ρ) r A (Fiber.cut k f) := by
  refine ⟨?_,a.bound.cut k⟩
  intro p i
  change cutLine k (f p) = 0
  rw [a.support p i,map_zero]

/-- Unweighted bound on a shorter interval: if `Fast S ρ r A f`, `T' ≤ T`, and the weight satisfies
`ρ t ≤ B` for all `t ∈ [0, T']` with `0 ≤ B`, then the restriction of `f` to `[0, T']` has the
Gevrey bound `Bound r (B * A)` in the sup norm. -/
lemma Fast.plain_cut (a : Fast S ρ r A f) (k : T'≤T) (b : ∀ t : Time T',
    ρ.w (toTime k t) ≤ B) (j : 0≤B) : Bound r (B*A) (Fiber.cut k f) := by
  apply (a.cut k).plain
  apply (ContinuousMap.norm_le _ j).mpr
  intro t
  change ‖ρ.w (toTime k t)‖ ≤ B
  rw [Real.norm_eq_abs,abs_of_pos (ρ.pos _)]
  exact b _

/-- Energy bound on a shorter interval: if `Fast S ρ r A f`, the physical slices of `S` lie, locally
uniformly, in compact sets of area at most `K²` (`Tile ι S K`), `T' ≤ T`, and `ρ t ≤ B` for all `t ∈
[0, T']` with `0 ≤ B`, then the restriction of `f` to `[0, T']` satisfies `Energy ι r (K * (B *
A))`. -/
lemma Fast.energy_cut (a : Fast S ρ r A f) (w : Tile ι S K) (k : T'≤T)
    (b : ∀ t : Time T', ρ.w (toTime k t) ≤ B) (j : 0≤B) :
    Energy ι r (K*(B*A)) (Fiber.cut k f) :=
  (a.cut k).support.energy w (a.plain_cut k b j)

/-- Directional derivative at half the radius: if `Fast S ρ r A f`, `S` is closed and `‖x‖ ≤ q`,
then the derivative `column x f` of `f` in the label direction `x` satisfies `Fast S ρ (r / 2) (q *
(tax r (r / 2) * A))`, where `tax r (r / 2) = 16 / r`. -/
lemma Fast.halfColumn {q : ℝ} (a : Fast S ρ r A f) (b : IsClosed S)
    (x : P) (y : ‖x‖ ≤ q) :
    Fast S ρ (r/2) (q*(tax r (r/2)*A)) (Fiber.column x f) :=
  a.col b x (half_pos a.rad) (half_lt_self a.rad) y

/-- Change of weight combined with restriction in time: if `Fast S ρ r A f`, `T' ≤ T`, and `ν` is a
weight on `[0, T']` with `ρ t ≤ B * ν t` for all `t ∈ [0, T']`, where `0 ≤ B`, then the restriction
of `f` to `[0, T']` satisfies `Fast S ν r (B * A)`. -/
lemma Fast.rebase (a : Fast S ρ r A f) {ν : Clock T'} (k : T'≤T) (b : ∀ t : Time T',
    ρ.w (toTime k t) ≤ B*ν.w t) (j : 0≤B) :
    Fast S ν r (B*A) (Fiber.cut k f) := (a.cut k).change b j

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- On a shorter interval the initial weight of a beam is dominated by the terminal weight with
constant `1`: for `e > 0`, `N ≥ 0`, `0 < T' ≤ T` and every label `p`, the restriction to `[0, T']`
of the gauge `e * d.amp p` of `d.first u` is at most the gauge `N + e * d.amp p` of `d.terminal ht'
k u z` at every time. -/
lemma Beam.subclock (d : Beam ht M H l β) (u : 0<e) (z : 0≤N)
    (ht' : 0<T') (k : T'≤T) (p : P) :
    domin (trimClock k (gauges (d.first u) p)) (gauges (d.terminal ht' k u z) p) 1 := by
  intro t
  change (gauges (d.first u) p).w (toTime k t) ≤ _
  rw [one_mul,d.gauge_eq,d.terminal_w]
  exact le_add_of_nonneg_left z

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

/-- Admissible radii. `Broad m r` says that the sequence of radii `r` is eventually positive along
the horizon `m` and that `1 / r` has a finite growth rate at index 18: there is a real `a` with
`Growth m 18 a (1 / r)`, i.e. for every `b > a` eventually `1 / r x ≤ exp (b * (119 / 100) ^ idx
x)`. Since index 18 lies strictly below the index 19 at which constants are measured (`Cost`), the
reciprocal of such a radius has rate at most zero at index 19 (`Broad.inv`). -/
def Broad (m : Horizon ℕ) (r : ℕ → ℝ) :=
  (∀ᶠ x in m.along, 0 < r x) ∧ ∃ a : ℝ, Growth m 18 a (fun x => (r x)⁻¹)

/-- `Cost m a v` says that the sequence `v` has growth rate at most `a` at the index 19: for every
`b > a`, eventually `|v x| ≤ exp (b * (120 / 100) ^ idx x)` along `m`. Constants are measured in
this way throughout `Phase`, so that factors of rate zero are free. -/
abbrev Cost (m : Horizon ℕ) (a : ℝ) (v : ℕ → ℝ) := Growth m 19 a v

namespace Broad
/-- A constant positive radius `a > 0` is admissible. -/
lemma constant (m : Horizon ℕ) (h : 0 < a) : Broad m (fun _ => a) :=
  ⟨Eventually.of_forall fun _ => h,0,Growth.num _ _ _⟩

/-- An admissible radius is eventually positive along `m`. -/
lemma pos (h : Broad m r) : ∀ᶠ i in m.along, 0 < r i := h.1

/-- Half of an admissible radius is admissible. -/
lemma half (h : Broad m r) : Broad m (fun i => r i/2) := by
  obtain ⟨p,a,k⟩ := h
  exact ⟨p.mono fun _ i => half_pos i,a,k.halfInv⟩

/-- The pointwise minimum of two admissible radii is admissible. -/
lemma inf (h : Broad m r) (k : Broad m s) : Broad m (fun x => min (r x) (s x)) := by
  obtain ⟨p,a,i⟩ := h
  obtain ⟨q,b,j⟩ := k
  refine ⟨(p.and q).mono fun _ t => lt_min t.1 t.2,max a b,?_⟩
  apply ((i.weaken (le_max_left _ _)).max (j.weaken (le_max_right _ _))).upto
  filter_upwards [p,q] with x l w
  rw [abs_of_pos (inv_pos.mpr (lt_min l w))]
  apply le_trans _ (le_abs_self _)
  rcases le_total (r x) (s x) with h|h
  · rw [min_eq_left h];exact le_max_left _ _
  rw [min_eq_right h];exact le_max_right _ _

/-- The reciprocal of an admissible radius has rate at most zero at index 19. -/
lemma inv (h : Broad m r) : Cost m 0 (fun i => (r i)⁻¹) := by
  obtain ⟨_,_,k⟩ := h
  exact k.up (by decide)

/-- For an admissible radius `r`, the derivative loss factor `tax (r i) (r i / 2) = 16 / r i` for
halving the radius has rate at most zero at index 19. -/
lemma tax (h : Broad m r) : Cost m 0 (fun i => Fiber.tax (r i) (r i/2)) :=
  h.inv.taxG

/-- For an admissible radius `r` and mesh exponents `d` growing at most linearly in the index
(`Dimension m d`), the constants `3 * price (r i) (d i + 1)`, where `price s d = (64 d² / s) ^ d`,
have rate at most zero at index 19. This is the factor by which `Energy.mesh` turns an energy bound
into a multiplier bound. -/
lemma fee {d : ℕ → ℕ} (h : Broad m r) (b : Dimension m d) :
    Cost m 0 (fun i => 3*price (r i) (d i+1)) := by
  obtain ⟨_,_,k⟩ := h
  obtain ⟨C,N,q⟩ := b
  exact (Growth.num _ _ _).mul (k.priceUp (by decide : 18 < 19)
    ⟨C,N+1,q.mono fun _ w => by omega⟩)

end Broad

/-- `Gauge m a q` says that the property `q i r A` of an index `i`, a radius `r` and a constant `A`
holds eventually at admissible radii with constants of rate at most `a`: there are sequences `r` and
`u` with `Broad m r`, `Cost m a u` and `q i (r i) (u i)` for eventually all `i` along `m`. -/
def Gauge (m : Horizon ℕ) (a : ℝ) (q : ℕ → ℝ → ℝ → Prop) : Prop :=
  ∃ r u, Broad m r ∧ Cost m a u ∧ ∀ᶠ i in m.along, q i (r i) (u i)

/-- A property `q i r A` of an index, a radius and a constant is flexible if it survives decreasing
the radius to any positive `s ≤ r` and increasing the constant to any `v ≥ A`. -/
def Flexible (q : ℕ → ℝ → ℝ → Prop) :=
  ∀ i r u, q i r u → ∀ s v, 0 < s → s ≤ r → u ≤ v → q i s v

namespace Gauge
variable {p q t : ℕ → ℝ → ℝ → Prop}
/-- If `Gauge m a p` holds and eventually `p i r u` implies `q i r u` for all `r` and `u`, then
`Gauge m a q` holds. -/
lemma map (h : Gauge m a p)
    (e : ∀ᶠ i in m.along, ∀ r u, p i r u → q i r u) : Gauge m a q := by
  obtain ⟨r,u,hr,hu,k⟩ := h
  exact ⟨r,u,hr,hu,(k.and e).mono fun i v => v.2 _ _ v.1⟩

/-- If `Gauge m a p` holds and `p i r u` implies a statement `Q i` not involving the radius and the
constant, then `Q i` holds eventually along `m`. -/
lemma ev (h : Gauge m a p) {Q : ℕ → Prop}
    (e : ∀ i r u, p i r u → Q i) : ∀ᶠ i in m.along, Q i := by
  obtain ⟨r,u,hr,hu,k⟩ := h
  exact k.mono fun i v => e i _ _ v

/-- The rate in `Gauge` may be increased: `Gauge m a p` and `a ≤ b` give `Gauge m b p`. -/
lemma weaken (h : Gauge m a p) (k : a ≤ b) : Gauge m b p := by
  obtain ⟨r,u,hr,hu,t⟩ := h
  exact ⟨r,u,hr,hu.weaken k,t⟩

/-- Two flexible properties that both hold in the sense of `Gauge m a` hold simultaneously in that
sense, with a common radius (the minimum of the two) and a common constant (the maximum). -/
lemma pair (h : Gauge m a p) (k : Gauge m a q)
    (hp : Flexible p) (hq : Flexible q) :
    Gauge m a (fun i r u => p i r u ∧ q i r u) := by
  obtain ⟨r,u,hr,hu,h₁⟩ := h
  obtain ⟨s,v,hs,hv,h₂⟩ := k
  refine ⟨_,_,hr.inf hs,hu.max hv,?_⟩
  filter_upwards [h₁,h₂,(hr.inf hs).pos] with i f g w
  exact ⟨hp i _ _ f _ _ w (min_le_left _ _) (le_max_left _ _),
    hq i _ _ g _ _ w (min_le_right _ _) (le_max_right _ _)⟩

/-- Combination rule. Let `p` and `q` be flexible with `Gauge m a p` and `Gauge m b q`. Suppose that
the operation `f` on constants sends sequences of rates at most `a` and `b` to a sequence of rate at
most `c`, and that `p i r u` and `q i r v` imply `t i r (f u v)`. Then `Gauge m c t`. The rules for
sums and products of bounds are instances. -/
lemma combine (h : Gauge m a p) (k : Gauge m b q)
    (hp : Flexible p) (hq : Flexible q) (f : ℝ → ℝ → ℝ)
    (g : ∀ u v, Cost m a u → Cost m b v → Cost m c (fun i => f (u i) (v i)))
    (e : ∀ i r u v, p i r u → q i r v → t i r (f u v)) :
    Gauge m c t := by
  obtain ⟨r,u,hr,hu,h₁⟩ := h
  obtain ⟨s,v,hs,hv,h₂⟩ := k
  refine ⟨_,_,hr.inf hs,g u v hu hv,?_⟩
  filter_upwards [h₁,h₂,(hr.inf hs).pos] with i z y w
  exact e _ _ _ _ (hp i _ _ z _ _ w (min_le_left _ _) le_rfl)
    (hq i _ _ y _ _ w (min_le_right _ _) le_rfl)

/-- A flexible property that holds in the sense of `Gauge m a` can be realized with admissible radii
that are eventually at most any prescribed admissible radius `s`. -/
lemma fit (h : Gauge m a p) (k : Broad m s) (hp : Flexible p) :
    ∃ r u, Broad m r ∧ Cost m a u ∧ ∀ᶠ i in m.along, p i (r i) (u i) ∧ r i ≤ s i := by
  obtain ⟨r,u,hr,hu,k'⟩ := h
  refine ⟨_,_,hr.inf k,hu,?_⟩
  filter_upwards [k',(hr.inf k).pos] with i e z
  exact ⟨hp i _ _ e _ _ z (min_le_left _ _) le_rfl,min_le_right _ _⟩

end Gauge
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

/-- A sequence of settings, indexed by `i : ℕ`, in which the fields of one stage live. For each `i`
it gives a real normed space `P i` of labels (independent parameters), a time interval `[0, T i]`, a
continuous linear map `ι i` of the plane into `P i` giving the physical translations, and a set `Γ
i` of periods containing `0`, together with exponents `d i` that grow at most linearly with the
index of the horizon `m` and for which `Mesh (ι i) (Γ i) (d i)` holds. The instance fields `grp` and
`modu` carry the normed space structure of `P i`. -/
structure Deck (m : Horizon ℕ) where
  /-- The space of labels (independent parameters) at the index `i`. -/
  P : ℕ → Type
  /-- The normed group structure of `P i`. -/
  [grp : ∀ i, NormedAddCommGroup (P i)]
  /-- The real normed space structure of `P i`. -/
  [modu : ∀ i, NormedSpace ℝ (P i)]
  /-- The length `T i` of the time interval `[0, T i]` at the index `i`. -/
  T : ℕ → ℝ
  /-- Every time interval has positive length. -/
  ht : ∀ i, 0 < T i
  /-- The linear map of the plane into `P i` giving the physical translations. -/
  ι : ∀ i, Hom Plane (P i)
  /-- The set `Γ i` of periods in `P i`. -/
  Γ : ∀ i, Set (P i)
  /-- The exponent of the mesh at the index `i`; `push` increases it by one. -/
  d : ℕ → ℕ
  /-- The exponents grow at most linearly: `d i ≤ C * m.idx i + N` eventually for some `C`, `N`. -/
  dim : Dimension m d
  /-- The image of the plane under `ι i` is covered modulo the periods `Γ i` at polynomial cost of
  exponent `d i` (see `Mesh`). -/
  mesh : ∀ i, Mesh (ι i) (Γ i) (d i)
  /-- The zero label is a period. -/
  origin : ∀ i, (0 : P i) ∈ Γ i

attribute [instance] Deck.grp Deck.modu

namespace Deck
variable (D : Deck m)

/-- A family of scalar fields on the deck: for each `i` a map from the labels `P i` to the
continuous real functions of time on `[0, T i]`. -/
abbrev Fn := ∀ i, Field (D.P i) (D.T i)
/-- A family of label directions: an element of `P i` for each `i`. -/
abbrev Dir := ∀ i, D.P i
/-- A family of plane vector fields (two scalar components) on the deck. -/
abbrev F2 := ∀ i, Vec (D.P i) (D.T i)
/-- A family of 2×2 matrix fields on the deck. -/
abbrev F4 := ∀ i, Mat (D.P i) (D.T i)
/-- A family of scalar triples on the deck (a field with slots for its first two time derivatives).
-/
abbrev J1 := ∀ i, Jet (D.P i) (D.T i)
/-- A family of vector triples on the deck (slots for displacement, velocity and acceleration). -/
abbrev J2 := ∀ i, Body (D.P i) (D.T i)
/-- A family of matrix triples on the deck (a matrix field with slots for its first two time
derivatives). -/
abbrev J4 := ∀ i, Tensor (D.P i) (D.T i)

/-- The deck with one more angle. Given linear forms `φ i` on the plane (the covectors of the new
phase), the label space becomes `P i × ℝ`, the physical translations become `x ↦ (ι i x, φ i x)`,
the periods become `Γ i × ℤ`, and the mesh exponent increases by one (`Mesh.more`). The time
intervals are unchanged. -/
def push (φ : ℕ → Hom Plane ℝ) : Deck m where
  P i := D.P i × ℝ
  T := D.T
  ht := D.ht
  ι i := (D.ι i).prod (φ i)
  Γ i := nextPeriods (D.Γ i)
  d i := D.d i+1
  dim := by
    obtain ⟨c,n,e⟩ := D.dim
    exact ⟨c,n+1,e.mono fun _ k => by dsimp; omega⟩
  mesh i := (D.mesh i).more (φ i)
  origin i := ⟨D.origin i,0,Int.cast_zero⟩

/-- The deck `D` with its time lengths replaced by a positive sequence `U`; everything else is
unchanged. No relation between `U` and `D.T` is required in the definition; it is used with `U i ≤
D.T i` (see `Prefix`). -/
def through (U : ℕ → ℝ) (ht : ∀ i, 0 < U i) : Deck m :=
  { D with T := U, ht := ht }

end Deck

variable {D : Deck m} {η : Bool} {f g h : D.Fn}

/-- The bounds at the index `i`, with radius `r` and constant `A`, that define the order of a family
`f` on the deck `D`. In both modes `f i` is invariant under the periods `Γ i` and has the multiplier
bound `Mult (ι i) r A` (the Gevrey bound `Bound r A` in the sup norm, together with a family
recording the physical profiles `x ↦ f i (p + ι i x) t` as bounded continuous functions, continuous
in time). In the mode `η = true` it has in addition the energy bound `Energy (ι i) r A` (`f i` is
continuous and represents a family of `L²(ℝ²)`-valued paths with the Gevrey bound `Bound r A`). -/
structure Checks (D : Deck m) (η : Bool) (f : D.Fn) (i : ℕ) (r A : ℝ) : Prop where
  /-- The field `f i` is invariant under the periods `Γ i`. -/
  per : Repeats (D.Γ i) (f i)
  /-- The field `f i` has the multiplier bound with radius `r` and constant `A`. -/
  mult : Mult (D.ι i) r A (f i)
  /-- In the energy mode `η = true`, the field `f i` has the energy bound with radius `r` and
  constant `A`. -/
  en : η=true → Energy (D.ι i) r A (f i)

/-- `Checks D η f` is flexible: the bounds persist when the radius is decreased to a positive value
and the constant is increased. -/
lemma Checks.flex (D : Deck m) (η : Bool) (f : D.Fn) : Flexible (Checks D η f) :=
  fun _ _ _ h _ _ a b c =>
    ⟨h.per,(h.mult.shrink a b).mono c,fun k => ((h.en k).shrink a b).mono c⟩

/-- The family `f` has order `a` on the deck `D` (the companion's definition of order): there are
admissible radii `r` and constants `u` of rate at most `a` at index 19 such that eventually `f i` is
periodic with the multiplier bound `Mult (ι i) (r i) (u i)` and, in the energy mode `η = true`, also
the energy bound `Energy (ι i) (r i) (u i)`. Radii and constants may vary with `i`, and only
eventual bounds along `m` are asserted. -/
def Order (D : Deck m) (η : Bool) (a : ℝ) (f : D.Fn) :=
  Gauge m a (Checks D η f)

namespace Order

/-- Constructor for `Order`: admissible radii `r`, constants `u` of rate at most `a`, and the bounds
`Checks D η f i (r i) (u i)` for eventually all `i` give `Order D η a f`. -/
lemma mk {r u : ℕ → ℝ} (p : Broad m r) (k : Cost m a u)
    (h : ∀ᶠ i in m.along, Checks D η f i (r i) (u i)) : Order D η a f :=
  ⟨r,u,p,k,h⟩

/-- Energy bounds alone give order in the energy mode. If, for admissible radii `r` and constants
`u` of rate at most `a`, eventually `f i` is periodic with `Energy (ι i) (r i) (u i)`, then `Order D
true a f`. The multiplier bound is recovered from the mesh of the deck (`Energy.mesh`) at the radius
`min (r i) 1 / 2`, at no extra rate because the mesh exponent grows at most linearly. -/
lemma energy (p : Broad m r) (k : Cost m a u)
    (h : ∀ᶠ i in m.along, Repeats (D.Γ i) (f i) ∧ Energy (D.ι i) (r i) (u i) (f i)) :
    Order D true a f := by
  have j := (p.inf (Broad.constant m zero_lt_one)).half
  have w := (j.fee D.dim).mul_left k
  refine mk j (w.max k) ?_
  filter_upwards [h,j.pos] with i y z
  have l : min (r i) 1/2 ≤ 1 := by linarith [min_le_right (r i) 1]
  have t : 2*(min (r i) 1/2) ≤ r i := by linarith [min_le_left (r i) 1]
  exact ⟨y.1,(y.2.mesh (D.mesh i) y.1 z l t).mono (le_max_left _ _),
    fun _ => (y.2.shrink z (by linarith)).mono (le_max_right _ _)⟩

/-- Multiplier bounds give order in the multiplier mode: if, for admissible radii `r` and constants
`u` of rate at most `a`, eventually `f i` is periodic with `Mult (ι i) (r i) (u i)`, then `Order D
false a f`. -/
lemma mult (p : Broad m r) (k : Cost m a u)
    (h : ∀ᶠ i in m.along, Repeats (D.Γ i) (f i) ∧ Mult (D.ι i) (r i) (u i) (f i)) :
    Order D false a f :=
  mk p k (h.mono fun _ y => ⟨y.1,y.2,by simp⟩)

/-- Order `a` in either mode implies order `a` in the multiplier mode `η = false`. -/
lemma forget (h : Order D η a f) : Order D false a f :=
  Gauge.map h (Eventually.of_forall fun _ _ _ y => ⟨y.per,y.mult,by simp⟩)

/-- Order `a` implies order `b` for every `b ≥ a`, in the same mode. -/
lemma weaken (h : Order D η a f) (k : a ≤ b) : Order D η b f := Gauge.weaken h k

/-- The fields of a family of some order are eventually `C^∞` in the label. -/
lemma reg (h : Order D η a f) : ∀ᶠ i in m.along, Reg (f i) :=
  Gauge.ev h (fun _ _ _ y => y.mult.sup.smooth)

/-- The fields of a family of some order are eventually invariant under the periods of the deck. -/
lemma recurring (h : Order D η a f) : ∀ᶠ i in m.along, Repeats (D.Γ i) (f i) :=
  Gauge.ev h (fun _ _ _ y => y.per)

/-- Order depends only on eventual values: if `f` has order `a` and `f i = g i` eventually along
`m`, then `g` has order `a` in the same mode. -/
lemma congr (h : Order D η a f) (k : ∀ᶠ i in m.along, f i = g i) : Order D η a g := by
  apply Gauge.map h
  filter_upwards [k] with i e
  rintro r u ⟨b,c,d⟩
  rw [e] at b c d
  exact ⟨b,c,d⟩

/-- The bounds of a family of order `a` can be realized with admissible radii that are eventually at
most any prescribed admissible radius `s`. -/
lemma fit (h : Order D η a f) (j : Broad m s) :
    ∃ r u, Broad m r ∧ Cost m a u ∧
      ∀ᶠ i in m.along, Checks D η f i (r i) (u i) ∧ r i ≤ s i :=
  Gauge.fit h j (Checks.flex _ _ _)

end Order
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} {η : Bool} {f g h : D.Fn}

namespace Order

/-- The zero family has every order `a`, in both modes. -/
lemma zero (D : Deck m) (η : Bool) (a : ℝ) : Order D η a 0 := by
  have q : Cost m a 0 := by
    intro b _
    exact Eventually.of_forall fun i => (abs_zero (α:=ℝ)).le.trans (level_pos _ _ _).le
  exact mk (Broad.constant _ zero_lt_one) q (Eventually.of_forall fun _ =>
    ⟨Repeats.zero,Mult.zero zero_lt_one,fun _ => Energy.zero zero_lt_one⟩)

/-- The constant family `1` has order zero in the multiplier mode. -/
lemma one (D : Deck m) : Order D false 0 1 :=
  mult (Broad.constant _ zero_lt_one) (Growth.num _ _ 1)
    (Eventually.of_forall fun _ => ⟨Repeats.one,Mult.one zero_lt_one⟩)

/-- The sum of two families of order `a` in the same mode has order `a`. -/
lemma add (i : Order D η a f) (j : Order D η a g) : Order D η a (f+g) := by
  apply Gauge.combine i j (Checks.flex _ _ _) (Checks.flex _ _ _) (· + ·) (fun _ _ l h => l.plus h)
  intro x r u v l h
  exact ⟨l.per.add h.per,l.mult.add h.mult,fun e => (l.en e).add (h.en e)⟩

/-- The negative of a family of order `a` has order `a`. -/
lemma neg (i : Order D η a f) : Order D η a (-f) :=
  Gauge.map i (Eventually.of_forall fun _ _ _ l =>
    ⟨l.per.neg,l.mult.neg,fun e => (l.en e).neg⟩)

/-- The difference of two families of order `a` in the same mode has order `a`. -/
lemma sub (i : Order D η a f) (j : Order D η a g) : Order D η a (f-g) := by
  rw [sub_eq_add_neg]
  exact i.add j.neg

/-- Product rule: if `f` has order `a` in the multiplier mode and `g` has order `b` in the mode `η`,
then `f * g` has order `a + b` in the mode `η`. In particular an energy bound on one factor suffices
for an energy bound on the product. -/
lemma times (i : Order D false a f) (j : Order D η b g) : Order D η (a+b) (f*g) := by
  apply Gauge.combine i j (Checks.flex _ _ _) (Checks.flex _ _ _) (· * ·) (fun _ _ l h => l.times h)
  intro x r u v l h
  exact ⟨l.per.mul h.per,l.mult.mul h.mult,fun e => (h.en e).mul l.mult⟩

/-- Multiplication on the left by a multiplier `f` of order zero preserves order `a` in either mode.
-/
lemma mul (i : Order D false 0 f) (j : Order D η a g) : Order D η a (f*g) :=
  (i.times j).weaken (zero_add _).le

/-- Multiplication on the right by a multiplier `g` of order zero preserves order `a` in either
mode. -/
lemma mul' (i : Order D η a f) (j : Order D false 0 g) : Order D η a (f*g) := by
  rw [mul_comm];exact j.mul i

/-- If `f` has order `a` in the multiplier mode and `g` has order zero in the mode `η`, then `f * g`
has order `a` in the mode `η`. -/
lemma prod (i : Order D false a f) (j : Order D η 0 g) : Order D η a (f*g) :=
  (i.times j).weaken (add_zero _).le

/-- Scalar factors: if `f` has order `a` and the real scalars `u x` have rate at most `b` at index
19, then the family `x ↦ u x • f x` has order `b + a`. -/
lemma smul (i : Order D η a f) (j : Cost m b u) :
    Order D η (b+a) (fun x => u x • f x) := by
  obtain ⟨r,v,h,k,t⟩ := i
  exact mk h (j.abs.times k) (t.mono fun _ l =>
    ⟨l.per.scale _,l.mult.scale _,fun e => (l.en e).scale _⟩)

/-- Multiplication by real scalars `u x` of rate at most zero preserves the order. -/
lemma scale (i : Order D η a f) (j : Cost m 0 u) :
    Order D η a (fun x => u x • f x) := (i.smul j).weaken (zero_add _).le

/-- Derivatives in label directions: if `f` has order `a` and the norms of the directions `y x ∈ P
x` have rate at most `b`, then the directional derivatives `column (y x) (f x)` form a family of
order `b + a`. The radius is halved, and the resulting loss factor has rate zero (`Broad.tax`). -/
lemma column (i : Order D η a f) {y : D.Dir} (j : Cost m b (fun x => ‖y x‖)) :
    Order D η (b+a) (fun x => Fiber.column (y x) (f x)) := by
  obtain ⟨r,v,h,k,t⟩ := i
  refine mk h.half (j.times (h.tax.mul_left k)) ?_
  filter_upwards [t,h.pos] with x l p
  exact ⟨l.per.col _,l.mult.col _ (half_pos p) (half_lt_self p) le_rfl,
    fun e => (l.en e).col _ (half_pos p) (half_lt_self p) le_rfl⟩

/-- A derivative in label directions whose norms have rate at most zero preserves the order. -/
lemma col (i : Order D η a f) {y : D.Dir} (j : Cost m 0 (fun x => ‖y x‖)) :
    Order D η a (fun x => Fiber.column (y x) (f x)) :=
  (i.column j).weaken (zero_add _).le

/-- Lifting to the next angle preserves the order: if `f` has order `a` on `D`, then the fields `(p,
z) ↦ f x p`, constant in the new angle `z`, form a family of order `a` on `D.push φ`, for arbitrary
covectors `φ`. -/
lemma up (i : Order D η a f) (φ : ℕ → Hom Plane ℝ) :
    Order (D.push φ) η a (fun x => Fiber.up (f x)) :=
  Gauge.map i (Eventually.of_forall fun x _ _ l =>
    ⟨l.per.up,l.mult.up (φ x),fun e => (l.en e).up (φ x)⟩)

/-- Restriction in time preserves the order: if `f` has order `a` on `D` and `0 < U x ≤ D.T x` for
all `x`, then the restrictions of `f x` to `[0, U x]` form a family of order `a` on the deck
`D.through U ht`. -/
lemma cut (i : Order D η a f) {U : ℕ → ℝ} (ht : ∀ x, 0 < U x) (l : ∀ x, U x ≤ D.T x) :
    Order (D.through U ht) η a (fun x => Fiber.cut (l x) (f x)) :=
  Gauge.map i (Eventually.of_forall fun x _ _ h =>
    ⟨h.per.cut (l x),h.mult.cut (l x),fun e => (h.en e).cut (l x)⟩)

end Order

end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} {η : Bool} {f g h : D.Fn}

/-- Approximation to arbitrary order: `Approx D η q f` says that for every real `a`, in particular
every negative one, there is a family `g` with the property `q` such that `f - g` has order `a` in
the mode `η`. The approximant may depend on `a`. -/
def Approx (D : Deck m) (η : Bool) (q : D.Fn → Prop) (f : D.Fn) : Prop :=
  ∀ a : ℝ, ∃ g, q g ∧ Order D η a (f-g)

namespace Approx
variable {p q t : D.Fn → Prop}

/-- A family with the property `q` is approximated by `q` (by itself, with zero error). -/
lemma of_mem (h : q f) : Approx D η q f := by
  intro a
  refine ⟨f,h,?_⟩
  rw [sub_self]
  exact Order.zero ..

/-- Approximation by `q` implies approximation by any property `p` implied by `q`. -/
lemma map (i : Approx D η q f) (k : ∀ g, q g → p g) : Approx D η p f := by
  intro a
  obtain ⟨g,h,j⟩ := i a
  exact ⟨g,k _ h,j⟩

/-- If every family with the property `q` has order zero in the mode `η`, then every family
approximated by `q` in that mode has order zero. -/
lemma order (i : Approx D η q f) (k : ∀ g, q g → Order D η 0 g) :
    Order D η 0 f := by
  obtain ⟨g,h,j⟩ := i 0
  simpa only [sub_add_cancel] using j.add (k _ h)

/-- Repeated approximation does not enlarge the class: a family approximated by families that are
themselves approximated by `q` is approximated by `q` (the triangle inequality at each requested
order). -/
lemma close (i : Approx D η (Approx D η q) f) : Approx D η q f := by
  intro a
  obtain ⟨g,h,j⟩ := i a
  obtain ⟨v,u,w⟩ := h a
  exact ⟨v,u,by simpa only [sub_add_sub_cancel] using j.add w⟩

/-- Approximation depends only on eventual values: if `f` is approximated by `q` and `f i = g i`
eventually along `m`, then `g` is approximated by `q`. -/
lemma congr (i : Approx D η q f) (k : ∀ᶠ i in m.along, f i = g i) : Approx D η q g := by
  intro a
  obtain ⟨v,u,w⟩ := i a
  exact ⟨v,u,w.congr (k.mono fun _ eq => congrArg (· - _) eq)⟩

/-- Passage to the multiplier mode: if `f` is approximated by `q` in the mode `η` and `q` implies
`t`, then `f` is approximated by `t` in the mode `η = false`. -/
lemma forget (i : Approx D η q f) (k : ∀ g, q g → t g) : Approx D false t f := by
  intro a
  obtain ⟨v,u,w⟩ := i a
  exact ⟨v,k _ u,w.forget⟩

/-- Sums of approximations: if `f` is approximated by `p`, `g` by `q`, and the sum of a family with
`p` and a family with `q` has the property `t`, then `f + g` is approximated by `t`. -/
lemma add (i : Approx D η p f) (j : Approx D η q g)
    (k : ∀ f g, p f → q g → t (f+g)) : Approx D η t (f+g) := by
  intro a
  obtain ⟨v,u,w⟩ := i a
  obtain ⟨z,y,x⟩ := j a
  exact ⟨v+z,k v z u y,by rw [show f+g-(v+z)=f-v+(g-z) by abel];exact w.add x⟩

/-- Negation of approximations: if `f` is approximated by `q` and the negative of a family with `q`
has the property `t`, then `-f` is approximated by `t`. -/
lemma neg (i : Approx D η q f)
    (k : ∀ f, q f → t (-f)) : Approx D η t (-f) := by
  intro a
  obtain ⟨v,u,w⟩ := i a
  exact ⟨-v,k _ u,by rw [show -f - -v = -(f-v) by abel];exact w.neg⟩

/-- Scalar factors in approximations: if `f` is approximated by `q`, the real scalars `u x` have
rate at most zero at index 19, and scaling a family with `q` by `u` gives a family with `t`, then `x
↦ u x • f x` is approximated by `t`. -/
lemma scale (i : Approx D η q f) (j : Cost m 0 u)
    (k : ∀ f, q f → t (fun x => u x • f x)) :
    Approx D η t (fun x => u x • f x) := by
  intro a
  obtain ⟨v,l,w⟩ := i a
  exact ⟨_,k v l,(w.scale j).congr (Eventually.of_forall fun i =>
    smul_sub (u i) (f i) (v i))⟩

/-- Products of approximations. Let `f` be approximated by `p` in the multiplier mode and `g` by `q`
in the mode `η`, where every family with `p` has order zero as a multiplier and every family with
`q` has order zero in the mode `η`. If the product of a family with `p` and a family with `q` has
the property `t`, then `f * g` is approximated by `t` in the mode `η`. -/
lemma mul (i : Approx D false p f) (j : Approx D η q g)
    (hp : ∀ f, p f → Order D false 0 f) (hq : ∀ g, q g → Order D η 0 g)
    (k : ∀ f g, p f → q g → t (f*g)) : Approx D η t (f*g) := by
  intro a
  obtain ⟨v,u,w⟩ := i a
  obtain ⟨z,y,x⟩ := j a
  refine ⟨v*z,k v z u y,?_⟩
  rw [show f*g-v*z = (f-v)*g+v*(g-z) by rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact (w.prod (j.order hq)).add ((hp _ u).mul x)

/-- Label derivatives of approximations. Let `f` be approximated by `q`, where every family with `q`
has order zero, and let the norms of the label directions `y x` have rate at most zero. If the
directional derivative along `y` of a family with `q` has the property `t`, then `x ↦ column (y x)
(f x)` is approximated by `t`. -/
lemma col {y : D.Dir} (i : Approx D η q f) (j : Cost m 0 (fun x => ‖y x‖))
    (k : ∀ g, q g → t (fun x => column (y x) (g x)))
    (hp : ∀ g, q g → Order D η 0 g) : Approx D η t (fun x => column (y x) (f x)) := by
  intro a
  obtain ⟨v,u,w⟩ := i a
  refine ⟨_,k _ u,(w.col j).congr ?_⟩
  filter_upwards [(i.order hp).reg,(hp v u).reg] with x e l
  exact col_sub _ e l

/-- Restriction in time of approximations: if `f` is approximated by `q` on `D`, `0 < U x ≤ D.T x`
for all `x`, and the restriction to the intervals `[0, U x]` of a family with `q` has the property
`p'`, then the restriction of `f` is approximated by `p'` on the deck `D.through U ht`. -/
lemma cut {U : ℕ → ℝ} (i : Approx D η q f) (ht : ∀ x, 0 < U x) (l : ∀ x, U x ≤ D.T x)
    {p' : (D.through U ht).Fn → Prop} (k : ∀ g, q g → p' (fun x => Fiber.cut (l x) (g x))) :
    Approx (D.through U ht) η p' (fun x => Fiber.cut (l x) (f x)) := by
  intro a
  obtain ⟨v,u,w⟩ := i a
  exact ⟨_,k _ u,w.cut ht l⟩

end Approx
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} {η : Bool} {f g h : D.Fn}

/-- The support and the time weight of the local terms of one insertion: for each index `i` a closed
set `set i` of labels and a positive continuous weight `clock i` on `[0, D.T i]`. The physical
slices of the support are uniformly small (`Tile` with constant `4`), and the maximum of the weight
has rate at most zero at index 19. -/
structure Cover (D : Deck m) where
  /-- The set of labels outside which the local terms vanish. -/
  set : ∀ i, Set (D.P i)
  /-- The time weight by which the local terms are divided before they are measured. -/
  clock : ∀ i, Clock (D.T i)
  /-- The support is closed. -/
  closed : ∀ i, IsClosed (set i)
  /-- Each physical slice `x ↦ p + ι i x` meets the support, locally uniformly in the label `p`,
  only inside a compact set of area at most `16` (`Tile` with constant `4`). -/
  tile : ∀ i, Tile (D.ι i) (set i) 4
  /-- The sup norm over time of the weight has rate at most zero at index 19. -/
  small : Cost m 0 (fun i => ‖(clock i).w‖)

/-- The cover on the deck with one more angle: the supports become the tubes `set i × ℝ`, containing
the whole new angle, and the time weights are unchanged. -/
def Cover.push (S : Cover D) (φ : ℕ → Hom Plane ℝ) : Cover (D.push φ) where
  set i := tube (S.set i)
  clock := S.clock
  closed i := (S.closed i).prod isClosed_univ
  tile i := (S.tile i).more (φ i)
  small := S.small

/-- The bounds at the index `i`, with radius `r` and constant `A`, that define a local term for the
cover `S`: `f i` is invariant under the periods `Γ i`, vanishes outside `S.set i`, and after
division by the weight `S.clock i` has the Gevrey bound of radius `r` and size `A` in the sup norm
(`Fast`). -/
structure WeightedBound (S : Cover D) (f : D.Fn) (i : ℕ) (r A : ℝ) : Prop where
  /-- The field `f i` is invariant under the periods `Γ i`. -/
  per : Repeats (D.Γ i) (f i)
  /-- The field `f i` vanishes outside the support, and `f i` divided by the weight has the Gevrey
  bound of radius `r` and size `A`. -/
  fast : Fast (S.set i) (S.clock i) r A (f i)

/-- A local term for the cover `S` (companion, "Local terms with a time weight"): eventually `f i`
is periodic, vanishes outside `S.set i`, and after division by the weight `S.clock i` has Gevrey
bounds in the sup norm at admissible radii with constants of rate at most zero at index 19. -/
def Local (S : Cover D) (f : D.Fn) := Gauge m 0 (WeightedBound S f)

/-- `WeightedBound S f` is flexible: it persists when the radius is decreased to a positive value
and the constant is increased. -/
lemma WeightedBound.flex (S : Cover D) (f : D.Fn) : Flexible (WeightedBound S f) :=
  fun _ _ _ k _ _ a b c => ⟨k.per,(k.fast.shrink a b).mono c⟩

variable {S S' : Cover D} {φ : ℕ → Hom Plane ℝ}
  {y z : (D.push φ).Fn}

namespace Local

/-- Constructor for `Local`: admissible radii `r`, constants `u` of rate at most zero, and the
bounds `WeightedBound S f x (r x) (u x)` for eventually all `x` give `Local S f`. -/
lemma mk (i : Broad m r) (j : Cost m 0 u)
    (h : ∀ᶠ x in m.along, WeightedBound S f x (r x) (u x)) : Local S f :=
  ⟨r,u,i,j,h⟩

/-- A local term has order zero in the energy mode: the weight has rate at most zero and the support
has small physical slices, so the weighted bound gives an energy bound, to which `Order.energy`
applies. -/
lemma energy (i : Local S f) : Order D true 0 f := by
  obtain ⟨r,u,h,k,t⟩ := i
  exact Order.energy h ((Growth.num _ _ 4).mul (S.small.mul k))
    (t.mono fun _ l => ⟨l.per,l.fast.energy (S.tile _) le_rfl⟩)

/-- A local term has order zero in either mode. -/
lemma order (i : Local S f) (η : Bool) : Order D η 0 f := by
  cases η
  · exact i.energy.forget
  exact i.energy

/-- The zero family is local for every cover. -/
lemma zero (S : Cover D) : Local S 0 :=
  mk (Broad.constant m zero_lt_one) (Growth.num _ _ 0)
    (Eventually.of_forall fun _ => ⟨Repeats.zero,Fast.zero zero_lt_one⟩)

/-- Being local depends only on eventual values: if `f` is local for `S` and `f i = g i` eventually
along `m`, then `g` is local for `S`. -/
lemma congr (i : Local S f) (k : ∀ᶠ i in m.along, f i = g i) : Local S g := by
  apply Gauge.map i
  filter_upwards [k] with x e
  rintro r u ⟨a,b⟩
  rw [e] at a b
  exact ⟨a,b⟩

/-- The sum of two local terms for `S` is local for `S`. -/
lemma add (i : Local S f) (j : Local S g) : Local S (f+g) := by
  apply Gauge.combine i j (WeightedBound.flex _ _) (WeightedBound.flex _ _) (· + ·)
    (fun _ _ l h => l.plus h)
  intro x r u v l h
  exact ⟨l.per.add h.per,l.fast.add h.fast⟩

/-- The negative of a local term is local. -/
lemma neg (i : Local S f) : Local S (-f) :=
  Gauge.map i (Eventually.of_forall fun _ _ _ l => ⟨l.per.neg,l.fast.neg⟩)

/-- The difference of two local terms for `S` is local for `S`. -/
lemma sub (i : Local S f) (j : Local S g) : Local S (f-g) := by
  rw [sub_eq_add_neg];exact i.add j.neg

/-- The product `f * g` of a local term `f` for `S` with a family `g` of order zero (in either mode;
only its sup bound is used) is local for `S`. -/
lemma mul (i : Local S f) (j : Order D η 0 g) : Local S (f*g) := by
  apply Gauge.combine i j (WeightedBound.flex _ _) (Checks.flex _ _ _) (· * ·)
    (fun _ _ l h => l.mul h)
  intro x r u v l h
  exact ⟨l.per.mul h.per,l.fast.mul h.mult.sup⟩

/-- The product `g * f` of a family `g` of order zero (in either mode) with a local term `f` for `S`
is local for `S`. -/
lemma mul' (i : Local S f) (j : Order D η 0 g) : Local S (g*f) := by
  rw [mul_comm];exact i.mul j

/-- Multiplication by real scalars `u x` of rate at most zero at index 19 preserves local terms. -/
lemma scale (i : Local S f) (j : Cost m 0 u) :
    Local S (fun x => u x • f x) := by
  obtain ⟨r,v,h,k,t⟩ := i
  exact mk h (j.abs.mul k) (t.mono fun _ l => ⟨l.per.scale _,l.fast.scale _⟩)

/-- A derivative in label directions `w x` whose norms have rate at most zero preserves local terms
(the supports are closed, and the radius is halved). -/
lemma col (i : Local S f) {w : D.Dir} (j : Cost m 0 (fun x => ‖w x‖)) :
    Local S (fun x => column (w x) (f x)) := by
  obtain ⟨r,v,h,k,t⟩ := i
  refine mk h.half (j.mul (h.tax.mul k)) ?_
  filter_upwards [t] with x l
  exact ⟨l.per.col _,l.fast.halfColumn (S.closed x) _ le_rfl⟩

/-- The lift of a local term for `S` to the next angle, constant in the new angle, is local for the
cover `S.push φ`. -/
lemma up (i : Local S f) (φ : ℕ → Hom Plane ℝ) :
    Local (S.push φ) (fun x => Fiber.up (f x)) :=
  Gauge.map i (Eventually.of_forall fun _ _ _ l => ⟨l.per.up,l.fast.up⟩)

/-- The average over one period of the new angle of a local term for `S.push φ` is a local term for
`S` on the old deck. -/
lemma mean (i : Local (S.push φ) y) : Local S (fun x => Fiber.mean (y x)) :=
  Gauge.map i (Eventually.of_forall fun _ _ _ l => ⟨l.per.mean,l.fast.mean⟩)

/-- The oscillatory part `y - up (mean y)` in the new angle of a local term for `S.push φ` is again
local for `S.push φ` (the constant doubles). -/
lemma osc (i : Local (S.push φ) y) : Local (S.push φ) (fun x => Fiber.osc (y x)) := by
  obtain ⟨r,v,h,k,t⟩ := i
  exact mk h ((Growth.num _ _ 2).mul k) (t.mono fun _ l => ⟨l.per.osc,l.fast.osc⟩)

/-- The mean-zero primitive in the new angle (`Fiber.prim`) of a local term for `S.push φ` is again
local for `S.push φ` (the constant doubles). -/
lemma prim (i : Local (S.push φ) y) : Local (S.push φ) (fun x => Fiber.prim (y x)) := by
  obtain ⟨r,v,h,k,t⟩ := i
  exact mk h ((Growth.num _ _ 2).mul k) (t.mono fun _ l => ⟨l.per.prim,l.fast.prim⟩)

/-- Change of cover. Let `f` be local for `S`, and let the real numbers `u x` have rate at most
zero. If eventually `S.set x ⊆ S'.set x`, `0 ≤ u x`, and the weight of `S` is at most `u x` times
the weight of `S'` at every time, then `f` is local for `S'`. -/
lemma change (i : Local S f) (j : Cost m 0 u)
    (e : ∀ᶠ x in m.along, S.set x ⊆ S'.set x ∧
      domin (S.clock x) (S'.clock x) (u x) ∧ 0 ≤ u x) : Local S' f := by
  obtain ⟨r,v,h,k,t⟩ := i
  refine mk h (j.mul k) ?_
  filter_upwards [t,e] with x l b
  exact ⟨l.per,(l.fast.subset b.1).change b.2.1 b.2.2⟩

/-- Restriction in time of local terms. Let `f` be local for `S`, let `0 < U x ≤ D.T x` for all `x`,
and let `S'` be a cover of the deck `D.through U ht` whose supports contain those of `S` and whose
weights are the restrictions of the weights of `S` to `[0, U x]`. Then the restrictions of `f x` to
`[0, U x]` form a local term for `S'`. -/
lemma cut {U : ℕ → ℝ} (i : Local S f) (ht : ∀ x, 0 < U x) (l : ∀ x, U x ≤ D.T x)
    {S' : Cover (D.through U ht)} (e : ∀ x, S.set x ⊆ S'.set x)
    (w : ∀ x, trimClock (l x) (S.clock x) = S'.clock x) :
    Local S' (fun x => Fiber.cut (l x) (f x)) := by
  apply Gauge.map i
  apply Eventually.of_forall
  intro x r u h
  refine ⟨h.per.cut _,?_⟩
  rw [← w x]
  exact (h.fast.cut _).subset (e x)

end Local
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} {η : Bool} {f g h : D.Fn}
variable {S S' : Cover D} {φ : ℕ → Hom Plane ℝ}
  {y z : (D.push φ).Fn}

/-- A class of order-zero families on the deck `D`, in a multiplier version (`has false`, the
coefficients) and an energy version (`has true`, the finite-energy quantities), with the closure
properties needed for the classes at successive angles: it contains zero and, as a multiplier, one,
and it is closed under sums, negation, scalars of rate zero, products with a multiplier factor,
derivatives in label directions of rate zero, and approximation to arbitrary order. -/
structure Space (D : Deck m) where
  /-- Membership: `has η f` says that the family `f` belongs to the multiplier version (`η = false`)
  or to the energy version (`η = true`) of the class. -/
  has : Bool → D.Fn → Prop
  /-- Every member has order zero in its mode. -/
  order : ∀ {η f}, has η f → Order D η 0 f
  /-- A member of either version belongs to the multiplier version. -/
  forget : ∀ {η f}, has η f → has false f
  /-- The zero family belongs to both versions. -/
  zero : ∀ η, has η 0
  /-- The constant family `1` belongs to the multiplier version. -/
  one : has false 1
  /-- Each version is closed under sums. -/
  add : ∀ {η f g}, has η f → has η g → has η (f+g)
  /-- Each version is closed under negation. -/
  neg : ∀ {η f}, has η f → has η (-f)
  /-- Each version is closed under multiplication by real scalars `u i` of rate at most zero at
  index 19. -/
  scale : ∀ {η f u}, has η f → Cost m 0 u → has η (fun i => u i • f i)
  /-- The product of a member of the multiplier version with a member of the version `η` is a member
  of the version `η`. -/
  mul : ∀ {η f g}, has false f → has η g → has η (f*g)
  /-- Each version is closed under derivatives in label directions `w i` whose norms have rate at
  most zero at index 19. -/
  col : ∀ {η f} {w : D.Dir}, has η f → Cost m 0 (fun i => ‖w i‖) →
    has η (fun i => column (w i) (f i))
  /-- A family approximated to every order (`Approx`) by members of a version is a member of that
  version. -/
  close : ∀ {η f}, Approx D η (has η) f → has η f

variable {C : Space D}

/-- `InSpace C η f` says that the family `f` belongs to the class `C`, in the multiplier version for
`η = false` and the energy version for `η = true`. It restates `C.has η f` as a predicate with its
own lemmas. -/
def InSpace (C : Space D) (η : Bool) (f : D.Fn) := C.has η f

namespace InSpace

/-- A member of a class has order zero in its mode. -/
lemma order (h : InSpace C η f) : Order D η 0 f := C.order h
/-- A member of either version of a class is a member of the multiplier version. -/
lemma forget (h : InSpace C η f) : InSpace C false f := C.forget h
/-- The zero family belongs to both versions of every class. -/
lemma zero (C : Space D) (η : Bool) : InSpace C η 0 := C.zero _
/-- The constant family `1` belongs to the multiplier version of every class. -/
lemma one (C : Space D) : InSpace C false 1 := C.one
/-- The sum of two members of the same version of a class is a member. -/
lemma add (i : InSpace C η f) (j : InSpace C η g) : InSpace C η (f+g) := C.add i j
/-- The negative of a member of a class is a member. -/
lemma neg (i : InSpace C η f) : InSpace C η (-f) := C.neg i
/-- The difference of two members of the same version of a class is a member. -/
lemma sub (i : InSpace C η f) (j : InSpace C η g) : InSpace C η (f-g) := by
  rw [sub_eq_add_neg];exact i.add j.neg
/-- A member multiplied by real scalars `u x` of rate at most zero at index 19 is a member. -/
lemma scale (i : InSpace C η f) (j : Cost m 0 u) :
    InSpace C η (fun x => u x • f x) := C.scale i j
/-- A multiplier member times a member of the version `η` is a member of the version `η`. -/
lemma mul (i : InSpace C false f) (j : InSpace C η g) : InSpace C η (f*g) := C.mul i j
/-- A member of the version `η` times a multiplier member is a member of the version `η`. -/
lemma mul' (i : InSpace C η f) (j : InSpace C false g) : InSpace C η (f*g) := by
  rw [mul_comm];exact j.mul i
/-- The derivative of a member in label directions `w x` whose norms have rate at most zero is a
member. -/
lemma col (i : InSpace C η f) {w : D.Dir} (j : Cost m 0 (fun x => ‖w x‖)) :
    InSpace C η (fun x => column (w x) (f x)) := C.col i j
/-- A family approximated to every order by members of the version `η` is a member of that version.
-/
lemma close (i : Approx D η (InSpace C η) f) : InSpace C η f := C.close i
/-- Membership depends only on eventual values: if `f` is a member and `f i = g i` eventually along
`m`, then `g` is a member. -/
lemma congr (i : InSpace C η f) (k : ∀ᶠ i in m.along, f i = g i) : InSpace C η g :=
  close ((Approx.of_mem i).congr k)
/-- The fields of a member of a class are eventually `C^∞` in the label. -/
lemma reg (i : InSpace C η f) : ∀ᶠ x in m.along, Reg (f x) := i.order.reg
/-- The fields of a member of a class are eventually invariant under the periods of the deck. -/
lemma per (i : InSpace C η f) : ∀ᶠ x in m.along, Repeats (D.Γ x) (f x) := i.order.recurring

end InSpace

/-- The class of all families of order zero on `D`: membership in the version `η` is `Order D η 0`.
In the companion this is the class at the first stage of the list. -/
def whole (D : Deck m) : Space D where
  has η := Order D η 0
  order i := i
  forget i := Order.forget i
  zero η := Order.zero D η 0
  one := Order.one D
  add i j := Order.add i j
  neg i := Order.neg i
  scale i j := Order.scale i j
  mul i j := Order.mul i j
  col i j := Order.col i j
  close h := h.order (fun _ e => e)

/-- The lift of a family on `D` to the deck `D.push φ` with one more angle: `raiseFn φ f i` is `(p,
z) ↦ f i p`, constant in the new angle `z`. -/
def raiseFn (φ : ℕ → Hom Plane ℝ) (f : D.Fn) : (D.push φ).Fn := fun i => up (f i)

/-- An exact splitting at the next angle: `Clean C S φ η y` says that the family `y` on `D.push φ`
is the lift of a member `f` of the old class `C` (version `η`) plus a local term for the cover
`S.push φ`. These are the first two terms `f_o + f_ℓ` of the companion's representation of the class
at the next angle; the error term is added by `Approx` in `raised`. -/
def Clean (C : Space D) (S : Cover D) (φ : ℕ → Hom Plane ℝ)
    (η : Bool) (y : (D.push φ).Fn) : Prop :=
  ∃ f, InSpace C η f ∧ Local (S.push φ) (y-raiseFn (D:=D) φ f)

namespace Clean

/-- The lift of a member of `C` plus a local term for `S.push φ` is `Clean`. -/
lemma make (i : InSpace C η f) (j : Local (S.push φ) y) :
    Clean C S φ η (raiseFn (D:=D) φ f + y) := ⟨f,i,by rwa [add_sub_cancel_left]⟩

/-- A `Clean` family has order zero on `D.push φ` in its mode. -/
lemma order (i : Clean C S φ η y) : Order (D.push φ) η 0 y := by
  obtain ⟨f,h,k⟩ := i
  have j : Order (D.push φ) η 0 (raiseFn (D:=D) φ f) := h.order.up φ
  simpa only [sub_add_cancel] using (k.order η).add j

/-- A `Clean` family in either mode is `Clean` in the multiplier mode. -/
lemma forget (i : Clean C S φ η y) : Clean C S φ false y := by
  obtain ⟨f,h,k⟩ := i
  exact ⟨f,h.forget,k⟩

/-- The lift of a member of `C` is `Clean`, with zero local term. -/
lemma up (S : Cover D) (φ : ℕ → Hom Plane ℝ) (i : InSpace C η f) :
    Clean C S φ η (raiseFn (D:=D) φ f) :=
  ⟨f,i,by rw [sub_self];exact Local.zero _⟩

/-- A local term for `S.push φ` is `Clean` in either mode, with zero old term. -/
lemma fast (C : Space D) (η : Bool) (i : Local (S.push φ) y) :
    Clean C S φ η y :=
  ⟨0,InSpace.zero _ _,by change Local _ (y-0);rwa [sub_zero]⟩

/-- The sum of two `Clean` families in the same mode is `Clean`. -/
lemma add (i : Clean C S φ η y) (j : Clean C S φ η z) :
    Clean C S φ η (y+z) := by
  obtain ⟨f,h,k⟩ := i
  obtain ⟨g,u,v⟩ := j
  refine ⟨f+g,h.add u,?_⟩
  change Local _ (y+z-(raiseFn (D:=D) φ f+raiseFn (D:=D) φ g))
  rw [add_sub_add_comm];exact k.add v

/-- The negative of a `Clean` family is `Clean`. -/
lemma neg (i : Clean C S φ η y) : Clean C S φ η (-y) := by
  obtain ⟨f,h,k⟩ := i
  refine ⟨-f,h.neg,?_⟩
  change Local _ (-y - -raiseFn (D:=D) φ f)
  rw [show -y - -raiseFn (D:=D) φ f = -(y-raiseFn (D:=D) φ f) by abel]
  exact k.neg

/-- A `Clean` family multiplied by real scalars `u x` of rate at most zero at index 19 is `Clean`.
-/
lemma scale (i : Clean C S φ η y) (j : Cost m 0 u) :
    Clean C S φ η (fun x => u x • y x) := by
  obtain ⟨f,h,k⟩ := i
  refine ⟨_,h.scale j,(k.scale j).congr ?_⟩
  exact Eventually.of_forall fun x => smul_sub (u x) (y x) (Fiber.up (f x))

/-- The product of a `Clean` family in the multiplier mode with a `Clean` family in the mode `η` is
`Clean` in the mode `η`: the product of the two old terms is old, and the remaining terms, which
contain a local factor, are local. -/
lemma mul (i : Clean C S φ false y) (j : Clean C S φ η z) :
    Clean C S φ η (y*z) := by
  have a := j.order
  obtain ⟨f,h,k⟩ := i
  obtain ⟨g,u,v⟩ := j
  refine ⟨f*g,h.mul u,?_⟩
  let l := raiseFn (D:=D) φ f
  let r := raiseFn (D:=D) φ g
  change Local _ (y*z-l*r)
  rw [show y*z-l*r = (y-l)*z+l*(z-r) by rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact (k.mul a).add (v.mul' (h.order.up φ))

/-- The derivative of a `Clean` family in label directions `w x ∈ P x × ℝ` whose norms have rate at
most zero is `Clean`: the old term is differentiated along the first components of `w x`, and the
local term stays local. -/
lemma col (i : Clean C S φ η y) {w : (D.push φ).Dir} (j : Cost m 0 (fun x => ‖w x‖)) :
    Clean C S φ η (fun x => column (w x) (y x)) := by
  have r := i.order.reg
  obtain ⟨f,h,k⟩ := i
  have a : Cost m 0 (fun x => ‖(w x).1‖) :=
    j.via (Eventually.of_forall fun x => ⟨norm_nonneg _,norm_fst_le _⟩)
  refine ⟨_,h.col (w:=fun x => (w x).1) a,(k.col j).congr ?_⟩
  filter_upwards [r,h.reg] with x l u
  exact (col_sub (w x) l (u.comp contDiff_fst)).trans
    (congrArg (column (w x) (y x) - ·) (column_up u (w x)))

end Clean

/-- The class at the next angle. Given a class `C` on `D` and a cover `S`, the members of `raised C
S φ` on `D.push φ` are the families that, for every real `a`, are the lift of a member of `C` plus a
local term for `S.push φ` up to an error of order `a`; formally `Approx (D.push φ) η (Clean C S φ
η)`. This is the companion's class with the representation `f = f_o + f_ℓ + e_a`, and the closure
properties of `Space` are proved from those of `Approx` and `Clean`. -/
def raised (C : Space D) (S : Cover D) (φ : ℕ → Hom Plane ℝ) : Space (D.push φ) where
  has η := Approx (D.push φ) η (Clean C S φ η)
  order h := h.order (fun _ e => e.order)
  forget h := h.forget (fun _ e => e.forget)
  zero η := Approx.of_mem (Clean.fast C η (Local.zero (S.push φ)))
  one := Approx.of_mem (Clean.up S φ (InSpace.one C))
  add i j := i.add j (fun _ _ l h => l.add h)
  neg i := i.neg (fun _ h => h.neg)
  scale i j := i.scale j (fun _ h => h.scale j)
  mul i j := i.mul j (fun _ h => h.order) (fun _ h => h.order) (fun _ _ l h => l.mul h)
  col i j := i.col j (fun _ h => h.col j) (fun _ h => h.order)
  close h := h.close

/-- The lift of a member of `C` to the next angle is a member of `raised C S φ`, for every cover
`S`. -/
lemma InSpace.up (i : InSpace C η f) (S : Cover D) (φ : ℕ → Hom Plane ℝ) :
    InSpace (raised C S φ) η (fun x => Fiber.up (f x)) := Approx.of_mem (Clean.up S φ i)

/-- A local term for `S.push φ` is a member of both versions of `raised C S φ`, for every class `C`.
-/
lemma Local.raised (i : Local (S.push φ) y) (C : Space D) (η : Bool) :
    InSpace (Phase.raised C S φ) η y := Approx.of_mem (Clean.fast C η i)

end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} {η : Bool} {f g h : D.Fn}
variable {S S' : Cover D} {φ : ℕ → Hom Plane ℝ}
  {y z : (D.push φ).Fn}
variable {C : Space D}

/-- A choice of shorter time intervals on a deck: for each index `i` a terminal time `U i` with `0 <
U i ≤ D.T i`. -/
structure Prefix (D : Deck m) where
  /-- The terminal time of the shorter interval `[0, U i]`. -/
  U : ℕ → ℝ
  /-- The terminal times are positive. -/
  ht : ∀ i, 0 < U i
  /-- The shorter interval is contained in the time interval of the deck. -/
  le : ∀ i, U i ≤ D.T i

namespace Prefix
variable (B : Prefix D)
/-- The deck `D` with its time intervals replaced by the shorter intervals `[0, B.U i]`. -/
abbrev deck := D.through B.U B.ht
/-- The same terminal times, regarded as a prefix of the deck `D.push φ` with one more angle. -/
def push (φ : ℕ → Hom Plane ℝ) : Prefix (D.push φ) :=
  ⟨B.U,B.ht,B.le⟩
/-- Restriction of a family on `D` to the shorter intervals: `B.trim f i` is `f i` restricted in
time to `[0, B.U i]`, a family on `B.deck`. -/
def trim (f : D.Fn) : B.deck.Fn := fun x => cut (B.le x) (f x)
end Prefix

/-- `Folds B C C'` says that restriction in time to the shorter intervals of `B` maps the class `C`
on `D` into the class `C'` on `B.deck`, in both versions. -/
def Folds (B : Prefix D) (C : Space D) (C' : Space B.deck) : Prop :=
  ∀ ⦃η f⦄, InSpace C η f → InSpace C' η (B.trim f)

variable {B : Prefix D} {C' : Space B.deck}

/-- Restriction in time maps the class of order-zero families of `D` into the class of order-zero
families of the shorter deck. -/
lemma Folds.whole (B : Prefix D) : Folds B (Phase.whole D) (Phase.whole B.deck) :=
  fun _ _ h => h.order.cut B.ht B.le

/-- Restriction passes to the classes at the next angle: if restriction to `B` maps `C` into `C'`,
and `W` is a cover of the shorter deck whose supports contain those of `S` and whose weights are the
restrictions of the weights of `S`, then restriction to `B.push φ` maps `raised C S φ` into `raised
C' W φ`. -/
lemma Folds.raised {W : Cover B.deck} (i : Folds B C C')
    (e : ∀ x, S.set x ⊆ W.set x) (w : ∀ x, trimClock (B.le x) (S.clock x) = W.clock x)
    (φ : ℕ → Hom Plane ℝ) :
    Folds (B.push φ) (Phase.raised C S φ) (Phase.raised C' W φ) := by
  intro η y hy
  change Approx (D.push φ) η (Clean C S φ η) y at hy
  apply Approx.cut hy B.ht B.le (p':=Clean C' W φ η)
  intro z hz
  obtain ⟨v,k,t⟩ := hz
  refine ⟨_,i k,?_⟩
  exact t.cut B.ht B.le (S':=W.push φ)
    (fun x y h => ⟨e x h.1,h.2⟩) w

/-- The weight of the cover `S` is negligible on the prefix `B`: for every real `b`, however
negative, the maximum over `[0, B.U i]` of the weight `S.clock i` has rate at most `b` at index 19.
-/
def Quiet (B : Prefix D) (S : Cover D) : Prop :=
  ∀ b : ℝ, Cost m b (fun i => ‖(trimClock (B.le i) (S.clock i)).w‖)

/-- Quietness is unaffected by adding an angle, since `S.push φ` has the same weights as `S`. -/
lemma Quiet.push (i : Quiet B S) (φ : ℕ → Hom Plane ℝ) :
    Quiet (B.push φ) (S.push φ) := i

/-- On a prefix where the weight is quiet, a local term has every order: if `f` is local for `S` and
`Quiet B S` holds, then for every real `a` and in both modes the restriction `B.trim f` has order
`a` on `B.deck`. -/
lemma Local.quiet (i : Local S f) (j : Quiet B S) (η : Bool) (a : ℝ) :
    Order B.deck η a (B.trim f) := by
  obtain ⟨r,u,h,k,t⟩ := i
  have l := (Growth.num m 19 4).mul_left ((j a).mul_right k)
  have z : Order B.deck true a (B.trim f) :=
    Order.energy h l (t.mono fun x y =>
      ⟨y.per.cut _,(y.fast.cut (B.le x)).energy (S.tile x) le_rfl⟩)
  cases η
  · exact z.forget
  exact z

end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} {η : Bool} {f g h : D.Fn}
variable {S S' : Cover D} {φ : ℕ → Hom Plane ℝ}
  {y z : (D.push φ).Fn}
variable {C : Space D}

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : ℝ}
  {v w : Field P T}

/-- Iterated physical derivatives in the label space: for a list `l = [x₁, …, xₙ]` of vectors of the
plane, `chain ι l f` is `column (ι x₁) (… (column (ι xₙ) f))`, that is `f` differentiated
successively in the label directions `ι xₙ, …, ι x₁`. -/
def chain (ι : Hom Plane P) (l : List Plane) (f : Field P T) : Field P T :=
  match l with
  | [] => f
  | x :: y => column (ι x) (chain ι y f)

/-- Iterated physical derivatives of a field that is `C^∞` in the label are `C^∞`. -/
lemma chain_reg (e : Reg v) (ι : Hom Plane P) (l : List Plane) :
    Reg (chain ι l v) := by
  induction l with
  | nil => exact e
  | cons x y ih => exact column_smooth ih _

/-- Iterated physical derivatives are additive: for `C^∞` fields `v` and `w`, `chain ι l (v - w) =
chain ι l v - chain ι l w`. -/
lemma chain_sub (e : Reg v) (k : Reg w) (ι : Hom Plane P) (l : List Plane) :
    chain ι l (v-w) = chain ι l v - chain ι l w := by
  induction l with
  | nil => rfl
  | cons x y ih => rw [chain,ih,col_sub _ (chain_reg e _ _) (chain_reg k _ _)];rfl

/-- Physical derivatives commute with the lift to a new angle: for a `C^∞` field `v`,
differentiating `up v` along the translations `x ↦ (ι x, φ x)` gives the lift of `chain ι l v`,
whatever the covector `φ`. -/
lemma chain_up (e : Reg v) (ι : Hom Plane P) (φ : Hom Plane ℝ) (l : List Plane) :
    chain (ι.prod φ) l (up v) = up (chain ι l v) := by
  induction l with
  | nil => rfl
  | cons x y ih => rw [chain,ih,column_up (chain_reg e _ _)];rfl

/-- Iterated physical derivatives commute with real scalars: for a `C^∞` field `v` and a real `c`,
`chain ι l (c • v) = c • chain ι l v`. -/
lemma chain_scale (e : Reg v) (ι : Hom Plane P) (c : ℝ) (l : List Plane) :
    chain ι l (c • v) = c • chain ι l v := by
  induction l with
  | nil => rfl
  | cons x y ih => rw [chain,ih,col_smul _ _ (chain_reg e _ _)];rfl

/-- Physical derivatives commute with restriction in time: for a `C^∞` field `v` and `U ≤ T`, `chain
ι l (cut k v) = cut k (chain ι l v)`. -/
lemma chain_cut (e : Reg v) (ι : Hom Plane P) {U : ℝ} (k : U ≤ T) (l : List Plane) :
    chain ι l (cut k v) = cut k (chain ι l v) := by
  induction l with
  | nil => rfl
  | cons x y ih => rw [chain,ih,cut_col (chain_reg e _ _)];rfl
end

/-- The family of iterated physical derivatives of a family `f` on the deck: `derive D l f i = chain
(D.ι i) l (f i)`, for a fixed list `l` of directions in the plane. -/
def derive (D : Deck m) (l : List Plane) (f : D.Fn) : D.Fn :=
  fun i => chain (D.ι i) l (f i)

/-- `Frequency D a` says that the operator norms `‖D.ι i‖` of the physical translations have rate at
most `a` at index 19. This is the rate that one physical derivative costs (`Order.derive`). -/
def Frequency (D : Deck m) (a : ℝ) := Cost m a (fun i => ‖D.ι i‖)

/-- If the translations have rate at most `a`, then for every fixed vector `v` of the plane the
norms `‖D.ι x v‖` of the corresponding label directions have rate at most `a`. -/
lemma Frequency.dir (i : Frequency D a) (v : Plane) :
    Cost m a (fun x => ‖D.ι x v‖) :=
  (Growth.mul_right i (Growth.num _ _ ‖v‖)).via (Eventually.of_forall fun _ =>
    ⟨norm_nonneg _,le_opNorm _ _⟩)

/-- Each physical derivative costs the rate of the translations: if `f` has order `a` and `Frequency
D b` holds, then for every list `l` of directions in the plane the family `derive D l f` has order
`a + l.length * b`, in the same mode. -/
lemma Order.derive (i : Order D η a f) (j : Frequency D b) (l : List Plane) :
    Order D η (a+l.length*b) (Phase.derive D l f) := by
  induction l with
  | nil => rw [List.length_nil,Nat.cast_zero,zero_mul,add_zero];exact i
  | cons x y ih =>
    have k := ih.column (y:=fun n => D.ι n x) (j.dir x)
    exact k.weaken (by simp only [List.length_cons,Nat.cast_add,Nat.cast_one];linarith)

/-- The derivative estimate on an earlier interval: `Before B a η f` says that for every list `l` of
directions in the plane, the family obtained from `f` by restricting to the prefix `B` and applying
the `l.length` physical derivatives along `l` has order `l.length * a` on `B.deck` in the mode `η`.
-/
def Before (B : Prefix D) (a : ℝ) (η : Bool) (f : D.Fn) :=
  ∀ l : List Plane, Order B.deck η (l.length*a) (derive B.deck l (B.trim f))

/-- `Calm B C a` says that every member of the class `C`, in either version, satisfies the
derivative estimate `Before B a` on the prefix `B` in the corresponding mode. -/
def Calm (B : Prefix D) (C : Space D) (a : ℝ) :=
  ∀ ⦃η f⦄, InSpace C η f → Before B a η f

variable {B : Prefix D}

/-- Base case of the derivative estimate: if the translations of `D` have rate at most `a`, then the
class of order-zero families of `D` is calm with rate `a` on every prefix `B`. -/
lemma Calm.whole (B : Prefix D) (i : Frequency D a) : Calm B (Phase.whole D) a := by
  intro η f h l
  have k := (h.order.cut B.ht B.le).derive (D:=B.deck) (b:=a) i l
  rwa [zero_add] at k

/-- The derivative estimate survives the lift to a new angle: if `f` has order zero on `D` and
satisfies `Before B a η`, then its lift to `D.push φ` satisfies `Before (B.push φ) a η`, for
arbitrary covectors `φ`, because the physical derivatives of a lift are the lifts of the physical
derivatives. -/
lemma Before.up (i : Before B a η f) (k : Order D η 0 f) (φ : ℕ → Hom Plane ℝ) :
    Before (B.push φ) a η (raiseFn (D:=D) φ f) := by
  intro l
  apply ((i l).up φ).congr
  filter_upwards [(k.cut B.ht B.le).reg] with x e
  exact (chain_up e (D.ι x) (φ x) l).symm

/-- The derivative estimate survives a new angle with the same rate (the companion's lemma on the
derivative estimate, page 57). If the class `C` is calm with rate `a` on the prefix `B`, the weight
of the cover `S` is quiet on `B`, and the translations of `D.push φ` have some finite rate `b`, then
the class `raised C S φ` is calm on `B.push φ` with the same rate `a`, whatever `b` is. In the proof
a member is approximated to the order `l.length * a - l.length * b`: the old term is handled by
`Before.up`, the local term by `Local.quiet`, and the error by `Order.derive`. -/
lemma Calm.raised (i : Calm B C a) (k : Quiet B S) (j : Frequency (D.push φ) b) :
    Calm (B.push φ) (Phase.raised C S φ) a := by
  intro η y hy l
  change Approx _ _ (Clean C S φ η) y at hy
  let p := l.length*a-l.length*b
  obtain ⟨z,hz,t⟩ := hy p
  obtain ⟨g,hg,h⟩ := hz
  let v := raiseFn (D:=D) φ g
  let W := B.push φ
  have w : Order W.deck η p (W.trim y-W.trim v) := by
    have u := (t.cut W.ht W.le).add (h.quiet (k.push φ) η p)
    change Order W.deck η p ((W.trim y-W.trim z)+(W.trim z-W.trim v)) at u
    rwa [sub_add_sub_cancel] at u
  have l₁ := w.derive (b:=b) j l
  have l₂ := (i hg).up hg.order φ l
  have hp : p+l.length*b=l.length*a := sub_add_cancel _ _
  rw [hp] at l₁
  refine (l₁.add l₂).congr ?_
  have ey := (hy.order (fun _ q => q.order)).cut W.ht W.le
  have ev := (hg.order.up φ).cut W.ht W.le
  filter_upwards [ey.reg,ev.reg] with x e o
  exact (congrArg (· + chain (W.deck.ι x) l (W.trim v x))
    (chain_sub e o (W.deck.ι x) l)).trans (sub_add_cancel _ _)

end Phase

end
end BoussinesqWholePlane.Fiber
