/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.IteratePhase

/-!
# Phase classes through a fixed number of successive insertions

This module carries the phase classes of `Extent` and `Phase` through the actual insertions of
the construction, at every admissible terminal time, and so closes the induction on the number
of retained angles. A `Phase.Family` is a sequence of stages (`State`), one for each member of a
horizon `m`, at a fixed offset `depth` from the reference indices `m.idx i`; `Family.child`
applies one more insertion to every stage. A `Family.Cut` chooses a terminal time for every
stage, between the start of its current shear cycle and the end of its solution.

Rates: `H_q(j) = Scales.scale q j = exp(λ_q ^ j)` with `λ_q = (101 + q) / 100`, and a sequence
`f` has rate at most `a` at index `q` (`Growth m q a f`) if for every `b > a` eventually
`|f i| ≤ H_q(m.idx i) ^ b`. `Cost` is the case `q = 19`, and a radius is admissible (`Broad`) if
it is eventually positive and its reciprocal has finite rate at index `18`.

It formalizes the companion sections "Local terms with a time weight", "Closure, time
restrictions and nested supports", "A derivative estimate that survives new angles" (pp. 55-57)
and "Why the induction on the number of angles closes" (p. 63).

## Main definitions

* `Phase.Family`, `Family.child`, `Family.Cut`, `Family.Cut.deck`: families of stages, their
  terminal times and the resulting decks of label spaces.
* `Scales.shadeFloor`, `Insertion.weight`: the time weight
  `Λ(t) = H_20(i) ^ (-1/2) + e * B(0,t)` of the terms local to an insertion.
* `Family.Cut.cover`: the support and weight of the upcoming insertion, as a `Cover`.
* `Family.Master`: the information kept by the induction for every terminal time.
* `Family.Master.symbol`, `Family.Master.run`: the leading symbol and the Newton processes of
  the actual insertions.
* `Family.displacement`, `Family.heating`: the increments of the body and of the temperature.

## Main results

* `Insertion.weight_early`, `Insertion.domination`, `Family.absorbs`: the weight is negligible
  before the shear starts, successive weights are comparable and supports are nested, so the old
  class contains the new local terms.
* `Family.Cut.invert`: ordinary invertibility of the projected Jacobi operator at every
  terminal time.
* `Family.base`: the base stage of the induction, with all order-zero fields as classes.
* `Family.Master.valid`, `Family.Master.controlled`, `Family.Master.near`: the symbol of the
  actual insertion is valid, its Newton processes are controlled, and the new exact
  coefficients are near the leading symbol at every terminal time.
* `Family.Master.next`: the induction step, with the same early derivative rate.
* `Family.Master.move`, `Family.Master.heat`: the normalized increments of the displacement and
  of the temperature belong to the new energy class.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {s : Start}

/-- A sequence of stages of the construction indexed along the horizon `m`, with an arbitrary fixed
offset `depth` from the reference indices `m.idx i`, together with early times. The times `early`
are kept fixed when more angles are retained (`child`); they end the earlier intervals `[0, early
i]` on which the strong derivative estimates of `Master.calm` hold. -/
structure Family (s : Start) (m : Horizon ℕ) where
  /-- The stage (exact solution with its bookkeeping) attached to the member `i` of the family. -/
  a : ℕ → State s
  /-- The common offset of the stage indices from the reference indices `m.idx i`. -/
  depth : ℕ
  /-- Every stage has index `m.idx i + depth`. -/
  index : ∀ i, (a i).i = m.idx i + depth
  /-- The end of the earlier time interval `[0, early i]` of stage `i`. -/
  early : ℕ → ℝ
  /-- The early times have a common positive lower bound. -/
  pos : ∃ c : ℝ, 0<c ∧ ∀ i, c≤early i
  /-- The early time is at most the starting time `(a i).c.t` of the current shear cycle of stage
  `i`. -/
  before : ∀ i, early i ≤ (a i).c.t

namespace Family
variable (b : Family s m)

/-- The family after one more insertion: stage `i` is replaced by the stage `(b.a i).add.child`
produced by its chosen insertion and the offset increases by one. The early times are unchanged;
they still precede the new shear cycles, which start later than the old ones. -/
def child : Family s m where
  a i := (b.a i).add.child
  depth := b.depth+1
  index i := congrArg Nat.succ (b.index i)
  early := b.early
  pos := b.pos
  before i := (b.before i).trans (b.a i).add.space.start.le

/-- Every early time of a family is positive. -/
lemma early_pos (i : ℕ) : 0<b.early i := by
  obtain ⟨c,h,k⟩ := b.pos
  exact h.trans_le (k i)

/-- The slot (index, number of angles and shear cycle) of stage `i`. -/
abbrev slot (i : ℕ) := (b.a i).slot
/-- The index of stage `i`; it equals `m.idx i + b.depth`. -/
abbrev idx (i : ℕ) := (b.a i).i
/-- The factor `λ_q ^ depth`, `λ_q = (101 + q) / 100`, converting a rate at index `q` relative to
the stage index into a rate relative to the reference index: `H_q(j + depth) ^ a = H_q(j) ^ (a * λ_q
^ depth)`. -/
def ratioAt (q : ℕ) := (ratio q)^b.depth
/-- The conversion factor `b.ratioAt q` is positive. -/
lemma ratio_pos (q : ℕ) : 0<b.ratioAt q := pow_pos (zero_lt_one.trans (ratio_gt _)) _
/-- The conversion factor satisfies `1 ≤ b.ratioAt q`. -/
lemma ratio_ge (q : ℕ) : 1≤b.ratioAt q := one_le_pow₀ (ratio_gt q).le
/-- A power of the scale at the stage index, rewritten at the reference index: `H_q(b.idx i) ^ a =
H_q(m.idx i) ^ (a * b.ratioAt q)`. -/
lemma level_eq (i q : ℕ) (a : ℝ) :
    level q a (b.idx i) = level q (a*b.ratioAt q) (m.idx i) := by
  unfold idx level yard ratioAt
  rw [b.index,pow_add,mul_comm ((ratio q)^(m.idx i)),mul_assoc]

/-- A property that holds for all slots of sufficiently large index (eventually along `Slot.late`)
holds eventually along `m.along` for the slots of the family. -/
lemma eventual {P : Slot → Prop} (h : ∀ᶠ x in Slot.late, P x) :
    ∀ᶠ i in m.along, P (b.slot i) := by
  obtain ⟨N,t⟩ := Slot.all h
  filter_upwards [m.late.eventually (eventually_ge_atTop N)] with i e
  apply t
  change N ≤ (b.a i).i
  rw [b.index]
  exact e.trans (Nat.le_add_right _ _)

/-- Transfer of rates from slots to the family: if `f` has rate at most `a` at index `q` on the
horizon of all slots, then `i ↦ f (b.slot i)` has rate at most `a * b.ratioAt q` at index `q` on the
horizon `m`. -/
lemma rate {q : ℕ} {a : ℝ} {f : Slot → ℝ} (h : Growth Slot.horizon q a f) :
    Growth m q (a*b.ratioAt q) (fun i => f (b.slot i)) := by
  intro c j
  have r := b.ratio_pos q
  have k := (lt_div_iff₀ r).mpr j
  filter_upwards [b.eventual (h _ k)] with i y
  change |f (b.slot i)| ≤ level q (c/b.ratioAt q) (b.idx i) at y
  rwa [b.level_eq,div_mul_cancel₀ _ r.ne'] at y

/-- A function of the slot with rate at most `0` at index `q` has rate at most `0` at index `q`
along the family. -/
lemma cost {q : ℕ} {f : Slot → ℝ} (h : Growth Slot.horizon q 0 f) :
    Growth m q 0 (fun i => f (b.slot i)) := by
  have y := b.rate h
  rwa [zero_mul] at y

/-- The sequence `i ↦ H_q(b.idx i) ^ a` has rate at most `a * b.ratioAt q` at index `q`. -/
lemma levelG (q : ℕ) (a : ℝ) : Growth m q (a*b.ratioAt q)
    (fun i => level q a (b.idx i)) := b.rate (Growth.grow _ _ _)

/-- For `q < u`, the scales `H_q(b.idx i)` of the stage indices have rate at most `0` at the higher
index `u`. -/
lemma scaleG {q u : ℕ} (h : q<u) :
    Growth m u 0 (fun i => Scales.scale q (b.idx i)) := (b.levelG q 1).up h

/-- The numbers of angles of the stages satisfy `Dimension m`: they grow at most linearly in the
reference index, namely `(b.a i).d ≤ 2 * m.idx i + 2 * b.depth` for every `i`. -/
lemma dim : Dimension m (fun i => (b.a i).d) :=
  ⟨2,2*b.depth,Eventually.of_forall fun i => (b.slot i).depth_le.trans
    ((congrArg (2*·) (b.index i)).trans (mul_add _ _ _)).le⟩

/-- A choice of terminal time for every stage of the family: `time i` lies between the start `(b.a
i).c.t` of the current shear cycle and the time `(b.a i).T` up to which the solution of stage `i` is
defined. The induction keeps its information for every such choice. -/
structure Cut (b : Family s m) where
  /-- The terminal time chosen for stage `i`. -/
  time : ℕ → ℝ
  /-- The terminal time is not earlier than the start of the current shear cycle. -/
  lo : ∀ i, (b.a i).c.t ≤ time i
  /-- The terminal time does not exceed the time `(b.a i).T` up to which stage `i` is defined. -/
  hi : ∀ i, time i ≤ (b.a i).T

/-- The largest cut: the whole time interval `[0, (b.a i).T]` of every stage. -/
def top : b.Cut := ⟨fun i => (b.a i).T,fun i =>
  (b.a i).c.span.le.trans (b.a i).valid,fun _ => le_rfl⟩
/-- The cut at the end `(b.a i).endTime` of the current shear cycle of every stage; this is the time
interval of the next insertion. -/
def stop : b.Cut := ⟨fun i => (b.a i).endTime,fun i => (b.a i).c.span.le,fun i => (b.a i).valid⟩

variable {b}
namespace Cut
variable (U : b.Cut)

/-- Every terminal time of a cut is positive. -/
lemma positive (i : ℕ) : 0<U.time i :=
  (b.early_pos i).trans_le ((b.before i).trans (U.lo i))

/-- The deck of the cut `U`: for each `i` the label space, physical embedding `ι`, period set `Γ`
and number of angles of stage `i`, with the time interval `[0, U.time i]`. -/
def deck : Deck m where
  P i := (b.a i).P
  T := U.time
  ht := U.positive
  ι i := (b.a i).ι
  Γ i := (b.a i).Γ
  d i := (b.a i).d
  dim := b.dim
  mesh i := (b.a i).station.flow.mesh
  origin i := (b.a i).canvas.zero

/-- The early intervals `[0, b.early i]`, as a time prefix of the deck of `U`. -/
def early : Prefix U.deck :=
  ⟨b.early,b.early_pos,fun i => (b.before i).trans (U.lo i)⟩
/-- A cut `V` with `V.time i ≤ U.time i` for all `i`, as a time prefix of the deck of `U`. -/
def short {V : b.Cut} (l : ∀ i, V.time i ≤ U.time i) : Prefix U.deck :=
  ⟨V.time,V.positive,l⟩

/-- The body (displacement, velocity, acceleration) of each stage, restricted to `[0, U.time i]`. -/
def X : U.deck.J2 := fun i => cutB (U.hi i) (b.a i).X
/-- The temperature of each stage, restricted to `[0, U.time i]`. -/
def θ : U.deck.Fn := fun i => Fiber.cut (U.hi i) (b.a i).θ
/-- The exact material coefficients `(F, F_t, F_tt) = (I + D X, D X_t, D X_tt)` of the restricted
bodies, with derivatives along the physical embedding. -/
def J : U.deck.J4 := fun i => frames (U.deck.ι i) (U.X i)
/-- The exact coefficient `C = D (X_tt - (0, θ))`, the gradient of the net acceleration of the
restricted solution. -/
def M : U.deck.F4 := fun i => Fiber.D (U.deck.ι i) (net (U.θ i) (U.X i))
/-- The temperature gradient of the restricted solution along the physical embedding. -/
def x : U.deck.F2 := fun i => grad (U.deck.ι i) (U.θ i)

end Cut
/-- A cut of the family after one insertion is also a cut of the family before it: the new shear
cycle starts later than the old one, and the new solution is defined up to the old end time `(b.a
i).endTime ≤ (b.a i).T`. -/
def older (U : b.child.Cut) : b.Cut where
  time := U.time
  lo i := (b.a i).add.space.start.le.trans (U.lo i)
  hi i := (U.hi i).trans (b.a i).valid

end Family
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales
variable {s : Start} {a : State s} {T : ℝ}

namespace Scales

/-- For `a ≤ 0` the power `level q a i = H_q(i) ^ a` is nonincreasing in the index: `level q a (i+1)
≤ level q a i`. -/
lemma level_decr (q i : ℕ) {a : ℝ} (h : a≤0) : level q a (i+1) ≤ level q a i := by
  rw [level_succ]
  exact (level_mono q i).monotone (by nlinarith [ratio_gt q])

/-- The floor `H_20(i) ^ (-1/2)` of the time weight `Λ(t) = H_20(i) ^ (-1/2) + e * B(0,t)` of the
terms local to the insertion at index `i` (see `Insertion.weight`). -/
def shadeFloor (i : ℕ) := level 20 (-1/2) i
/-- The floor `shadeFloor i` is positive. -/
lemma floor_pos (i : ℕ) : 0<shadeFloor i := level_pos _ _ _
/-- The floor `shadeFloor i` is at most `1`. -/
lemma floor_small (i : ℕ) : shadeFloor i ≤ 1 :=
  ((level_mono 20 i).monotone (by norm_num : (-1:ℝ)/2 ≤ 0)).trans (level_zero _ _).le

/-- The slot `x` is dark: `x.rays * x.earlyG ≤ shadeFloor x.i`. Here `x.rays` is the ray size
constant and `x.earlyG = 2 * H_9(x.i+1) ^ 2 / x.c.factor`; for a stage with slot `x` their product
bounds the wave part `e * B(0,t)` of the weight of its insertion at the times
`t ≤ x.c.t + 1 / x.c.g` (`Reentry.early_clock`), in particular before the shear cycle of `x` starts
(`weight_early`). -/
def Dark (x : Slot) := x.rays*x.earlyG ≤ shadeFloor x.i

/-- All slots of sufficiently large index are dark. -/
lemma dark_late : ∀ᶠ x in Slot.late, Dark x :=
  ((Slot.repeated.rayCost.up (by decide : 14<20)).mul_left Slot.early_small).upper
    (by norm_num : (-1:ℝ)< -1/2)

/-- The mask widths do not increase with the index: `width (previous (i+1)) (i+1) ≤ width (previous
i) i`, where `width r i = r * H_16(i) ^ (-2)` and `previous i = H_18(i) ^ (-1)`. -/
lemma width_succ (i : ℕ) : width (previous (i+1)) (i+1) ≤ width (previous i) i := by
  have a : previous (i+1) ≤ previous i := level_decr _ _ (by norm_num)
  have b : shrink (i+1) ≤ shrink i := level_decr _ _ (by norm_num)
  exact mul_le_mul (mul_le_mul a b (shrink_pos _).le (previous_pos _).le) b
    (shrink_pos _).le (reach_pos _ (previous_pos _)).le

end Scales

namespace Insertion
variable (z : Insertion a)
/-- The time weight of the terms local to the insertion `z`, on `[0,T]` with `0 < T ≤ a.endTime`:
`Λ(t) = shadeFloor a.i + z.e * B(0,t)`, where `B = z.beam.amp` is the amplitude of the beam and `z.e
> 0` its normalization (see `weight_eq`). It is realized as the weight of the two-endpoint scalar
datum `z.beam.terminal` at the label `0`. -/
def weight (ht : 0<T) (le : T≤a.endTime) : Clock T :=
  gauges (z.beam.terminal ht le z.entry.pos (floor_pos a.i).le) 0

/-- The weight at `t ∈ [0,T]` is `shadeFloor a.i + z.e * B(0,t)`, with `B = z.beam.amp` evaluated at
the label `0` and at `t` viewed in `[0, a.endTime]`. -/
lemma weight_eq (ht : 0<T) (le : T≤a.endTime) (t : Time T) :
    (z.weight ht le).w t = shadeFloor a.i + z.e*z.beam.amp 0 (toTime le t) :=
  z.beam.terminal_w ..

/-- The weight is bounded below by its floor: `shadeFloor a.i ≤ Λ(t)` on `[0,T]`. -/
lemma weight_low (ht : 0<T) (le : T≤a.endTime) (t : Time T) :
    shadeFloor a.i ≤ (z.weight ht le).w t := by
  rw [z.weight_eq]
  exact le_add_of_nonneg_right (mul_pos z.entry.pos (z.beam.amp_pos _ _)).le

/-- The weight is bounded above: `Λ(t) ≤ 1 + H_14(a.i)` on `[0,T]`. -/
lemma weight_high (ht : 0<T) (le : T≤a.endTime) (t : Time T) :
    (z.weight ht le).w t ≤ 1+Scales.scale 14 a.i := by
  rw [z.weight_eq,←z.beam.gauge_eq z.entry.pos]
  apply add_le_add (floor_small _)
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  apply (ContinuousMap.norm_coe_le_norm _ _).trans
  have p := z.entry.gauge a.active.stop
  rw [Cycle.G,z.hi] at p
  exact p.trans a.plan.step.gauge

/-- Before the start `a.c.t` of the current shear cycle the weight is at most twice its floor,
provided the slot of `a` is dark: `Λ(t) ≤ 2 * shadeFloor a.i` for `t ≤ a.c.t`. -/
lemma weight_early (ht : 0<T) (le : T≤a.endTime) (t : Time T) (v : t.val≤a.c.t)
    (h : Dark a.slot) : (z.weight ht le).w t ≤ 2*shadeFloor a.i := by
  rw [z.weight_eq,←z.beam.gauge_eq z.entry.pos,two_mul]
  have p := z.entry.early_clock (toTime le t) (v.trans a.c.start_lt.le)
  rw [Cycle.G,z.hi] at p
  exact add_le_add le_rfl (p.trans h)

/-- Restricting the weight on `[0,T]` to a shorter interval `[0,U]`, `0 < U ≤ T`, gives the weight
on `[0,U]`. -/
lemma weight_cut (ht : 0<T) (le : T≤a.endTime) {U : ℝ} (hu : 0<U) (k : U≤T) :
    trimClock k (z.weight ht le) = z.weight hu (k.trans le) := by
  suffices h : ∀ x y : Clock U, x.w = y.w → x=y by
    apply h
    apply ContinuousMap.ext
    intro t
    change (z.weight ht le).w (toTime k t) = _
    rw [z.weight_eq,z.weight_eq]
    rfl
  rintro ⟨x,u⟩ ⟨y,v⟩ e
  cases e
  rfl

/-- Nested supports: the mask support `z.child.disk` of the next stage is contained in the cylinder
`tube a.disk = a.disk × ℝ` over the current one, so it projects into the preceding support upon
dropping the newest angle. -/
lemma sub : z.child.disk ⊆ tube a.disk :=
  (patchSet_mono (width_succ a.i)).trans patchSet_sub

end Insertion

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales
variable {s : Start} {a : State s} {T : ℝ}

namespace State
/-- The constant `2 + (1 + H_14(a.i+1)) * (12 * δ⁻¹ * a.cost)`, `δ = a.c.δ`, by which the weight of
the insertion at `a` dominates the weight of the next insertion (`Insertion.domination`). -/
def compareCost (a : State s) :=
  2+(1+Scales.scale 14 (a.i+1))*(12*a.c.δ⁻¹*a.cost)
/-- The ray size constant `a.cost` is positive. -/
lemma cost_pos (a : State s) : 0<a.cost := (a.add.beam.data 0).lp
/-- The comparison constant satisfies `2 ≤ a.compareCost`. -/
lemma compare_pos (a : State s) : 2≤a.compareCost := by
  have u := a.c.pos
  have v := a.cost_pos
  have w := Scales.scale_pos 14 (a.i+1)
  unfold compareCost
  exact le_add_of_nonneg_right (by positivity)
end State

namespace Insertion
variable (z : Insertion a)
/-- The starting time `z.j.t` of the next shear cycle, as a point of `[0, a.endTime]`. -/
def event : Time a.endTime := ⟨z.j.t,z.j.start,z.j.span.le.trans z.child.valid⟩

/-- At the start `z.j.t` of the next shear the wave part `w = z.e * B(0, z.j.t)` of the weight,
`B = z.beam.amp`, is bounded below: `a.c.δ ≤ 12 * w`. -/
lemma reaches : a.c.δ ≤ 12 * (z.e*z.beam.amp 0 z.event) := by
  have i : 1 ≤ z.j.G := one_le_pow₀ z.child.unit
  have p : z.e*z.beam.path.gain z.event = z.j.G := z.entry.norm
  rw [Return.Motion.gain,z.beam.path_b] at p
  have v : a.c.δ*z.beam.path.length z.event ≤ 12 := z.entry.size.2
  calc
    a.c.δ ≤ a.c.δ*z.j.G := le_mul_of_one_le_right a.c.pos.le i
    _ = a.c.δ*z.beam.path.length z.event * (z.e*z.beam.amp 0 z.event) := by rw [←p]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right v (mul_pos z.entry.pos (z.beam.amp_pos _ _)).le

/-- After the start of the next shear the reciprocal of the weight is controlled: `1 ≤ 12 * δ⁻¹ *
a.cost * Λ(t)` for every `t ∈ [0,T]` with `z.j.t ≤ t`, where `δ = a.c.δ`, `Λ = z.weight ht le` and
`0 < T ≤ a.endTime`. -/
lemma late (ht : 0<T) (le : T≤a.endTime) (t : Time T) (h : z.j.t ≤ t.val) :
    1 ≤ 12*a.c.δ⁻¹*a.cost*(z.weight ht le).w t := by
  have u := z.beam.compare 0 z.event (toTime le t) h
  have v := mul_le_mul_of_nonneg_left u z.entry.pos.le
  rw [mul_left_comm] at v
  have e := z.reaches.trans (mul_le_mul_of_nonneg_left v (by norm_num))
  rw [z.weight_eq]
  calc
    (1:ℝ) = a.c.δ⁻¹*a.c.δ := (inv_mul_cancel₀ a.c.pos.ne').symm
    _ ≤ _ := by
      have b := mul_le_mul_of_nonneg_left e (inv_pos.mpr a.c.pos).le
      have f := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤12)
        (inv_pos.mpr a.c.pos).le) a.cost_pos.le) (floor_pos a.i).le
      linarith only [b,f]

/-- Comparison of successive weights. Let `u` be an insertion at the child stage of `z`, let `0 < T
≤ z.child.endTime`, and let the slot of the child be dark. Then on `[0,T]` the weight of `u` is at
most `a.compareCost` times the weight of `z`. Before the next shear starts this uses the early bound
for `u` and the floor of `z`; afterwards it uses the lower bound `late`. -/
lemma domination (u : Insertion z.child) (ht : 0<T) (le : T≤z.child.endTime)
    (e : Dark z.child.slot) :
    domin (u.weight ht le) (z.weight ht (le.trans z.child.valid)) a.compareCost := by
  intro t
  let w := z.weight ht (le.trans z.child.valid)
  rcases le_total t.val z.j.t with h|h
  · apply (u.weight_early ht le t h e).trans
    have k : shadeFloor z.child.i ≤ shadeFloor a.i := level_decr _ _ (by norm_num)
    exact mul_le_mul a.compare_pos (k.trans (z.weight_low _ _ _))
      (floor_pos _).le (by linarith [a.compare_pos])
  have p := z.late ht (le.trans z.child.valid) t h
  have v := (zero_le_one.trans (le_add_of_nonneg_right (Scales.scale_pos 14 (a.i+1)).le))
  apply (u.weight_high ht le t).trans
  apply (le_mul_of_one_le_right v p).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤2))
    (w.pos _).le

end Insertion

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {s : Start}

/-- A sequence with strictly negative rate `a < 0` at index `20` has rate at most `u` at index `19`
for every real `u`. -/
lemma negligible {f : ℕ → ℝ} {a : ℝ} (i : Growth m 20 a f) (n : a<0) (u : ℝ) :
    Cost m u f := by
  intro v _
  have j : Growth m 20 0 (fun x => (level 19 v (m.idx x))⁻¹) :=
    (Growth.level_up m (by decide : 19<20) (-v)).transfer
      (Eventually.of_forall fun _ => (level_neg _ _ _).symm)
  exact i.abs.compare j (by linarith) (Eventually.of_forall fun _ => level_pos _ _ _)

namespace Family
variable (b : Family s m)

/-- The comparison constants `compareCost` of the stages have rate at most `0` at index `19`. -/
lemma price : Cost m 0 (fun i => (b.a i).compareCost) :=
  (Growth.num m 19 2).plus (((Growth.num m 19 1).plus
    (b.cost ((Growth.succ Slot.horizon 14).up (by decide : 14<19)))).mul
      (((Growth.num _ _ 12).mul (b.cost (Slot.deltaInv (by decide : 0<19)))).mul
        (b.cost (Slot.repeated.rayCost.up (by decide : 14<19)))))

/-- Twice the floor, `2 * shadeFloor (b.idx i)`, has rate at most `u` at index `19` for every real
`u`. -/
lemma floor_decay (u : ℝ) : Cost m u (fun i => 2*shadeFloor (b.idx i)) :=
  negligible ((Growth.num _ _ 2).mul_left (b.levelG 20 (-1/2)))
    (mul_neg_of_neg_of_pos (by norm_num) (b.ratio_pos _)) u

variable {b}
namespace Cut
variable (U : b.Cut)
/-- The cut ends no later than the current shear cycle of every stage: `U.time i ≤ (b.a i).endTime`.
These are the terminal times at which the weight of the upcoming insertion is defined. -/
def Short := ∀ i, U.time i ≤ (b.a i).endTime

/-- The support and time weight of the terms local to the upcoming insertion, for a short cut: the
mask support `(b.a i).disk` and the weight `(b.a i).add.weight` on `[0, U.time i]`. The supremum of
the weight has rate at most `0` at index `19`. -/
def cover (l : U.Short) : Cover U.deck where
  set i := (b.a i).disk
  clock i := (b.a i).add.weight (U.positive i) (l i)
  closed i := (b.a i).canvas.closed _
  tile i := (b.a i).canvas.tile _ (b.a i).plan.step.suit.short
  small := by
    apply ((Growth.num m 19 1).plus (b.scaleG (by decide : 14<19))).upto
    apply Eventually.of_forall
    intro i
    rw [abs_of_nonneg (norm_nonneg _)]
    apply le_trans _ (le_abs_self _)
    apply (ContinuousMap.norm_le _ (by linarith [Scales.scale_ge 14 (b.idx i)])).mpr
    intro t
    rw [Real.norm_eq_abs,abs_of_pos (Transverse.Gauge.pos _ _)]
    exact (b.a i).add.weight_high _ _ _

/-- On the early intervals `[0, b.early i]` the supremum of the weight of the upcoming insertion has
rate at most `u` at index `19` for every real `u`. -/
lemma quiet (l : U.Short) : Quiet U.early (U.cover l) := by
  intro u
  apply (b.floor_decay u).upto
  filter_upwards [b.eventual dark_late] with i e
  rw [abs_of_nonneg (norm_nonneg _)]
  apply le_trans _ (le_abs_self _)
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (floor_pos _).le)).mpr
  intro t
  rw [Real.norm_eq_abs,abs_of_pos ((trimClock _ _).pos _)]
  exact (b.a i).add.weight_early _ _ (toTime (U.early.le i) t)
    (t.property.2.trans (b.before i)) e

end Cut

/-- The new phase of stage `i`: the linear functional `y ↦ (n · y) / μ` on the physical plane, with
carrier `n = (b.a i).dir` and wavelength `μ = (b.a i).wave`. The deck of a cut of `b.child` is the
deck of the older cut pushed along `b.φ`. -/
def φ (b : Family s m) (i : ℕ) := (b.a i).wave⁻¹ • carrier (b.a i).dir

/-- A cut of the child family, viewed as a cut of `b`, is short, because the child solutions are
defined on `[0, (b.a i).endTime]`. -/
lemma prior (U : b.child.Cut) : (older U).Short := U.hi

/-- Nested weights and supports give the absorption property of the induction. Let `U` be a short
cut of the child family and `C` any class on the deck of the older cut. Then the raised class
`raised C ((older U).cover (prior U)) b.φ` contains, with energy, every term local to the next
insertion, i.e. local for `U.cover l`. -/
lemma absorbs (U : b.child.Cut) (C : Space (older U).deck) (l : U.Short) :
    Accepts (raised C ((older U).cover (prior U)) b.φ) (U.cover l) := by
  intro f i
  apply Local.raised
  apply i.change b.price
  filter_upwards [b.child.eventual dark_late] with k t
  exact ⟨(b.a k).add.sub,(b.a k).add.domination _ _ (l k) t,
    (by norm_num : (0:ℝ)≤2).trans (b.a k).compare_pos⟩

end Family
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {s : Start}
namespace Family
variable {b : Family s m}

/-- Every stage of the family lives on a time interval of length at most `1/8`. -/
def Brief (b : Family s m) := ∀ i, (b.a i).T ≤ 1/8
/-- After one insertion every stage lives on a time interval of length at most `1/8`. -/
lemma brief (b : Family s m) : b.child.Brief := fun i => (b.a i).slot.short

/-- The size bound `H_13(b.idx i)` of the exact material solution of stage `i`. -/
def A (b : Family s m) (i : ℕ) := Scales.scale 13 (b.idx i)
/-- The Gevrey radius `previous (b.idx i) = H_18(b.idx i) ^ (-1)` of the exact material solution of
stage `i`. -/
def r (b : Family s m) (i : ℕ) := previous (b.idx i)
/-- The radii `b.r` are admissible: positive, with reciprocals of finite rate at index `18`. -/
lemma broad (b : Family s m) : Broad m b.r := by
  refine ⟨Eventually.of_forall fun _ => previous_pos _,_,(b.levelG 18 1).transfer ?_⟩
  exact Eventually.of_forall fun _ => by simp [r,previous,level_neg]

/-- The size bounds `b.A` have rate at most `0` at index `19`. -/
lemma costA (b : Family s m) : Cost m 0 b.A := b.scaleG (by decide : 13<19)
/-- The number `(101/100) * λ_19 ^ depth`, `λ_19 = 6/5`. The norms of the physical embeddings of
the stages have at most this rate at index `19` (`Cut.freq`), and it is the early derivative rate
`q` of the `Master` of the base stage (`Family.base`). -/
def rateBound (b : Family s m) := (101/100)*b.ratioAt 19

namespace Cut
variable (U : b.Cut)

/-- The norms `‖ι‖` of the physical embeddings of the stages have rate at most `b.rateBound` at
index `19`. -/
lemma freq : Frequency U.deck b.rateBound := by
  apply (b.levelG 19 (101/100)).upto
  exact Eventually.of_forall fun i => (abs_of_nonneg (norm_nonneg _)).le.trans
    ((b.a i).embed.trans (le_abs_self _))

/-- The solution of stage `i` restricted to `[0, U.time i]` is a `Material` solution with radius
`b.r i` and size `b.A i`. -/
lemma material (i : ℕ) : Material (U.deck.ι i) (U.deck.Γ i) (U.positive i) (U.deck.d i)
    (b.r i) (b.A i) (U.θ i) (U.X i) :=
  (b.a i).station.flow.cut _ _

/-- Pressure bound on a cut: at every label `p` and time `t ≤ U.time i`, the matrix `Q = C · adj F`
(the negative pressure Hessian) of the restricted solution satisfies `-H |v|² ≤ v · Q v` for all
plane vectors `v`, with `H = allotted (b.idx i) = 1 - 2 ^ (-(b.idx i))`. -/
lemma pressure (i : ℕ) (p : (b.a i).P) (t : Time (U.time i)) :
    Lower (allotted (b.idx i)) (atPath (U.deck.ι i) (U.θ i) (U.X i) p t).Q := by
  have k := (b.a i).station.flow
  change Lower _ (atPath (b.a i).ι (Fiber.cut (U.hi i) (b.a i).θ)
    (cutB (U.hi i) (b.a i).X) p t).Q
  rw [cut_atPath _ k.energy.nice k.heat.smooth]
  exact (b.a i).station.pressure _ _

/-- Base hypotheses of the Newton scheme on a cut. If all stages are brief, `8 * b.A i ≤ K` and `1 ≤
K * U.time i`, then the restricted solution of stage `i` satisfies `Base` at radius `b.r i` with
constant `K`. -/
lemma base (v : b.Brief) (i : ℕ) (K : ℝ) (k : 8*b.A i ≤ K) (y : 1 ≤ K*U.time i) :
    Base (U.deck.ι i) (b.r i) K (U.θ i) (U.X i) := by
  have w := U.material i
  have a := w.nn
  have d : U.deck.T i ≤ 1/8 := (U.hi i).trans (v i)
  have z : 1≤b.A i := Scales.scale_ge _ _
  have u : 0<U.deck.T i := U.positive i
  have l : b.A i ≤ K/8 := by linarith
  have h : 8*b.A i^2≤(K/2)^2 := by
    nlinarith [sq_nonneg (b.A i),mul_nonneg (sub_nonneg.mpr k)
      (show 0≤K+8*b.A i by linarith)]
  refine ⟨u,by linarith,by linarith,y,w.stored.flow.mono l,w.stored.net.mono l,?_,?_⟩
  · exact fun p t => lower_of_norm (w.stored.flow.a.entries p t) (w.trueAt p t).det h
  intro p t
  exact (U.pressure _ p t).cushion (w.trueAt p t).det (by
    apply le_trans (mul_le_mul_of_nonneg_left (allotted_le _) (by positivity))
    nlinarith)

/-- If all stages are brief, `8 * b.A i ≤ K` and `1 ≤ K * U.time i`, then the exact coefficients
`(U.J i, U.M i)` satisfy the hypothesis `Stable` of the projected Jacobi inverse at radius
`entryRadius (b.r i) K` with constant `K`, for some smallness parameter `B`. -/
lemma stable (v : b.Brief) (i : ℕ) (K : ℝ) (k : 8*b.A i ≤ K) (y : 1 ≤ K*U.time i) :
    ∃ B, Stable (U.deck.ι i) (entryRadius (b.r i) K) K B (U.J i) (U.M i) := by
  have a := U.base v i K k y
  have w := U.material i
  have g : Gain (U.deck.ι i) (entryRadius (b.r i) K) (margin K)
      (0:Body (U.deck.P i) (U.deck.T i)) :=
    (Gain.zero (entryRadius_pos a.rad a.one)).mono (margin_pos a.one).le
  have c := a.prepare le_rfl w.energy.nice w.heat.smooth g
    (ht:=U.deck.ht i) (by rw [add_zero];exact w.exactPath.path)
  rw [add_zero] at c
  exact ⟨_,c⟩

/-- Ordinary invertibility at every terminal time. If all stages are brief, the exact coefficients
`U.J`, `U.M` of any cut are `Invertible`: they are periodic and satisfy `Stable` at admissible radii
with constants of rate at most `0` at index `19`. The constants are `K i = 8 * b.A i + c⁻¹`, with
`c` a common lower bound of the early times. -/
lemma invert (v : b.Brief) : Invertible U.deck U.J U.M := by
  obtain ⟨c,p,h⟩ := b.pos
  let K (i : ℕ) := 8*b.A i + c⁻¹
  have k (i : ℕ) : 8*b.A i ≤ K i := le_add_of_nonneg_right (inv_pos.mpr p).le
  have y (i : ℕ) : 1 ≤ K i*U.time i := by
    have q := (U.material i).nn
    exact (inv_mul_cancel₀ p.ne').symm.le.trans
      (mul_le_mul (le_add_of_nonneg_left (by positivity)) ((h i).trans
        ((b.before i).trans (U.lo i))) p.le (by unfold K;positivity))
  have a : Growth m 18 0 K := ((Growth.num _ _ 8).mul
    (b.scaleG (by decide : 13<18))).plus (Growth.num _ _ _)
  obtain ⟨_,d,t⟩ := b.broad
  refine ⟨fun i => entryRadius (b.r i) (K i),K,⟨Eventually.of_forall fun i =>
    entryRadius_pos (previous_pos _) (U.base v i _ (k i) (y i)).one,d,t.entryInv a⟩,
    a.up (by decide),Eventually.of_forall fun i => ?_⟩
  exact ⟨(U.material i).sheet.rep,(U.material i).sheet.repC,U.stable v i _ (k i) (y i)⟩

end Cut
end Family
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {s : Start}

section
variable {D : Deck m} {f : D.Fn} {x : D.F2} {F : D.F4} {J : D.J4}
    {u r : ℕ → ℝ} {a : ℝ}

/-- A family of vector fields whose components are periodic and satisfy multiplier bounds of size `u
n` at radius `r n`, eventually along `m`, with `r` admissible and `u` of rate at most `a` at index
`19`, has order `a` in each component (multiplier bounds only). -/
lemma O2.mult (p : Broad m r) (k : Cost m a u)
    (h : ∀ᶠ n in m.along, Periods (D.Γ n) (x n) ∧ Uniform (D.ι n) (r n) (u n) (x n)) :
    O2 D false a x :=
  ⟨Order.mult p k (h.mono fun _ y => ⟨y.1.x,y.2.x⟩),
   Order.mult p k (h.mono fun _ y => ⟨y.1.y,y.2.y⟩)⟩

/-- A family of matrix fields whose entries are periodic and satisfy multiplier bounds of size `u n`
at radius `r n`, eventually along `m`, with `r` admissible and `u` of rate at most `a` at index
`19`, has multiplier order `a` in each entry. -/
lemma O4.mult (p : Broad m r) (k : Cost m a u)
    (h : ∀ᶠ n in m.along, PeriodicMat (D.Γ n) (F n) ∧ MatrixBound (D.ι n) (r n) (u n) (F n)) :
    O4 D a F :=
  ⟨O2.mult p k (h.mono fun _ y => ⟨y.1.x,y.2.x⟩),
   O2.mult p k (h.mono fun _ y => ⟨y.1.y,y.2.y⟩)⟩

/-- A family of triples of matrix fields whose entries are periodic and satisfy multiplier bounds of
size `u n` at radius `r n`, eventually along `m`, with `r` admissible and `u` of rate at most `a` at
index `19`, has multiplier order `a` in each entry. -/
lemma OT.mult (p : Broad m r) (k : Cost m a u)
    (h : ∀ᶠ n in m.along, CyclicMat (D.Γ n) (J n) ∧ TensorSup (D.ι n) (r n) (u n) (J n)) :
    OT D a J :=
  ⟨O4.mult p k (h.mono fun _ y => ⟨y.1.a,y.2.a⟩),
   O4.mult p k (h.mono fun _ y => ⟨y.1.b,y.2.b⟩),
   O4.mult p k (h.mono fun _ y => ⟨y.1.c,y.2.c⟩)⟩

end

namespace Family
variable {b : Family s m} {q : ℝ}

/-- Simultaneous phase control over all the time cuts of a family: the information kept by the
induction on the number of angles, for every terminal time `U`. The cost `q` per physical derivative
on the early interval (a rate at index `19`) stays unchanged as the class is lifted through more
angles. -/
structure Master (b : Family s m) (q : ℝ) where
  /-- The class of fields attached to each terminal time. -/
  cls : ∀ U : b.Cut, Space U.deck
  /-- Restriction in time from a cut `U` to a shorter cut `V` maps the class of `U` into the class
  of `V`. -/
  folds : ∀ (U V : b.Cut) (l : ∀ i, V.time i≤U.time i),
    Folds (U.short (V:=V) l) (cls U) (cls V)
  /-- Early derivative estimate: after restriction to `[0, b.early i]`, any list of `l` physical
  derivatives of a member of the class has order `l * q`. -/
  calm : ∀ U, Calm U.early (cls U) q
  /-- The exact coefficients are ordinarily invertible, and the projected inverse maps forces in the
  energy class to solutions in the energy class, with two time derivatives. -/
  solve : ∀ U, Preserves (cls U) U.J U.M
  /-- The exact coefficients `F`, `F_t`, `F_tt` belong to the multiplier class. -/
  frame : ∀ U, Flow (cls U) U.J
  /-- The exact coefficient `C` belongs to the multiplier class. -/
  force : ∀ U, Coef (cls U) U.M
  /-- For a short cut, the energy class contains the terms local to the upcoming insertion. -/
  absorb : ∀ U (l : U.Short), Accepts (cls U) (U.cover l)

/-- The base stage of the induction: for a brief family, the classes of all order-zero fields
(`whole`) at every terminal time form a `Master` with early derivative rate `b.rateBound`. -/
def base (v : b.Brief) : Master b b.rateBound where
  cls U := whole U.deck
  folds _ _ _ := Folds.whole _
  calm U := Calm.whole _ U.freq
  solve U := Preserves.whole (U.invert v)
  frame U := OT.mult b.broad b.costA
    (Eventually.of_forall fun i => ⟨(U.material i).sheet.rep,(U.material i).stored.flow⟩)
  force U := O4.mult b.broad b.costA
    (Eventually.of_forall fun i => ⟨(U.material i).sheet.repC,(U.material i).stored.net⟩)
  absorb _ _ _ l := l.energy

namespace Master
variable (w : Master b q)
/-- The class at the next angle for a cut `U` of the child family: the fields which, to every
negative order, are the sum of a lifted member of the old class at the older cut and a term local to
the insertion (`raised`). -/
def lift (U : b.child.Cut) : Space U.deck :=
  raised (w.cls (older U)) ((older U).cover (prior U)) b.φ

/-- The lifted classes restrict from a cut `U` of the child family to a shorter cut `V`. -/
lemma restrict (U V : b.child.Cut) (l : ∀ i, V.time i≤U.time i) :
    Folds (U.short (V:=V) l) (w.lift U) (w.lift V) :=
  (w.folds (older U) (older V) l).raised (B:=(older U).short (V:=older V) l)
    (S:=(older U).cover (prior U))
    (W:=(older V).cover (prior V)) (fun _ => Set.Subset.rfl)
    (fun i => (b.a i).add.weight_cut _ _ _ (l i)) b.φ

/-- The lifted classes satisfy the early derivative estimate with the same rate `q`, independently
of the frequency of the new angle. -/
lemma lift_calm (U : b.child.Cut) : Calm U.early (w.lift U) q :=
  (w.calm (older U)).raised ((older U).quiet (prior U)) (φ:=b.φ) U.freq

end Master
end Family
end Phase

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
variable {T' : ℝ} {k' : T'≤T} {ht' : 0<T'}

/-- A time-independent field with the Gevrey bound `Bound r A` is a multiplier `Mult ι r A` along
any embedding `ι`. -/
lemma Step.const_mult (a : Step ht f 0) (b : Bound r A f) (ι : Hom Plane P) :
    Mult ι r A f :=
  ⟨b,fun p => ContinuousMap.const _ (coeffAt ι b p (start ht)),fun _ t _ => (a.time _ t).symm⟩

omit [NormedSpace ℝ P] in
/-- Restriction to a shorter time interval `[0,T']` preserves `Γ`-periodicity of the three entries
of a jet. -/
lemma Recurs.cut (a' : Recurs Γ a) (k' : T'≤T) : Recurs Γ (cutJ k' a) :=
  ⟨a'.a.cut k',a'.b.cut k',a'.c.cut k'⟩

/-- The angular derivative `∂_z u` of a profile `u` does not depend on time. -/
lemma Profile.slope_step (p : Profile Γ ht r A u v) : Step ht (dz u) 0 := by
  have i := p.fixed.dz p.shape.smooth (by exact contDiff_const)
  rwa [show dz (0:Field (P × ℝ) T) = 0 from col_zero _] at i

/-- If `0 ∈ Γ`, the angular derivative `∂_z u` of a profile, restricted to `[0,T']`, is continuous
and has zero mean over one period of the new angle. -/
lemma Profile.slope_flat (p : Profile Γ ht r A u v) (z : (0:P) ∈ Γ) (k' : T'≤T) :
    Split.Flat (cut k' (dz u)) := by
  have j := Reg.cut p.shape.smooth k'
  have w := mean_dz j ((p.per.cut _).vertical z)
  rw [show dz (cut k' u) = cut k' (dz u) from cut_col p.shape.smooth _ _] at w
  exact ⟨(Reg.cut p.slope.smooth k').continuous,w⟩

/-- The restriction of a tone to the shorter time interval `[0,T']`. -/
def Tone.trim (m : Tone P T) (k' : T'≤T) : Tone P T' :=
  ⟨cutJ k' m.c,cutB k' m.y,cut k' m.heat,cut k' m.force⟩

omit [NormedSpace ℝ P] in
/-- Restriction of the leading-symbol relations. If the background satisfies `tangent J C x`, the
tone `m` has the shape `Tone.Shape` for `(J.1, C, n)`, and its displacement is `m.y = jetBy m.c
(branch J n)`, then after restriction to `[0,T']` the relations `Split.Leading` hold for the
restricted coefficients `J`, `C`, the restricted amplitude jet, displacement and net acceleration of
the tone, and the restricted scalar coefficient jet `pitchJet J x n`. -/
lemma Tone.leading_cut (m : Tone P T) (d : tangent J C x)
    (h : m.y = jetBy m.c (branch J n))
    (w : m.Shape Γ ht J.1 C n) (k' : T'≤T) :
    Split.Leading (cutT k' J) (cutM k' C) n (cutJ k' m.c) (cutB k' m.y)
      (cutV k' (net m.heat m.y)) (cutJ k' (pitchJet J x n)) := by
  have t : tangent (cutT k' J) (cutM k' C) (cutV k' x) := congrArg (cutM k') d
  exact Split.of_chord t (m.trim k') (congrArg (cutB k') h) (congrArg (cutV k') w.law)

/-- If `f` satisfies `Fast S ρ r A` on `[0,T]`, and `ν` is a weight on `[0,T']`, `T' ≤ T`, that
dominates the restriction of `ρ`, then the restriction of `f` to `[0,T']` satisfies `Fast S ν r A`.
-/
lemma Fast.prefix (h : Fast S ρ r A f) (k' : T'≤T) {ν : Clock T'}
    (g : domin (trimClock k' ρ) ν 1) : Fast S ν r A (Fiber.cut k' f) := by
  simpa only [one_mul] using (h.cut k').change g zero_le_one

/-- If both components of `x` satisfy `Fast S ρ r A` on `[0,T]` and the weight `ν` on `[0,T']`, `T'
≤ T`, dominates the restriction of `ρ`, then the restriction of `x` satisfies `FastVec S ν r A`. -/
lemma FastVec.prefix (h : FastVec S ρ r A x) (k' : T'≤T) {ν : Clock T'}
    (g : domin (trimClock k' ρ) ν 1) : FastVec S ν r A (cutV k' x) :=
  ⟨h.x.prefix k' g,h.y.prefix k' g⟩

/-- If all components of the body `X` satisfy `Fast S ρ r A` on `[0,T]` and the weight `ν` on
`[0,T']`, `T' ≤ T`, dominates the restriction of `ρ`, then the restriction of `X` satisfies
`FastBody S ν r A`. -/
lemma FastBody.prefix (h : FastBody S ρ r A X) (k' : T'≤T) {ν : Clock T'}
    (g : domin (trimClock k' ρ) ν 1) : FastBody S ν r A (cutB k' X) :=
  ⟨h.a.prefix k' g,h.b.prefix k' g,h.c.prefix k' g⟩

/-- If the three entries of the jet `a` satisfy `Fast S ρ r A` on `[0,T]` and the weight `ν` on
`[0,T']`, `T' ≤ T`, dominates the restriction of `ρ`, then the restriction of `a` satisfies `FastJet
S ν r A`. -/
lemma FastJet.prefix (h : FastJet S ρ r A a) (k' : T'≤T) {ν : Clock T'}
    (g : domin (trimClock k' ρ) ν 1) : FastJet S ν r A (cutJ k' a) :=
  ⟨h.a.prefix k' g,h.b.prefix k' g,h.c.prefix k' g⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales
variable {s : Start} {a : State s} {T : ℝ}

namespace State
/-- The weighted size constant of the tone inserted at stage `a` (`Insertion.size`). It is
`strikeCost T K M A B` with the time `T = a.endTime`, the constant `K = 3 * a.cost ^ 4` of the
scalar data, the comparison factor `M = 2` of the weights, the bound `A = H_14(a.i)` for the
background coefficients and the carrier, and the bound `B = a.cost * H_9(a.i)` for the temperature
amplitude of the tone. -/
def sizeCost (a : State s) := strikeCost a.endTime (Transverse.Positive.constant a.cost) 2
  (Scales.scale 14 a.i) (a.cost * Scales.scale 9 a.i)
/-- The exact coefficients `(I + D X, D X_t, D X_tt)` of stage `a` on `[0, a.endTime]`. -/
def bundle (a : State s) := frames a.ι a.path
/-- The exact coefficient `C = D (X_tt - (0, θ))` of stage `a` on `[0, a.endTime]`. -/
def force (a : State s) := D a.ι (net a.temp a.path)
end State

namespace Insertion
variable (z : Insertion a)
/-- The tone of the insertion `z` (the slowly varying data `c`, `Y₀`, `h`, `α`), built from its beam
on the background coefficients of `a`, with carrier `a.dir`, normalization `z.e` and cutoff `z.f`.
-/
def note := tone z.beam a.bundle a.force a.dir z.entry.pos z.f

/-- The tone of the insertion has weighted size `a.sizeCost` at radius `a.radius` on the support
`a.disk`, for the wave weight `z.e * B(0,t)` (the weight of the initial-value datum of the beam at
the label `0`). -/
lemma size : z.note.Size a.disk (gauges (z.beam.first z.entry.pos) 0) a.radius a.sizeCost :=
  z.sh.ing.size z.sh.base.stored

/-- The tone of the insertion satisfies the structural relations `Tone.Shape` for the background
coefficients `(F, C)` of `a`, the period set `a.Γ` and the carrier `a.dir`. -/
lemma form : z.note.Shape a.Γ a.pos a.bundle.1 a.force a.dir :=
  z.res.shape z.entry.pos z.sh.base.sheet z.sh.ing.ne (z.sh.ing.repeats.scale z.e)
    (z.sh.ing.steady.scaled z.e)

/-- For every `T ≤ a.endTime`, the background coefficients, the tone and the scalar coefficient jet
`z.beam.coeff`, all restricted to `[0,T]`, satisfy the leading-symbol relations `Split.Leading` with
carrier `a.dir`. -/
lemma law (k : T≤a.endTime) :
    Split.Leading (cutT k a.bundle) (cutM k a.force) a.dir (cutJ k z.note.c)
      (cutB k z.note.y) (cutV k (net z.note.heat z.note.y)) (cutJ k z.beam.coeff) := by
  rw [z.res.pitchJet]
  exact z.note.leading_cut z.sh.base.sheet.tangent rfl z.form k

/-- The coefficient jet `z.beam.coeff` of the scalar amplitude equation is `a.Γ`-periodic. -/
lemma recurs : Recurs a.Γ z.beam.coeff := by
  rw [z.res.pitchJet]
  exact z.sh.base.sheet.rep.pitchJet z.sh.base.sheet.repX _

/-- On `[0,T]`, `0 < T ≤ a.endTime`, the wave weight `z.e * B(0,t)` is at most the full weight
`z.weight ht k`. -/
lemma subclock (ht : 0<T) (k : T≤a.endTime) :
    domin (trimClock k (gauges (z.beam.first z.entry.pos) 0)) (z.weight ht k) 1 :=
  z.beam.subclock z.entry.pos (floor_pos a.i).le ht k 0

/-- For `0 < T ≤ a.endTime` there are a coefficient bound `B` and two-endpoint scalar data on
`[0,T]` (one datum for each label, with constant `3 * a.cost ^ 4`) satisfying `ModeBound` on
`a.disk` at radius `a.radius` for the restricted coefficient jet `z.beam.coeff`, the reference
weight `z.weight ht k` and the comparison factor `2`. -/
lemma modes (ht : 0<T) (k : T≤a.endTime) :
    ∃ B, ∃ U : a.P → Transverse.Datum T (Transverse.Positive.constant a.cost) true,
      ModeBound a.disk (z.weight ht k) a.radius B 2 (cutJ k z.beam.coeff) U := by
  obtain ⟨_,_,p⟩ := z.sh.ing.control
  exact ⟨_,_,p.terminal ht k z.sh.ing.closed z.sh.ing.nearby z.entry.pos (floor_pos _).le⟩

/-- For `0 < T ≤ a.endTime`, the profile slope `∂_z ψ` restricted to `[0,T]` is periodic for
`nextPeriods a.Γ = a.Γ × ℤ` and is a multiplier of size `H_9(a.i)` at radius `a.radius` along the
extended embedding `a.extension`. -/
lemma slope (ht : 0<T) (k : T≤a.endTime) :
    Repeats (nextPeriods a.Γ) (cut k (dz z.ψ)) ∧
      Mult a.extension a.radius (Scales.scale 9 a.i) (cut k (dz z.ψ)) := by
  have h := z.sh.ing.profile
  exact ⟨h.per.dz.cut k,(h.slope_step.cut ht k).const_mult (h.slope.cut k) _⟩

end Insertion

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {s : Start}
namespace Family
variable {b : Family s m}

variable (b)

/-- The radii `(b.a i).radius` of the insertions are admissible. -/
lemma rad : Broad m (fun i => (b.a i).radius) := by
  have h : Growth m 18 0 (fun i => (shrink (b.idx i))⁻¹) :=
    ((b.levelG 16 1).up (by decide : 16<18)).transfer
      (Eventually.of_forall fun i => by simp [shrink,level_neg])
  obtain ⟨_,d,t⟩ := b.broad
  exact ⟨Eventually.of_forall fun i => (b.a i).radius_pos,d,
    ((t.inv_mul h).inv_mul h).inv_div (Growth.num _ _ 16)⟩

/-- The ray size constants `(b.a i).cost` have rate at most `0` at index `19`. -/
lemma pay : Cost m 0 (fun i => (b.a i).cost) :=
  b.cost (Slot.repeated.rayCost.up (by decide : 14<19))

/-- The end times `(b.a i).endTime` of the shear cycles have rate at most `0` at index `19`. -/
lemma timePay : Cost m 0 (fun i => (b.a i).endTime) :=
  b.cost (Slot.repeated.span.up (by decide : 14<19))

/-- If the times `y i` have rate at most `0` at index `19`, then so do the constants `modeCost (y i)
(3 * (b.a i).cost ^ 4) 2` of the weighted scalar solution operators. -/
lemma modePay {y : ℕ → ℝ} (t : Cost m 0 y) :
    Cost m 0 (fun i => modeCost (y i) (Transverse.Positive.constant (b.a i).cost) 2) :=
  ((Growth.num _ _ 2).mul (t.priceG b.pay)).mul ((Growth.num _ _ _).power 2)

/-- The tone size constants `(b.a i).sizeCost` have rate at most `0` at index `19`. -/
lemma notePay : Cost m 0 (fun i => (b.a i).sizeCost) := by
  have y := b.modePay b.timePay
  have a := b.scaleG (by decide : 14<19)
  have g := b.pay
  have w := b.scaleG (by decide : 9<19)
  unfold State.sizeCost strikeCost chordCost
  dsimp only
  gpoly

/-- The norms of the carriers `(b.a i).dir` have rate at most `0` at index `19`. -/
lemma direction : Cost m 0 (fun i => ‖(b.a i).dir‖) := by
  apply b.costA.upto
  exact Eventually.of_forall fun i => (abs_of_nonneg (norm_nonneg _)).le.trans
    ((b.a i).active.size.trans (le_abs_self _))

/-- The reciprocals `(n · n)⁻¹` for the carriers `n = (b.a i).dir` have rate at most `0` at index
`19`. -/
lemma axis : Cost m 0 (fun i => (pair (b.a i).dir (b.a i).dir)⁻¹) :=
  (b.scaleG (by decide : 14<19)).upto (Eventually.of_forall fun i =>
    (b.a i).add.sh.ing.inv.trans (le_abs_self _))

/-- The wavelengths `(b.a i).wave = H_19(b.idx i) ^ (-6/5)` have rate at most `-(6/5) * b.ratioAt
19` at index `19`. -/
lemma wave : Cost m (-(6/5)*b.ratioAt 19) (fun i => (b.a i).wave) := b.levelG 19 _

/-- The relative size `(b.a i).wave * allowance (b.idx i)` of the wavelength has rate at most `a`
at index `19` for some `a < 0`. Here `allowance j = H_19(j) ^ (101/100)` bounds the norm of the old
embedding; the product is the companion's `ε = μ R_I`, with `μ` the wavelength. -/
lemma ratioBound : ∃ a, a<0 ∧ Cost m a
    (fun i => (b.a i).wave*allowance (b.idx i)) :=
  ⟨_,by nlinarith only [b.ratio_pos 19],b.wave.times (b.levelG 19 (101/100))⟩

variable {b}
/-- The terminal times of a cut of the child family have rate at most `0` at index `19`. -/
lemma Cut.timeCost (U : b.child.Cut) : Cost m 0 U.time := by
  apply b.timePay.upto
  exact Eventually.of_forall fun i => (abs_of_pos (U.positive i)).le.trans
    ((U.hi i).trans (le_abs_self _))

end Family
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales
variable {s : Start} {a : State s} {T : ℝ}

namespace State
variable (a)
/-- The bound `allowance a.i` on the embedding norm is positive. -/
lemma allowance_pos : 0<allowance a.i := level_pos _ _ _
/-- The wavelength `a.wave` is positive. -/
lemma wave_pos : 0<a.wave := level_pos _ _ _
/-- The slow derivative direction `(allowance a.i)⁻¹ • still a.ι`, the old embedding inside `P × ℝ`
divided by the bound on its norm, has norm at most `1`. -/
lemma slow_bound : ‖Split.slow a.ι (allowance a.i)⁻¹‖ ≤ 1 := by
  rw [Split.slow,norm_smul,Real.norm_of_nonneg (inv_pos.mpr a.allowance_pos).le]
  exact (mul_le_mul_of_nonneg_left ((still_bound _).trans a.embed)
    (inv_pos.mpr a.allowance_pos).le).trans (inv_mul_cancel₀ a.allowance_pos.ne').le

/-- The rescaled new embedding satisfies `‖μ • ι₊‖ ≤ μ * allowance a.i + 2 * ‖n‖`, with `μ =
a.wave`, `ι₊ = a.extension` and `n = a.dir`. -/
lemma normal_bound : ‖a.wave • a.extension‖ ≤ a.wave*allowance a.i + 2*‖a.dir‖ := by
  rw [norm_smul,Real.norm_of_nonneg a.wave_pos.le]
  apply (mul_le_mul_of_nonneg_left (tower_bound a.wave_pos) a.wave_pos.le).trans
  rw [mul_max_of_nonneg _ _ a.wave_pos.le,← mul_assoc,mul_inv_cancel₀ a.wave_pos.ne',one_mul]
  exact max_le ((mul_le_mul_of_nonneg_left a.embed a.wave_pos.le).trans
    (le_add_of_nonneg_right (by positivity)))
    (le_add_of_nonneg_left (mul_pos a.wave_pos a.allowance_pos).le)
end State

namespace Phase
variable {m : Horizon ℕ}
section
variable {r u : ℕ → ℝ} {D : Deck m} {S : Cover D} {x : D.F2} {i : D.J1} {X : D.J2}

/-- A family of vector fields whose components are periodic and satisfy `Fast` bounds of size `u n`
at radius `r n` for the support and weight of the cover `S`, eventually along `m`, with `r`
admissible and `u` of rate at most `0` at index `19`, is local for `S` in each component. -/
lemma L2.mk (w : Broad m r) (k : Cost m 0 u)
    (h : ∀ᶠ n in m.along, Periods (D.Γ n) (x n) ∧
      FastVec (S.set n) (S.clock n) (r n) (u n) (x n)) : L2 S x :=
  ⟨Local.mk w k (h.mono fun _ y => ⟨y.1.x,y.2.x⟩),
    Local.mk w k (h.mono fun _ y => ⟨y.1.y,y.2.y⟩)⟩

/-- A family of jets whose three entries are periodic and satisfy `Fast` bounds of size `u n` at
radius `r n` for the support and weight of the cover `S`, eventually along `m`, with `r` admissible
and `u` of rate at most `0` at index `19`, is local for `S` in each entry. -/
lemma LJ.mk (w : Broad m r) (k : Cost m 0 u)
    (h : ∀ᶠ n in m.along, Recurs (D.Γ n) (i n) ∧
      FastJet (S.set n) (S.clock n) (r n) (u n) (i n)) : LJ S i :=
  ⟨Local.mk w k (h.mono fun _ y => ⟨y.1.a,y.2.a⟩),
    Local.mk w k (h.mono fun _ y => ⟨y.1.b,y.2.b⟩),
    Local.mk w k (h.mono fun _ y => ⟨y.1.c,y.2.c⟩)⟩

/-- A family of bodies whose components are periodic and satisfy `Fast` bounds of size `u n` at
radius `r n` for the support and weight of the cover `S`, eventually along `m`, with `r` admissible
and `u` of rate at most `0` at index `19`, is local for `S` in each component. -/
lemma LB.mk (w : Broad m r) (k : Cost m 0 u)
    (h : ∀ᶠ n in m.along, Cyclic (D.Γ n) (X n) ∧
      FastBody (S.set n) (S.clock n) (r n) (u n) (X n)) : LB S X :=
  ⟨L2.mk w k (h.mono fun _ y => ⟨y.1.a,y.2.a⟩),
    L2.mk w k (h.mono fun _ y => ⟨y.1.b,y.2.b⟩),
    L2.mk w k (h.mono fun _ y => ⟨y.1.c,y.2.c⟩)⟩
end

namespace Family
variable (b : Family s m)

/-- The norms of the slow derivative directions `(allowance (b.idx i))⁻¹ • still ι` of the stages
have rate at most `0` at index `19`. -/
lemma slow : Cost m 0 (fun i => ‖Split.slow (b.a i).ι (allowance (b.idx i))⁻¹‖) :=
  (Growth.num _ _ 1).upto (Eventually.of_forall fun i =>
    (abs_of_nonneg (norm_nonneg _)).le.trans ((b.a i).slow_bound.trans (le_abs_self _)))

/-- The norms `‖μ • ι₊‖` of the rescaled new embeddings of the stages have rate at most `0` at index
`19`. -/
lemma normal : Cost m 0 (fun i => ‖(b.a i).wave • (b.a i).extension‖) := by
  obtain ⟨_,e,t⟩ := b.ratioBound
  exact ((t.weaken e.le).plus ((Growth.num _ _ 2).mul b.direction)).upto
    (Eventually.of_forall fun i => (abs_of_nonneg (norm_nonneg _)).le.trans
      ((b.a i).normal_bound.trans (le_abs_self _)))

end Family
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales
variable {s : Start} {a : State s} {T : ℝ}

namespace State
variable (a)
/-- For `T ≤ a.endTime`, the exact coefficients `(I + D X, D X_t, D X_tt)` of the solution
restricted to `[0,T]` are the restriction of `a.bundle`. -/
lemma frames_prefix (k : T≤a.endTime) :
    frames a.ι (cutB (k.trans a.valid) a.X) = cutT k a.bundle :=
  cut_frames a.active.material.energy.nice k a.ι

/-- For `T ≤ a.endTime`, the coefficient `C` of the solution restricted to `[0,T]` is the
restriction of `a.force`. -/
lemma force_prefix (k : T≤a.endTime) :
    D a.ι (net (cut (k.trans a.valid) a.θ) (cutB (k.trans a.valid) a.X)) =
      cutM k a.force :=
  cut_net a.active.material.energy.nice a.active.material.heat.smooth k a.ι
end State

namespace Phase
open Scales
variable {m : Horizon ℕ} {s : Start}
namespace Family
variable {b : Family s m}
variable {q : ℝ}
namespace Master
variable (w : Master b q)

/-- The leading symbol of the insertions, for a cut `U` of the child family, over the deck of the
older cut. It consists of the old class and cover, the exact old coefficients `J`, `M`, the carrier
`n = dir`, the wavelength `δ = wave`, the slow normalization `d = allowance⁻¹`, the relative size
`μ = wave * allowance`, and, all restricted to `[0, U.time i]`: the amplitude jet `c`, the
displacement `Y₀` and the net acceleration `Y₀'' - (0, h)` of the tone, the scalar coefficient jet
of the beam and the profile slope `∂_z ψ`. The letters are the field names of `Symbol`: its `δ` is
the companion's wavelength `μ`, its `μ` the companion's `ε = μ R_I`, and `d` is `1 / R_I`. -/
def symbol (U : b.child.Cut) : Symbol (older U).deck where
  cls := w.cls (older U)
  cover := (older U).cover (prior U)
  J := (older U).J
  M := (older U).M
  n i := (b.a i).dir
  δ i := (b.a i).wave
  d i := (allowance (b.idx i))⁻¹
  μ i := (b.a i).wave*allowance (b.idx i)
  c i := cutJ (U.hi i) (b.a i).add.note.c
  Y i := cutB (U.hi i) (b.a i).add.note.y
  y i := cutV (U.hi i) (net (b.a i).add.note.heat (b.a i).add.note.y)
  odeCoeff i := cutJ (U.hi i) (b.a i).add.beam.coeff
  z i := cut (U.hi i) (dz (b.a i).add.ψ)

variable (U : b.child.Cut)
/-- The coefficient `J` of the symbol is the restriction of `(b.a i).bundle` to `[0, U.time i]`. -/
lemma frame_eq (i : ℕ) :
    (w.symbol U).J i = cutT (U.hi i) (b.a i).bundle := (b.a i).frames_prefix (U.hi i)
/-- The coefficient `M` of the symbol is the restriction of `(b.a i).force` to `[0, U.time i]`. -/
lemma force_eq (i : ℕ) :
    (w.symbol U).M i = cutM (U.hi i) (b.a i).force := (b.a i).force_prefix (U.hi i)
/-- The scalar coefficient jets of the symbol satisfy `Modes` for its cover: they are periodic and
their two-endpoint scalar problems at the terminal times of `U` satisfy `ModeBound` at admissible
radii with solution constants of rate at most `0` at index `19`. -/
lemma modes : Modes (w.symbol U).cover (w.symbol U).odeCoeff := by
  refine ⟨_,_,_,b.rad,b.modePay U.timeCost,Eventually.of_forall fun i => ?_⟩
  exact ⟨(b.a i).add.recurs.cut _,(b.a i).add.modes _ _⟩

/-- The amplitude jets `c` of the symbol are local for its cover. -/
lemma coeff : LJ (w.symbol U).cover (w.symbol U).c := by
  apply LJ.mk b.rad b.notePay
  apply Eventually.of_forall
  intro i
  let z := (b.a i).add
  exact ⟨z.form.cPer.cut _,z.size.c.prefix _ (z.subclock _ _)⟩

/-- The tone displacements `Y₀` of the symbol, with two time derivatives, are local for its cover.
-/
lemma motion : LB (w.symbol U).cover (w.symbol U).Y := by
  apply LB.mk b.rad b.notePay
  apply Eventually.of_forall
  intro i
  let z := (b.a i).add
  exact ⟨z.form.yPer.cut _,z.size.y.prefix _ (z.subclock _ _)⟩

/-- The net accelerations `Y₀'' - (0, h)` of the tones of the symbol are local for its cover. -/
lemma net_bound : L2 (w.symbol U).cover (w.symbol U).y := by
  apply L2.mk b.rad (b.notePay.plus b.notePay)
  apply Eventually.of_forall
  intro i
  let z := (b.a i).add
  exact ⟨(z.form.yPer.net z.form.heatPer).cut _,
    (z.size.y.net z.size.heat).prefix _ (z.subclock _ _)⟩

/-- The profile slopes `∂_z ψ` of the symbol have order `0` as multipliers on the pushed deck. -/
lemma slope : Order (w.symbol U).deck false 0 (w.symbol U).z :=
  Order.mult b.rad (b.scaleG (by decide : 9<19))
    (Eventually.of_forall fun i => (b.a i).add.slope (U.positive i) (U.hi i))

/-- The symbol of every cut `U` of the child family satisfies the hypotheses `Symbol.Valid` of the
split of the projected inverse. The absorption, preservation and coefficient hypotheses on the old
class come from `w` at the older cut; the remaining ones are the bounds on the actual tone, beam and
profile of the insertions. -/
theorem valid : (w.symbol U).Valid := by
  refine ⟨w.absorb _ (prior U),w.solve _,w.modes U,w.frame _,w.force _,
    b.direction,b.axis,b.ratioBound,b.slow,b.normal,w.coeff U,w.motion U,w.net_bound U,
    w.slope U,Eventually.of_forall fun i => ?_⟩
  let a := b.a i
  let z := a.add
  refine ⟨z.sh.ing.ne,a.wave_pos.ne',mul_inv_cancel_right₀ a.allowance_pos.ne' _,?_,
    z.form.cRun.cut _ _,z.sh.ing.profile.slope_step.cut _ _,
    z.sh.ing.profile.slope_flat a.canvas.zero _⟩
  rw [w.frame_eq,w.force_eq]
  exact z.law (U.hi i)

end Master
end Family
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {s : Start}
namespace Family
variable {b : Family s m}
variable {q : ℝ}
namespace Master
variable (w : Master b q)

/-- The symbol at the full terminal time `(b.a i).endTime` of the insertions. -/
abbrev full := w.symbol b.child.top
variable (b) in
/-- The wave inserted at stage `i`: its displacement `Y`, temperature profile `h₁` and the
primitives `χ` and `π`. -/
def waveData (i : ℕ) := (b.a i).add.signal

/-- The Newton processes of the actual insertions, as a `Process` of the full symbol. For stage `i`,
with `μ = (b.a i).wave` and the inserted wave `(Y, h₁, χ, π) = (b.a i).add.signal`: the temperature
is `θ + μ h₁`, the initial trial body is `X + μ Y`, with the old `θ`, `X` on `[0, (b.a i).endTime]`
lifted to be independent of the new angle, and `U`, `E` are the flux and momentum defects of this
trial (`Signal.defect`, `Signal.error`). The parameters are the radius `(b.a i).radius / 2`, the
constant `K = H_17(b.idx i)`, the bound `outgoing (6/5) = H_19 ^ (6/5 + 1/100)` for the new
embedding, the defect size `Signal.load` and the contraction rate `tolerance = H_19 ^ (-1/10)`. The
hypotheses `Dense` of the iteration come from the insertion step `(b.a i).add.go`. -/
def run : w.full.Process where
  θ i := (b.a i).add.heat
  X i := (b.a i).add.signal.path (b.a i).path (b.a i).wave
  U i := (b.a i).add.signal.defect (b.a i).ι (b.a i).wave
  E i := (b.a i).add.signal.error (b.a i).ι (b.a i).wave
  r i := (b.a i).radius/2
  K i := Scales.scale 17 (b.idx i)
  M i := outgoing (6/5) (b.idx i)
  e i := Signal.load (b.a i).radius (incoming (6/5) (b.idx i))
    (Scales.scale 15 (b.idx i)) (b.a i).wave
  ε i := tolerance (b.idx i)
  dense i := (b.a i).add.go.flight.dense (b.a i).add.go.fit

/-- The exact bodies of the child stages on their full time intervals. -/
def answer : w.full.deck.J2 := b.child.top.X

/-- The exact child bodies are produced by the Newton processes: at every `i`, the difference
between the exact body and the trial body is an output of the iteration. -/
lemma produces : w.run.Produces (w.answer-w.run.X) :=
  fun i => (b.a i).add.go.arrival.correction

/-- The wave weight `e * B(0,t)` of stage `i` on `[0, (b.a i).endTime]` is at most the weight of the
cover of the full symbol. -/
lemma subclock (i : ℕ) : domin (gauges ((b.a i).add.beam.first (b.a i).add.entry.pos) 0)
    (w.full.support.clock i) 1 :=
  (b.a i).add.subclock (b.a i).pos le_rfl

/-- The inserted waves belong to the new energy class of the full symbol: the displacement `Y` with
two time derivatives, the temperature profile `h₁`, the flux primitive `χ` with two time
derivatives, and the pressure primitive `π`. -/
lemma signals : Curve w.full.next true (fun i => (waveData b i).y) ∧
    InSpace w.full.next true (fun i => (waveData b i).heat) ∧
    Trio w.full.next true (fun i => (waveData b i).flow) ∧
    InSpace w.full.next true (fun i => (waveData b i).press) := by
  have a : Accepts w.full.next w.full.support := fun _ j => j.raised _ _
  have y := (Growth.num m 19 1).mul (b.scaleG (by decide : 15<19))
  refine ⟨LB.accept (LB.mk b.rad y ?_) a,a (Local.mk b.rad y ?_),
    LJ.accept (LJ.mk b.rad y ?_) a,a (Local.mk b.rad y ?_)⟩
  · exact Eventually.of_forall fun i =>
      ⟨(b.a i).add.go.flight.packet.repY,
        ((b.a i).add.go.flight.main.change (w.subclock i) zero_le_one).size.y⟩
  · exact Eventually.of_forall fun i =>
      ⟨(b.a i).add.go.flight.packet.repHeat,
        ((b.a i).add.go.flight.main.change (w.subclock i) zero_le_one).size.heat⟩
  · exact Eventually.of_forall fun i =>
      ⟨(b.a i).add.go.flight.packet.repFlow,
        ((b.a i).add.go.flight.main.change (w.subclock i) zero_le_one).size.flow⟩
  exact Eventually.of_forall fun i =>
    ⟨(b.a i).add.go.flight.packet.repPress,
      ((b.a i).add.go.flight.main.change (w.subclock i) zero_le_one).size.press⟩

/-- The coefficients of the trial solutions `(θ + μ h₁, X + μ Y)` are near the leading symbol on the
full interval: they equal the leading coefficients plus the relative size `wave * allowance` times
members of the new multiplier class. -/
lemma init : w.full.Near (w.full.framesOf w.run.X) (w.full.netOf w.run.θ w.run.X) := by
  apply (w.valid b.child.top).begin_wave (B:=waveData b)
    (A:=b.stop.X) (t:=b.stop.θ) w.signals.1 w.signals.2.1
  apply Eventually.of_forall
  intro i
  let z := (b.a i).add
  have y := (b.a i).active.material
  have h := z.sh.ing.profile.shape.smooth
  exact ⟨y.energy.nice,y.heat.smooth,z.size.flow (v:=z.Ψ) h _ _ _,
    z.size.net (v:=z.Ψ) h _ _ _ _⟩

end Master
end Family
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {s : Start}
namespace Family
variable {b : Family s m}
variable {q : ℝ}
namespace Master
variable (w : Master b q)

/-- The terminal radii of the Newton processes, `limitRadius (radius / 2) (H_17(b.idx i))`, are
admissible. -/
lemma radius : Broad m w.run.finalRadius := by
  obtain ⟨_,d,t⟩ := b.rad
  refine ⟨Eventually.of_forall fun i => limitRadius_pos (w.run.dense i).base.rad
    (w.run.dense i).base.one,d,?_⟩
  exact (t.halfInv.entryInv (b.scaleG (by decide : 17<18))).halfInv

/-- The Newton constants `K = H_17(b.idx i)` have rate at most `0` at index `19`. -/
lemma cost : Cost m 0 w.run.K := b.scaleG (by decide : 17<19)

/-- The normalization `(wave * (wave * allowance))⁻¹` of the full symbol has finite rate at index
`19`. -/
lemma amp : ∃ a : ℝ, Cost m a w.full.amp := by
  have j : Cost m ((6/5)*b.ratioAt 19) (fun i => (b.a i).wave⁻¹) :=
    (b.levelG 19 (6/5)).transfer
      (Eventually.of_forall fun _ => by simp [State.wave,wavelength,level_neg])
  have k : Cost m (-(101/100)*b.ratioAt 19) (fun i => (allowance (b.idx i))⁻¹) :=
    (b.levelG 19 (-(101/100))).transfer
      (Eventually.of_forall fun _ => by simp [allowance,level_neg])
  refine ⟨_,(j.times (j.times k)).transfer (Eventually.of_forall fun i => ?_)⟩
  change ((b.a i).wave*((b.a i).wave*allowance (b.idx i)))⁻¹ = _
  rw [mul_inv,mul_inv]

/-- The normalized energy size `|amp| * (2 * (zCost K * e))` of the limits of the Newton processes
has finite rate at index `19`. -/
lemma bounded : ∃ d, Cost m d (fun k => |w.full.amp k| * (2*(zCost (w.run.K k)*w.run.e k))) := by
  obtain ⟨_,u⟩ := w.amp
  have y := b.rad.inv.loadG (b.levelG 19 ((6/5)-18/100))
    (b.scaleG (by decide : 15<19)) b.wave
  exact ⟨_,u.abs.times ((Growth.num _ _ 2).mul_left (w.cost.zG.mul_left y))⟩

/-- The Newton processes of the actual insertions are `Controlled`: the full symbol is valid, the
trial coefficients are near the leading symbol, the normalized initial defects are in the new energy
class, the terminal radii are admissible, the constants `K` have rate zero, the normalized size is
of finite rate, and the contraction factor `tolerance = H_19 ^ (-1/10)` has strictly negative rate.
-/
theorem controlled : w.run.Controlled := by
  obtain ⟨c,t,d,l⟩ := w.signals
  have y := (w.valid b.child.top).begin_defect (B:=waveData b) c t d l
  exact ⟨w.valid _,w.init,y.1,y.2,w.radius,w.cost,w.bounded,
    _,mul_neg_of_neg_of_pos (by norm_num : (-1:ℝ)/10<0) (b.ratio_pos _),b.levelG 19 (-1/10)⟩

/-- On the full insertion interval, the exact coefficients of the child stages are near the leading
symbol. -/
lemma result : w.full.Near b.child.top.J b.child.top.M :=
  w.controlled.output w.produces

end Master
end Family
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {s : Start}

section
variable {D : Deck m} {B : Prefix D} {C : Space D} {W : Space B.deck}

/-- If the class `C` restricts to `W` along the time prefix `B`, then the restriction to the prefix
of a matrix field with entries in `C` has entries in `W`. -/
lemma Folds.coef (h : Folds B C W) {y : D.F4} (v : Coef C y) :
    Coef W (fun i => cutM (B.le i) (y i)) :=
  ⟨⟨h v.x.x,h v.x.y⟩,⟨h v.y.x,h v.y.y⟩⟩

/-- If the class `C` restricts to `W` along the time prefix `B`, then the restriction to the prefix
of a triple of matrix fields with entries in `C` has entries in `W`. -/
lemma Folds.flow (h : Folds B C W) {y : D.J4} (v : Flow C y) :
    Flow W (fun i => cutT (B.le i) (y i)) :=
  ⟨h.coef v.a,h.coef v.b,h.coef v.c⟩

end

namespace Family
variable {b : Family s m} {q : ℝ}

namespace Cut
variable (U : b.Cut)
/-- The exact coefficients `(F, F_t, F_tt)` on a cut are the restriction of those on the full cut
`b.top`. -/
lemma frame_eq (i : ℕ) : U.J i = cutT (U.hi i) (b.top.J i) :=
  cut_frames (b.a i).station.flow.energy.nice (U.hi i) (b.a i).ι
/-- The exact coefficient `C` on a cut is the restriction of that on the full cut `b.top`. -/
lemma force_eq (i : ℕ) : U.M i = cutM (U.hi i) (b.top.M i) :=
  cut_net (b.a i).station.flow.energy.nice (b.a i).station.flow.heat.smooth (U.hi i) (b.a i).ι
end Cut

namespace Master
variable (w : Master b q) (U : b.child.Cut)

/-- The leading coefficients `F_*` of the symbol of a cut `U` are the restriction to `[0, U.time i]`
of those of the full symbol. -/
lemma leading (i : ℕ) : (w.symbol U).leading i = cutT (U.hi i) (w.full.leading i) := by
  unfold Symbol.leading
  rw [w.frame_eq U]
  rfl

/-- The leading coefficient `C_*` of the symbol of a cut `U` is the restriction to `[0, U.time i]`
of that of the full symbol. -/
lemma stress (i : ℕ) : (w.symbol U).stress i = cutM (U.hi i) (w.full.stress i) := by
  unfold Symbol.stress
  rw [w.force_eq U]
  rfl

/-- At every terminal time `U` of the child family, the new exact coefficients `U.J`, `U.M` are near
the leading symbol of `U`. This is obtained by restricting `result` from the full insertion
interval, using that the lifted classes restrict. -/
theorem near : (w.symbol U).Near U.J U.M := by
  obtain ⟨L,G,l,g,k⟩ := w.result
  have y := w.restrict b.child.top U U.hi
  refine ⟨_,_,y.flow l,y.coef g,?_⟩
  filter_upwards [k] with i t
  constructor
  · rw [U.frame_eq,w.leading]
    exact congrArg (cutT (U.hi i)) t.1
  rw [U.force_eq,w.stress]
  exact congrArg (cutM (U.hi i)) t.2

/-- The complete induction step, with the same early derivative rate: a `Master` for the family `b`
gives a `Master` for the family `b.child` after one more insertion. Its classes are the lifted
classes `w.lift`; the inverse at every new terminal time preserves them because the new exact
coefficients are near the valid leading symbol (`near`, `valid`) and are ordinarily invertible
(`Cut.invert`). -/
def next : Master b.child q where
  cls := w.lift
  folds := w.restrict
  calm := w.lift_calm
  solve V := (w.valid V).preserves (w.near V) (V.invert b.brief)
  frame V := ((w.near V).regular (w.valid V)).1
  force V := ((w.near V).regular (w.valid V)).2
  absorb V := absorbs V (w.cls (older V))

end Master
end Family
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {s : Start}
namespace Family
variable {b : Family s m}

/-- The increment `X₊ - X` of the body in one insertion, on the full interval of the child stage,
with the old body lifted to be independent of the new angle. -/
def displacement (b : Family s m) : b.child.top.deck.J2 :=
  fun i => (b.a i).add.Q - upB (b.a i).path
/-- The increment `Θ₊ - Θ` of the temperature in one insertion, on the full interval of the child
stage, with the old temperature lifted to be independent of the new angle. -/
def heating (b : Family s m) : b.child.top.deck.Fn :=
  fun i => (b.a i).add.heat - up (b.a i).temp

/-- In a real vector space, for `r ≠ 0`: `r⁻¹ • (Z - (X + r • Y)) + Y = r⁻¹ • (Z - X)`. -/
lemma normalized {E : Type} [AddCommGroup E] [Module ℝ E] {r : ℝ} (n : r≠0) (X Y Z : E) :
    r⁻¹ • (Z-(X+r • Y)) + Y = r⁻¹ • (Z-X) := by
  rw [← sub_sub,smul_sub _ (Z-X),inv_smul_smul₀ n,sub_add_cancel]

variable {q : ℝ}
namespace Master
variable (w : Master b q)

/-- Conclusion of the induction for the displacement: the normalized increments `(X₊ - X) / μ`, `μ =
(b.a i).wave`, with two time derivatives, belong to the energy class of the next `Master` at the
full terminal time. -/
theorem move : Curve (w.next.cls b.child.top) true
    (fun i => (b.a i).wave⁻¹ • b.displacement i) := by
  apply ((w.controlled.increment w.produces).add w.signals.1).congr
  exact Eventually.of_forall fun i => normalized (b.a i).wave_pos.ne'
    (upB (b.a i).path) (b.a i).add.signal.y (b.a i).add.Q

/-- Conclusion of the induction for the temperature: the normalized increments `(Θ₊ - Θ) / μ`, `μ =
(b.a i).wave`, which equal the wave profile `h₁`, belong to the energy class of the next `Master` at
the full terminal time. -/
theorem heat : InSpace (w.next.cls b.child.top) true
    (fun i => (b.a i).wave⁻¹ • b.heating i) := by
  apply w.signals.2.1.congr
  apply Eventually.of_forall
  intro i
  let a := b.a i
  change a.add.signal.heat = a.wave⁻¹ • ((up a.temp + a.wave • a.add.signal.heat) - up a.temp)
  rw [add_sub_cancel_left,inv_smul_smul₀ a.wave_pos.ne']

end Master
end Family
end Phase

end
end BoussinesqWholePlane.Fiber
