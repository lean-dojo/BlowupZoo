/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Placement

/-!
# Stages and insertion steps

A stage of the symmetric construction and one step to the next. `Start` is a threshold index beyond
which all numerical requirements hold; `Start.exists` provides one. A `State` is an exact material
solution with its label space, reflections, projections, cutoff geometry, support condition for the
temperature, information on labels far from the core, and the quantitative record `Station` centred
at the label of `(1, 1)`. An `Insertion` over a state consists of the beam and its return, the next
cycle, the selected number of erased angles with its maximality, the localized wave, and the Newton
correction of the fourfold trial. `State.extend` proves that every state admits an insertion, and
`State.add` chooses one. `Insertion.coast` bounds the error of the principal update at the core for
all times of the restricted stage.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Scales

/-- A threshold index for the whole construction. Every slot whose index is at least `least`
satisfies the numerical requirements of a stage and those of the fourfold insertion, and the scale
`scale 17 i` is large enough for all `i ≥ least`. All stages of one sequence are built over one
fixed `Start`. -/
structure Start where
  /-- The threshold index. -/
  least : ℕ
  /-- Every slot of index at least `least` satisfies the requirements `Slot.Plan` for running its
  cycle and launching the next wave. -/
  ready : ∀ x : Slot, least ≤ x.i → x.Plan
  /-- Every slot of index at least `least` satisfies the requirements `Slot.Reserve` for the
  insertion of four packets. This is not the structure `Budget` of the Newton scheme. -/
  budget : ∀ x : Slot, least ≤ x.i → x.Reserve
  /-- For every `i ≥ least`, `scale 17 i` is at least `kernelCost`, the constant of the cutoff in
  the mixed endpoint condition, and at least `2^i`. -/
  large : ∀ i ≥ least, CompactRepair.kernelCost ≤ Scales.scale 17 i ∧
    (2:ℝ)^i ≤ Scales.scale 17 i

/-- A threshold index exists, without any hypothesis. -/
lemma Start.exists : Nonempty Start := by
  obtain ⟨k,m⟩ := Slot.all (Slot.eventually_ready.and Slot.reserves)
  have h : ∀ᶠ i : ℕ in atTop, CompactRepair.kernelCost ≤ Scales.scale 17 i ∧
       (2:ℝ)^i ≤ Scales.scale 17 i :=
    ((Growth.num Slot.natural 17 CompactRepair.kernelCost).upper zero_lt_one).and
      ((Growth.geometric Slot.natural 2 (by decide : 0<17)
        (dimensions Slot.natural)).upper zero_lt_one)
  obtain ⟨j,e⟩ := eventually_atTop.1 h
  exact ⟨⟨max k j, fun x a => (m x ((le_max_left k j).trans a)).1,
    fun x a => (m x ((le_max_left k j).trans a)).2,
    fun i a => e i ((le_max_right k j).trans a)⟩⟩

/-- For `i ≥ least` and `r ≤ 1` one has `(r/2) · kernelCost ≤ 8 · (4 · scale 17 i)`, the condition
on the radius under which the mixed Newton scheme is applied with constant `4 · scale 17 i`. -/
lemma Start.gate {s : Start} {i : ℕ} (h : s.least ≤ i) {r : ℝ} (l : r ≤ 1) :
    r/2*CompactRepair.kernelCost ≤ 8*(2*(2*Scales.scale 17 i)) := by
  have k : 0 ≤ CompactRepair.kernelCost := CompactRepair.weights_bound.nn
  nlinarith only [l,k,(s.large i h).1]

/-- One step of the bound at labels far from the core. If `i ≥ least`, `m ≤ q/2048` and `q + 2 ·
quota i + 4 · tolerance i ≤ allotted j`, then `m + margin (4 · scale 17 i) ≤ allotted j / 2048`. -/
lemma Start.spend {s : Start} {i j : ℕ} {m q : ℝ} (h : s.least ≤ i)
    (b : m ≤ q/2048) (a : q+2*quota i+4*tolerance i ≤ allotted j) :
    m+margin (2*(2*Scales.scale 17 i)) ≤ allotted j /2048 := by
  have r : Scales.scale 17 i ≤ 2*(2*Scales.scale 17 i) := by linarith [scale_ge 17 i]
  have w := ((s.large i h).2.trans r).trans
    (le_self_pow₀ ((scale_ge 17 i).trans r) (by decide : 15 ≠ 0))
  have x : margin (2*(2*Scales.scale 17 i)) ≤ quota i/1024 := by
    unfold margin quota
    refine le_trans (one_div_le_one_div_of_le (by positivity : 0<(768000:ℝ)*2^i)
      (mul_le_mul_of_nonneg_left w (by norm_num))) ?_
    rw [pow_add,div_pow,one_pow]
    field_simp
    norm_num
  linarith only [a,b,x,show 0<tolerance i from level_pos _ _ _]

/-- If `m ≤ allotted j / 2048`, then `m ≤ 1/1024`. -/
lemma Start.room {m : ℝ} {j : ℕ} (a : m ≤ allotted j /2048) : m ≤ 1/1024 := by
  linarith only [a,allotted_le j]

/-- A stage of the symmetric construction over the threshold `s`: an exact material solution `(θ,
X)` on `[0,T]` over a label space `P`, together with everything needed to insert the next wave.

The label space is the physical plane with two angles for each wave inserted so far. The map `ι`
embeds the physical plane, `Γ` is the set of periods, and `π` projects a label to its physical
point, with `π ∘ ι` the identity. The solution is invariant under lifts of both reflections `R(x, y)
= (x, -y)` and `S(x, y) = (-x, y)`, and its temperature vanishes over the axis `x = 0`. The central
label of the cycle is `ι (1, 1)`; the record `station` is therefore stated for the solution
translated by this label. -/
structure State (s : Start) where
  /-- The scale data of the stage: the index `i`, the number of angles `d` and the shear cycle
  `c`. -/
  slot : Slot
  /-- The index of the stage is at least the threshold of `s`. -/
  ok : s.least ≤ slot.i
  /-- The label space: the physical plane together with the angles of the waves inserted so far. -/
  P : Type
  /-- The normed group structure of the label space. -/
  [group : NormedAddCommGroup P]
  /-- The real normed space structure of the label space. -/
  [space : NormedSpace ℝ P]
  /-- The embedding of the physical plane in the label space. -/
  ι : Hom Plane P
  /-- The set of periods in the label space. -/
  Γ : Set P
  /-- The cutoff geometry for `slot.d` angles: the neighbourhoods of the periods are closed, have
  bounded footprints in the plane, and carry periodic time-independent cutoffs with Gevrey
  bounds. -/
  canvas : Canvas ι Γ slot.d
  /-- The embedding has operator norm at most `allowance slot.i`. -/
  embed : ‖ι‖ ≤ Scales.allowance slot.i
  /-- The time up to which the solution of the stage is defined. -/
  T : ℝ
  /-- The existence time is positive. -/
  ht : 0<T
  /-- The temperature, a scalar field on `P × [0,T]`. -/
  θ : Field P T
  /-- The displacement of the flow map from the identity together with its first two time
  derivatives, as plane vector fields on `P × [0,T]`. -/
  X : Body P T
  /-- The projection of the label space to the physical plane, which forgets all angles. -/
  π : Hom P Plane
  /-- The bound used in `hist` for the coefficients at labels far from the core. -/
  m : ℝ
  /-- The origin of the label space is a period. -/
  origin : (0:P) ∈ Γ
  /-- The information on labels far from the core (`History`): `π` is a left inverse of `ι` of norm
  at most `1` that vanishes on `Γ`; where `‖π p‖ ≥ 2` the deformation gradient is within `m` of the
  identity, its first time derivative and the gradient of the net acceleration are at most `m`, and
  the latter equals the second time derivative of the deformation gradient; and the initial curl of
  the velocity vanishes where `‖π p‖ > 4`. -/
  hist : CompactRepair.History ι Γ π ht m θ X
  /-- The bound `m` is at most `allotted slot.i / 2048`, which is less than `1/2048`. -/
  funded : m ≤ allotted slot.i / 2048
  /-- The largest number of insertions whose second angle the cutoff of the next wave may ignore. It
  is `1` for the first stage and `z.k + 1` for the child of an insertion `z`. -/
  ceiling : ℕ
  /-- The projections `erase k` of the label space that set inactive angles to zero. -/
  deck : Slots ι Γ π
  /-- The lifts of the two reflections `R` and `S` to the label space. They are commuting
  involutions that preserve the periods. -/
  groupAct : Actions ι Γ π
  /-- The solution is invariant under both lifted reflections, with the temperature odd under `R`
  and even under `S`, and the temperature vanishes at labels over the axis `x = 0`. -/
  reflects : Reflections groupAct θ X
  /-- The pair `(θ, X)` is a `Material` solution with mesh exponent `slot.d`, Gevrey radius
  `previous slot.i` and size `scale 13 slot.i`. -/
  mat : Material ι Γ ht slot.d (previous slot.i) (Scales.scale 13 slot.i) θ X
  /-- The quantitative record `Station` for the solution translated by `ι (1, 1)`, so that its
  central label is the core. The cycle `slot.c` ends no later than `T`; at the core the solution is
  `Dominant` for this cycle; at time `0`, four times the norm of the velocity gradient is at most
  `allotted slot.i` at every label; the pressure matrix satisfies `Lower (allotted slot.i)` at all
  labels and times; and there the deformation gradient is at most `scale 12 slot.i` and the velocity
  gradient, pressure matrix and physical temperature gradient are at most `motionBound slot.i`. -/
  station : Station ι Γ ht slot.d (previous slot.i) (Scales.scale 13 slot.i)
    (offset (ι core) θ) (on3 (slide (ι core)) X) slot.c
    (allotted slot.i) (allotted slot.i) (Scales.scale 12 slot.i) (motionBound slot.i)
  /-- The temperature vanishes at the labels `ι x` of the embedded physical plane with `‖x‖ > 2`, in
  the maximum norm. -/
  compact : ∀ x : Plane, 2<‖x‖ → θ (ι x) = 0

attribute [instance] State.group State.space

namespace State

variable {s : Start} (a : State s)

/-- The index of the stage, which fixes all its scales. -/
abbrev i := a.slot.i

/-- The number of angles of the stage. It is at most twice the index. -/
abbrev d := a.slot.d

/-- The shear cycle of the stage, with starting time `c.t`, speed `c.g`, temperature scale `c.G =
c.g²` and inclination `c.δ`. -/
abbrev c := a.slot.c

/-- The end `c.stop` of the shear cycle of the stage. -/
abbrev endTime := a.c.stop

/-- The end time of the cycle is positive. -/
abbrev pos : 0<a.endTime := a.c.positive

/-- The solution of the stage is defined up to the end of its cycle: `a.endTime ≤ a.T`. -/
abbrev valid : a.endTime ≤ a.T := a.station.valid

/-- The temperature of the stage restricted to the time interval `[0, a.endTime]`, in the original
labels. -/
def temp0 := Fiber.cut a.valid a.θ

/-- The displacement triple of the stage restricted to the time interval `[0, a.endTime]`, in the
original labels. -/
def path0 := cutB a.valid a.X

/-- The restricted temperature `a.temp0` translated by `ι (1, 1)`, so that the label `0` corresponds
to the core. -/
def temp := offset (a.ι core) a.temp0

/-- The restricted displacement triple `a.path0` translated by `ι (1, 1)`, so that the label `0`
corresponds to the core. -/
def path := on3 (slide (a.ι core)) a.path0

/-- The covector `n` of the next wave: the first row of the deformation gradient at the core at the
starting time `a.c.t` of the cycle. The covector transported from `n` equals `(1, 0)` at that time
when the deformation gradient there has determinant one. -/
def dir := a.c.direction (track a.pos a.ι a.temp a.path)

/-- The coefficient `-∇θ · n^⊥` of the incident wave equations for the direction `n = a.dir`, at
time `0`, as a function of the label measured from the core. -/
def pitch := inclination a.pos (grad a.ι a.temp) a.dir

/-- The size bound `rayPrice a.endTime (reserve a.i)` of the rays of the next beam, where `reserve i
= 8 (scale 13 i)²`. -/
def cost := rayPrice a.endTime (reserve a.i)

/-- The number `allotted a.i = 1 - 2^(-i)`, with `i = a.i`, used both for the bound of the initial
velocity gradient and for the lower bound of the pressure matrix. -/
def amplitude := allotted a.i

/-- The wavelength `wavelength (6/5) a.i` of the next wave, the same for both new angles. -/
def wave := wavelength (6/5) a.i

/-- The width `width (previous a.i) a.i` of the neighbourhood of the periods from which the cutoff
set of the next wave is built. -/
def size := width (previous a.i) a.i

/-- The Gevrey radius `a.size / 16` used in the next insertion. -/
def radius := site (previous a.i) a.i

/-- For each `k`, the set of labels whose image under `erase k` lies within distance `a.size` of a
period. It is a cutoff set for the next wave, in labels measured from the core. -/
def disk := a.deck.disk a.size

/-- The embedding of the physical plane in the label space with two new angles: `y ↦ ((ι y, n · y /
μ), (R n) · y / μ)`, with `n = a.dir`, `R n = (n₁, -n₂)` and `μ = a.wave`. -/
def extension := Mirror.pairDeck a.ι a.dir a.wave

/-- The speed `scale 9 (a.i+1)` prescribed for the next cycle. -/
def speed := Scales.scale 9 (a.i+1)

/-- The type of beams for the next wave over the restricted stage: families of rays, one for each
label, on `[0, a.endTime]`, with both constants equal to `a.amplitude`, size bound `a.cost` and
coefficient `a.pitch`. -/
abbrev Source := Beam a.pos a.amplitude a.amplitude a.cost a.pitch

/-- The slot of the stage satisfies the numerical requirements `Slot.Plan`. -/
lemma plan : a.slot.Plan := s.ready _ a.ok

/-- For every `k` the cutoff set `a.disk k` satisfies `NearCore`: its physical projection lies in
the closed square of half-width `1/4` about the origin. -/
lemma patch (k : ℕ) : NearCore a.π (a.disk k) :=
  fun p h => (a.deck.location a.hist.anchor k p h).trans a.plan.step.suit.short

/-- The restricted stage, translated to the core, is `Active` for its cycle: it is a `Material`
solution with `a.d` angles, radius `previous a.i` and size `scale 13 a.i`, it satisfies the
admission bounds with both constants `a.amplitude`, its final time is the end of the cycle, and at
the label `0` it is dominated by the model shear. -/
lemma active : Active a.ι a.Γ a.pos a.d (previous a.i) (Scales.scale 13 a.i)
    a.temp a.path a.c a.amplitude a.amplitude := a.station.active a.plan.active

/-- At every label and every time in `[0, a.endTime]`, the restricted translated stage has
deformation gradient at most `scale 12 a.i` and velocity gradient, pressure matrix and physical
temperature gradient at most `motionBound a.i`. -/
lemma real (p : a.P) (t : Time a.endTime) :
    (atPath a.ι a.temp a.path p t).RealSize (Scales.scale 12 a.i) (motionBound a.i) :=
  (a.station.cut le_rfl a.valid).real p t

/-- The stage on its whole time interval `[0, a.T]`, translated to the core, is `Dominant` for the
cycle `a.c`: throughout the cycle its velocity gradient and temperature gradient at the core stay
close to those of the model shear. -/
lemma drive : Dominant a.c
    (track a.ht a.ι (offset (a.ι core) a.θ) (on3 (slide (a.ι core)) a.X)) := a.station.drive

/-- The speed of the cycle is at least one. -/
lemma unit : 1≤a.c.g := (scale_ge 9 a.i).trans a.slot.speed.ge

/-- The size `scale 13 a.i` of the stage is at most `reserve a.i`. -/
lemma funds : Scales.scale 13 a.i ≤ reserve a.i := by
  unfold reserve
  nlinarith [scale_ge 13 a.i]

/-- The width `a.size` is positive. -/
lemma width_pos : 0 < a.size := Scales.width_pos _ (previous_pos _)

/-- The radius `a.radius` is positive. -/
lemma radius_pos : 0 < a.radius := site_pos _ (previous_pos _)

/-- The radius `a.radius` is at most the Gevrey radius `previous a.i` of the stage. -/
lemma radius_le : a.radius ≤ previous a.i := site_le _ (previous_pos _)

/-- The restricted translated stage remains `Active`, with the same other constants, when its Gevrey
radius `previous a.i` is replaced by the smaller radius `a.radius`. -/
lemma smaller : Active a.ι a.Γ a.pos a.d a.radius (Scales.scale 13 a.i)
    a.temp a.path a.c a.amplitude a.amplitude :=
  ⟨a.active.material.shrink a.radius_pos a.radius_le,a.active.admission,rfl,
    a.active.drive,a.active.budget⟩

/-- The restricted stage in the original labels is a `Material` solution with `a.d` angles, radius
`a.radius` and size `scale 13 a.i`. -/
lemma original : Material a.ι a.Γ a.pos a.d a.radius (Scales.scale 13 a.i)
    a.temp0 a.path0 :=
  (a.mat.cut a.pos a.valid).shrink a.radius_pos a.radius_le

/-- The information `History` on labels far from the core, with the same constant `a.m`, holds for
the stage restricted to `[0, a.endTime]`. -/
lemma old : History a.ι a.Γ a.π a.pos a.m a.temp0 a.path0 :=
  a.hist.shorten a.mat.energy.nice a.mat.heat.smooth a.pos a.valid

/-- The stage restricted to `[0, a.endTime]` is invariant under both reflections, and its
temperature vanishes over the axis `x = 0`. -/
lemma sym : Reflections a.groupAct a.temp0 a.path0 := a.reflects.shorten a.valid

/-- The slot of the stage satisfies the numerical requirements `Slot.Reserve` of the fourfold
insertion. -/
lemma reserves : a.slot.Reserve := s.budget a.slot a.ok

end State

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Scales

variable {s : Start} {a : State s}

/-- The data of one insertion step over the stage `a`, restricted to `[0, a.endTime]`: the beam and
its return, which defines the next cycle `j`; the number `k` of erased insertions, the cutoff and
the profiles of the localized wave, all in labels measured from the core; and the Newton correction
`Z` of the fourfold trial, in the original labels with two new angles. `Insertion.child` assembles
these data into the next stage. -/
structure Insertion (a : State s) where
  /-- The beam of the incident wave: for each label a transported covector together with the
  amplitudes of the incident oscillation. -/
  beam : a.Source
  /-- The next shear cycle. Its starting time is the return time of the beam at the core. -/
  j : Cycle
  /-- The amplitude of the wave. It is positive by `entry`. -/
  e : ℝ
  /-- The next cycle has the prescribed speed `scale 9 (a.i+1)`. -/
  hi : j.g=a.speed
  /-- The beam follows the translated stage in the direction `a.dir`: its covectors, their time
  derivatives and its coefficient are those determined by the deformation tensor and the temperature
  gradient of the stage. -/
  res : Resonance beam (frames a.ι a.path) (grad a.ι a.temp) a.dir
  /-- The Gevrey bounds for the beam with radius `reach (previous a.i) a.i` and constants `arc
  (reserve a.i)` and `reach (previous a.i) a.i / previous a.i · arc (reserve a.i)`. -/
  control : beam.Control (reach (previous a.i) a.i) (arc (reserve a.i))
    (reach (previous a.i) a.i / previous a.i * arc (reserve a.i))
  /-- The return of the ray at the core (`Reentry`). At the time `j.t` the first amplitude vanishes,
  the unit covector is `-(j.δ, j.L)`, and `e` times the gain equals `j.G`. The record also bounds
  `e` times the gain up to the end of the old cycle and gives the sign of the pressure coefficient
  after the early time `a.c.early`. -/
  entry : Reentry a.c j (track a.pos a.ι a.temp a.path) beam.path e
  /-- The separation of the two cycles: the new inclination lies between `2/5` and `3/5` of the old
  one, the new cycle starts strictly between the early time of the old cycle and its clock time
  `21/10`, and `100 · a.c.g ≤ j.δ^16 · j.g`. -/
  space : Spaced a.c j
  /-- The number of erased insertions: the cutoff of the wave does not depend on the angles set to
  zero by `erase k`. -/
  k : ℕ
  /-- The number `k` is at most the ceiling of the stage. -/
  bound : k ≤ a.ceiling
  /-- The number `k` is the largest possible: every `j' ≤ a.ceiling` for which the conditions `Zone`
  hold on `a.disk j'` with tolerance `quota a.i` satisfies `j' ≤ k`. -/
  maximal : ∀ j' ≤ a.ceiling, Zone beam (frames a.ι a.path) (grad a.ι a.temp) a.dir e
    (quota a.i) (a.disk j') → j' ≤ k
  /-- The cutoff of the wave in the labels, a mask for the set `a.disk k`. -/
  f : Field a.P a.endTime
  /-- The profile of the wave in its angle. -/
  ψ : Field (a.P × ℝ) a.endTime
  /-- The primitive of the profile `ψ` in its angle. -/
  Ψ : Field (a.P × ℝ) a.endTime
  /-- The cutoff is invariant under `erase k`. -/
  frozen : ∀ p, f (a.deck.erase k p) = f p
  /-- The profile is the explicit function `prim (pulse a.size)`, the mean-zero primitive of the
  normalized periodic bump of width `a.size`. -/
  profile : ψ = prim (Bump.pulse a.size)
  /-- The primitive `Ψ` is the mean-zero primitive `prim ψ`. -/
  primitive : Ψ = prim ψ
  /-- The localized wave is ready for insertion (`Sprout`) over the translated stage, with cutoff
  set `a.disk k`, radius `a.radius`, size `scale 14 a.i`, bound `scale 9 a.i` for the cutoff and the
  profiles, `a.d` angles, tolerance `quota a.i` for the pressure coefficient and the bound `dip
  (previous a.i) a.i` for the negative part of the slope. -/
  sh : Sprout beam a.ι a.Γ a.temp a.path a.dir entry.pos f ψ Ψ (a.disk k) a.radius
    (Scales.scale 14 a.i) (Scales.scale 9 a.i) a.d (quota a.i) (dip (previous a.i) a.i)
  /-- The Newton correction of the displacement triple, on the label space with two new angles and
  the time interval `[0, a.endTime]`. -/
  Z : Body ((a.P × ℝ) × ℝ) a.endTime
  /-- The insertion has been carried out (`Result`): the fourfold trial at the core plus `Z` is an
  exact solution, invariant under the extended reflections, obtained by the mixed Newton scheme at
  radius `a.radius/2` with constant `4 · scale 17 a.i`, derivative scale `outgoing (6/5) a.i`, four
  times the defect of one packet, rate `tolerance a.i` and `a.d + 2` angles. -/
  result : Result (a.groupAct.extend a.dir a.wave) a.m (a.radius/2)
    (2*(2*Scales.scale 17 a.i)) (outgoing (6/5) a.i)
    (fourCost (Signal.load a.radius (incoming (6/5) a.i) (Scales.scale 15 a.i) a.wave))
    (tolerance a.i) (a.d+2) a.pos (jointTrial a.groupAct a.dir a.wave a.temp0 a.path0
      (sound beam a.ι a.temp a.path a.dir entry.pos f ψ Ψ)) Z

/-- Every stage admits an insertion step. The proof launches the beam at the core and finds its
return (`Active.launch`), builds the localized wave with the largest admissible number of erased
insertions (`Canvas.select`), and applies `insertAtOn`. All numerical hypotheses come from the
threshold `s`. -/
theorem State.extend (a : State s) : Nonempty (Insertion a) := by
  have i := a.plan
  have z := i.step
  have k := previous_pos a.i
  have h := reach_pos a.i k
  have j := reach_le a.i k
  obtain ⟨d,b,e,w,u,_,v,y,l⟩ := a.active.launch a.funds le_rfl h j z.start a.unit i.gap
  have m := (a.active.material.shrink h j).mono a.funds
  have p : 12*b.G = Slot.newG a.i := by rw [Cycle.G,l];rfl
  have n : 2*b.G/a.c.factor = a.slot.earlyG := by rw [Cycle.G,l];rfl
  have t := v.amplitude.trans (show a.cost * (2*b.G/a.c.factor) ≤ 1 by rw [n];exact i.incident)
  have q := v.gauge a.active.stop
  rw [p] at q
  have g := v.pressure a.active.stop w a.active.material (fun t => (a.real 0 t).speed)
    (quota_pos _).le (by rw [n];exact i.signed)
  obtain ⟨k₀,hk,f,sh,ff,best⟩ := a.canvas.select a.deck a.hist.anchor a.ceiling m w u
    (a.active.size.trans a.funds)
    a.active.lower (a.c.direction_ne _ a.active.atStart) z.suit v.pos t (q.trans z.gauge) g
  have b' := v.gain a.active.stop
  rw [p] at b'
  have fund := Start.spend a.ok a.funded i.next_bound
  have fl := sh.flight b' (fun r t => (a.real r t).speed) a.active.admission.pres
    (a.embed.trans (next_in a.i)) z.terms
  have mat := a.original
  obtain ⟨Z,r⟩ := insertAtOn (g:=a.groupAct) (θ:=a.temp0) (X:=a.path0) fl z.fit
    (soundSlope fl _) a.reserves.repeatedTests.budget a.sym a.old mat.exactPath
    ⟨_,mat.energy⟩ ⟨_,mat.heat⟩ mat.steady (a.patch k₀) a.slot.short
    (Start.gate a.ok (a.radius_le.trans (previous_le _))) (Start.room fund)
  exact ⟨⟨d,b,e,l,w,u,v,y,k₀,hk,best,f,_,_,ff,rfl,rfl,sh,Z,r⟩⟩

/-- An insertion step over the stage `a`, selected by classical choice from `State.extend`. -/
def State.add (a : State s) : Insertion a := Classical.choice a.extend

namespace Insertion

variable (z : Insertion a)

/-- The scale data of the next stage: index `a.i + 1`, `a.d + 2` angles and the cycle `z.j`. -/
def slot := a.slot.later 2 le_rfl z.j z.hi z.space

/-- The localized wave of the insertion, built over the translated stage from the beam, the
direction `a.dir`, the amplitude, the cutoff and the profiles. -/
def signal := sound z.beam a.ι a.temp a.path a.dir z.entry.pos z.f z.ψ z.Ψ

/-- The fourfold trial of the insertion: the wave `z.signal` at the core and its three reflected
images, over the restricted stage in the original labels. -/
def data := jointTrial a.groupAct a.dir a.wave a.temp0 a.path0 z.signal

/-- The temperature of the next stage: the temperature of the fourfold trial, which the Newton
correction does not change. -/
def heat := z.data.heat

/-- The displacement triple of the next stage: that of the fourfold trial plus the correction
`z.Z`. -/
def Q := z.data.path + z.Z

/-- The wave `z.signal` satisfies the hypotheses `Flight` of the insertion theorem over the
translated stage, with cutoff set `a.disk z.k`, radius `a.radius`, size `scale 15 a.i`, embedding
bound `incoming (6/5) a.i`, admissibility constant `scale 17 a.i` and `a.d` old angles. -/
lemma flight :
    z.signal.Flight a.ι a.Γ a.pos a.temp a.path a.dir (a.disk z.k)
      (gauges (z.beam.first z.entry.pos) 0)
      a.radius (Scales.scale 15 a.i) (incoming (6/5) a.i) (Scales.scale 17 a.i) a.d := by
  have b := z.entry.gain a.active.stop
  rw [show 12*z.j.G = Slot.newG a.i by rw [Cycle.G,z.hi];rfl] at b
  exact z.sh.flight b (fun r t => (a.real r t).speed) a.active.admission.pres
    (a.embed.trans (next_in a.i)) a.plan.step.terms

/-- The temperature of the next stage translated by the label of the core, so that the label `0`
corresponds to `(1, 1)`. -/
def localHeat := offset (a.extension core) z.heat

/-- The displacement triple of the next stage translated by the label of the core, so that the label
`0` corresponds to `(1, 1)`. -/
def localPath := on3 (slide (a.extension core)) z.Q

/-- Error of the principal update at the core. For every `t` in `[0, a.endTime]`, the velocity
gradient of the next stage at the core differs from that of the restricted stage plus the shear
`gust z.beam.path z.e t` of the wave by at most `tolerance a.i`. Likewise the physical temperature
gradient differs from the old one plus `liftHeat z.beam.path z.e t` by at most `tolerance a.i`. -/
lemma coast (t : ℝ) (h : t ∈ Icc 0 a.endTime) :
    let τ := track a.pos a.extension z.localHeat z.localPath
    let v := track a.pos a.ι a.temp a.path
    ‖(τ t).M-((v t).M+gust z.beam.path z.e t)‖ ≤ tolerance a.i ∧
      ‖(τ t).g-((v t).g+liftHeat z.beam.path z.e t)‖ ≤ tolerance a.i := by
  let u : Time a.endTime := ⟨t,h⟩
  have k := centralOn (g:=a.groupAct) (θ:=a.temp0) (X:=a.path0) z.sh z.flight a.plan.step.fit
    a.sym a.old.anchor (a.patch z.k) z.result u
  change ‖(track a.pos a.extension z.localHeat z.localPath u).M-
      ((track a.pos a.ι a.temp a.path u).M+gust z.beam.path z.e u)‖ ≤ _ ∧
    ‖(track a.pos a.extension z.localHeat z.localPath u).g-
      ((track a.pos a.ι a.temp a.path u).g+liftHeat z.beam.path z.e u)‖ ≤ _
  rw [track_eq,track_eq,z.beam.gust,z.beam.heat_eq,localHeat,localPath,centerRead,
    State.temp,State.path,centerRead]
  exact ⟨k.1.trans a.reserves.repeatedTests.impact,k.2.trans a.reserves.repeatedTests.impact⟩

end Insertion

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired
