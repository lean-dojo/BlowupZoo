/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Sym

/-!
# The sequence of stages: first stage, one insertion step, and the recursion

A *stage* (`State`) is an exact material solution `(θ, X)` of the Boussinesq equations on a label
space `P` (the physical plane together with the phases of the waves inserted so far), defined at
least until the end `s = τ + 3/(δρg)` of its shear cycle, and whose velocity gradient and
temperature gradient at the central label `0` are dominated on `[τ, s]` by the model shear
(`Dominant`). This module proves that a first stage exists, by inserting one wave into the fluid
at rest (`Start.seed`), and that every stage can be extended by one more wave whose return defines
the next, faster cycle (`State.extend`, `Insertion.child`). Classical choice and recursion then
give an infinite sequence of stages (`Start.run`). Its starting times `τ_n` increase to a limit
time `S_*` (`Start.expiry`) beyond which every stage is defined (`Start.spare`), and minus the
vertical temperature gradient at the central label at time `τ_j` is at least `G_j/2 - 2` in the
`j`-th and all later stages, with `G_j = g_j²` and `G_j/2 - 2 → ∞` (`Start.lower`,
`Start.peak_growth`).

Conventions: `level q a i = exp (a·((101+q)/100)^i)` and `scale q i = level q 1 i` (`Scales`);
all scales of a stage are functions of its index `i`. Norms of vectors and matrices are entrywise
maxima. At one label and time (`Scene`), `M` is the velocity gradient and `g` the temperature
gradient in physical coordinates, and `Q = C · adj F` is the matrix called minus the pressure
Hessian in `Scene.Q` (`F` the deformation gradient, `C` the label gradient of the net
acceleration); `Lower H Q` means `v · Q v ≥ -H |v|²` for all `v ∈ ℝ²`.

## Main definitions

* `Start`: a threshold index beyond which the numerical requirements `Slot.Plan` hold.
* `State`: a stage of the construction.
* `Insertion`: the data of one insertion step over a stage; `Insertion.child` is the next stage.
* `Start.run`: the sequence of stages; `Start.stamp`, `Start.stop`: its starting and end times;
  `Start.expiry`: the limit time `S_* = sup τ_n`.
* `State.central`: minus the vertical temperature gradient at the central label.

## Main results

* `Start.exists`, `Start.seed`, `State.extend`: a threshold, a first stage and an insertion step
  over every stage exist.
* `Start.rising`, `Start.falling`, `Start.limit`, `Start.after`, `Start.spare`: the order
  `τ_n < τ_{n+1} < S_* < s_{n+1} < s_n ≤ T_n` and the convergence `τ_n → S_*`.
* `Insertion.backward`, `Start.persistent`, `Start.lower`, `Start.peak_growth`: persistence of
  the peaks of the temperature gradient.

Companion: "From one return to infinitely many" (page 8) and "From estimates to an actual
sequence" (page 53).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales
/-- A threshold index for the whole construction: every `Slot` (an index `i`, a number of angles `d
≤ 2 i` and a shear cycle with speed `g = scale 9 i`, inclination `(2/5)^i ≤ δ ≤ (3/5)^i` and end
time at most `1/8`) whose index is at least `least` satisfies the finite list of numerical
requirements `Slot.Plan`. All stages of one sequence are built over one fixed `Start`. -/
structure Start where
  /-- The threshold index `i₀`. -/
  least : ℕ
  /-- Every slot of index at least `least` satisfies the requirements `Slot.Plan`. -/
  ready : ∀ x : Slot, least ≤ x.i → x.Plan

/-- A threshold index exists, without any hypothesis: by `Slot.ready` the requirements
`Slot.Plan` hold for all slots of sufficiently large index. -/
lemma Start.exists : Nonempty Start := by
  obtain ⟨k,m⟩ := Slot.ready
  exact ⟨⟨k,m⟩⟩

/-- A stage of the construction over the threshold `s`: an exact material solution `(θ, X)` up to
time `T` on a label space `P`, with the embedding `ι` of the physical plane, the set of periods
`Γ` and the scale data `slot`, together with the bounds needed to insert the next wave. The
solution is defined at least until the end `slot.c.stop` of its shear cycle, and at the central
label `0` it is dominated by the model shear of that cycle.

The label space `P` is a real normed space (instance fields `group`, `space`). The field `ι` is
the continuous linear embedding of the physical plane `ℝ²` in `P`; the physical plane through the
label `p` is `x ↦ p + ι x`. The field `Γ` is the set of periods in `P`, and the field `θ` is the
temperature, a scalar field on `P × [0,T]`. -/
structure State (s : Start) where
  /-- The scale data of the stage: the index `i`, the number of angles `d` and the shear cycle `c`
  (starting time `τ = c.t`, speed `g`, inclination `δ`, `L = √(1-δ²)`, `ρ = √L`). -/
  slot : Slot
  /-- The index of the stage is at least the threshold of `s`, so that `slot.Plan` holds. -/
  ok : s.least ≤ slot.i
  /-- The label space: the physical plane together with the phases (angles) of the waves inserted
  so far. -/
  P : Type
  /-- The normed group structure of the label space. -/
  [group : NormedAddCommGroup P]
  /-- The real normed space structure of the label space. -/
  [space : NormedSpace ℝ P]
  /-- The embedding of the physical plane in the label space. -/
  ι : Hom Plane P
  /-- The set of periods in the label space. -/
  Γ : Set P
  /-- The cutoff geometry `Canvas ι Γ slot.d`: `0 ∈ Γ`; the sets `patchSet Γ h` of labels within
  distance `h` of `Γ` are closed and, for `h ≤ 1/4`, satisfy the tiling bound `Tile` with constant
  `4`; and for `0 < h ≤ 1/4` they carry a time-independent `Γ`-periodic cutoff (`Mask`) with a
  Gevrey bound of radius `h/16` and a constant depending on the number `slot.d` of angles. -/
  canvas : Canvas ι Γ slot.d
  /-- The embedding has operator norm at most `allowance slot.i = level 19 (101/100) slot.i`. -/
  embed : ‖ι‖ ≤ allowance slot.i
  /-- The time up to which the solution of the stage is defined. -/
  T : ℝ
  /-- The existence time is positive. -/
  ht : 0<T
  /-- The temperature, a scalar field on `P × [0,T]`. -/
  θ : Field P T
  /-- The displacement of the flow map from the identity together with its first two time
  derivatives, as plane vector fields on `P × [0,T]`. -/
  X : Body P T
  /-- The parity normalization `Parity.Core`: `Γ` is closed under negation, `θ` and `X` are odd
  under the reflection `p ↦ -p` of the labels, `‖x‖ ≤ ‖ι x - g‖` for all `x ∈ ℝ²` and `g ∈ Γ`,
  and `θ (ι x) = 0` whenever `‖x‖ > 1`. -/
  core : Parity.Core ι Γ θ X
  /-- The quantitative record `Station` of the stage: `(θ, X)` is a `Material` solution (exact,
  with `slot.d` angles, Gevrey radius `previous slot.i` and size `scale 13 slot.i`); the cycle ends
  no later than `T`; the central label is `Dominant` for the cycle `slot.c`; at time `0`,
  `4‖M‖ ≤ allotted slot.i` at every label; the matrix `Q` satisfies the lower bound
  `Lower (allotted slot.i) Q` at all labels and times; and `‖F‖ ≤ scale 12 slot.i` and
  `‖M‖, ‖Q‖, ‖g‖ ≤ motionBound slot.i` at all labels and times, where `F` is the deformation
  gradient. -/
  station : Station ι Γ ht slot.d (previous slot.i) (Scales.scale 13 slot.i) θ X slot.c
    (allotted slot.i) (allotted slot.i) (Scales.scale 12 slot.i) (motionBound slot.i)

attribute [instance] State.group State.space

namespace State
variable {s : Start} (a : State s)
/-- The index `i` of the stage, which fixes all its scales. -/
abbrev i := a.slot.i
/-- The number of angles (phases) of the stage; it is at most twice the index. -/
abbrev d := a.slot.d
/-- The shear cycle of the stage: starting time `τ = c.t`, speed `g` (with `G = g²`),
inclination `δ` and `ν = (δ, L)`. -/
abbrev c := a.slot.c
/-- The end `s = τ + 3/(δρg)` of the shear cycle of the stage (`Cycle.stop`). -/
abbrev endTime := a.c.stop
/-- The end time of the cycle is positive. -/
abbrev pos : 0<a.endTime := a.c.positive
/-- The solution of the stage is defined up to the end of its cycle: `a.endTime ≤ a.T`. -/
abbrev valid : a.endTime ≤ a.T := a.station.valid
/-- The temperature of the stage restricted to the time interval `[0, a.endTime]`. -/
def temp := cut a.valid a.θ
/-- The displacement of the stage, with its two time derivatives, restricted to the time interval
`[0, a.endTime]`. -/
def path := cutB a.valid a.X
/-- The direction `n ∈ ℝ²` of the next wave (`Cycle.direction`): the first row of the deformation
gradient `F` of the restricted stage at the central label `0` at the starting time `τ = a.c.t` of
the cycle. When `det F = 1` there, the covector `cof(F)ᵀ n` transported from `n` equals `(1,0)` at
time `τ`. -/
def dir := a.c.direction (track a.pos a.ι a.temp a.path)
/-- The coefficient `β = -∇θ · n^⊥` of the incident wave equations for the direction `n = a.dir`,
evaluated at time `0` as a function of the label, where `∇θ = grad a.ι a.temp`. -/
def pitch := inclination a.pos (grad a.ι a.temp) a.dir
/-- The constant `rayPrice a.endTime (reserve a.i)`, with `reserve i = 8·(scale 13 i)²`; it is
the size bound `l` of the rays of the next beam (`a.Source`). -/
def cost := rayPrice a.endTime (reserve a.i)
/-- The number `allotted a.i = 1 - 2^{-i}`, used for both constants `M` (initial velocity
gradient) and `H` (lower bound of the pressure matrix) of the stage and of its beam. -/
def amplitude := allotted a.i
/-- The wavelength `μ = wavelength (6/5) a.i = exp (-(6/5)·(6/5)^i)` of the next wave. -/
def wave := wavelength (6/5) a.i
/-- The width `width (previous a.i) a.i = previous a.i · (shrink a.i)²` of the neighbourhood of
the periods that supports the cutoff of the next wave, where `previous i = level 18 (-1) i` and
`shrink i = level 16 (-1) i`. -/
def size := width (previous a.i) a.i
/-- The Gevrey radius `a.size / 16` used in the next insertion step (`site`). -/
def radius := site (previous a.i) a.i
/-- The set of labels within distance `a.size` of some period in `a.Γ`. -/
def disk := patchSet a.Γ a.size
/-- The embedding of the physical plane in `P × ℝ` after adding the new angle:
`y ↦ (ι y, (n · y)/μ)` with `n = a.dir` and `μ = a.wave` (`tower`). -/
def extension := tower a.ι a.dir a.wave
/-- The speed `g' = scale 9 (a.i+1)` prescribed for the next cycle. -/
def speed := Scales.scale 9 (a.i+1)
/-- The type of beams for the next wave over the stage restricted to `[0, a.endTime]`: a family
of rays (transported covectors with their incident amplitudes), one for each label, with constants
`M = H = a.amplitude`, size bound `a.cost` and coefficient `β = a.pitch`. -/
abbrev Source := Beam a.pos a.amplitude a.amplitude a.cost a.pitch

/-- The numerical requirements `Slot.Plan` hold for the slot of the stage, because its index is
at least the threshold of `s`. -/
lemma plan : a.slot.Plan := s.ready _ a.ok
/-- The stage restricted to `[0, a.endTime]` is `Active` for its cycle: it is a `Material`
solution with `a.d` angles, radius `previous a.i` and size `scale 13 a.i`; it satisfies the
`Admission` bounds with `M = H = allotted a.i`; its final time is exactly the end of the cycle;
the central label is `Dominant`; and `M + H·a.endTime ≤ δ·g`. -/
lemma active : Active a.ι a.Γ a.pos a.d (previous a.i) (Scales.scale 13 a.i)
    a.temp a.path a.c a.amplitude a.amplitude := a.station.active a.plan.active
/-- At every label `p` and time `t ∈ [0, a.endTime]` the restricted stage satisfies
`‖F‖ ≤ scale 12 a.i` and `‖M‖, ‖Q‖, ‖g‖ ≤ motionBound a.i = level 12 3 a.i`. -/
lemma real (p : a.P) (t : Time a.endTime) :
    (atPath a.ι a.temp a.path p t).RealSize (Scales.scale 12 a.i) (motionBound a.i) :=
  (a.station.cut le_rfl a.valid).real p t
/-- Dominance of the (unrestricted) stage at the central label `0`: for `ξ ∈ [0,3]`, at the time
`τ + ξ/(δρg)`, the velocity gradient `M` satisfies `‖M - g·S(ξ)‖ ≤ δ^10·g` and the temperature
gradient `b` satisfies `‖b + G·ν‖ ≤ δ^10·G`, where `τ`, `g`, `δ`, `ρ` are those of the cycle
`a.c`, `S = Cycle.target`, `G = g²` and `ν = (δ, L)`. -/
lemma drive : Dominant a.c (track a.ht a.ι a.θ a.X) := a.station.drive
/-- The speed of the cycle of a stage is at least one: `1 ≤ g`. -/
lemma unit : 1≤a.c.g := (scale_ge 9 a.i).trans a.slot.speed.ge
/-- The size `scale 13 a.i` of the stage is at most `reserve a.i = 8·(scale 13 a.i)²`. -/
lemma funds : Scales.scale 13 a.i ≤ reserve a.i := by
  unfold reserve
  nlinarith [scale_ge 13 a.i]
/-- The width `a.size` is positive. -/
lemma width_pos : 0 < a.size := Scales.width_pos _ (previous_pos _)
/-- The radius `a.radius` is positive. -/
lemma radius_pos : 0 < a.radius := site_pos _ (previous_pos _)
/-- The radius `a.radius` is at most the Gevrey radius `previous a.i` of the stage. -/
lemma radius_le : a.radius ≤ previous a.i := site_le _ (previous_pos _)

/-- The restricted stage remains `Active`, with the same other constants as in `State.active`,
when the Gevrey radius `previous a.i` is replaced by the smaller radius `a.radius`. -/
lemma smaller : Active a.ι a.Γ a.pos a.d a.radius (Scales.scale 13 a.i)
    a.temp a.path a.c a.amplitude a.amplitude :=
  ⟨a.active.material.shrink a.radius_pos a.radius_le,a.active.admission,rfl,
    a.active.drive,a.active.budget⟩

end State

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales
variable {s : Start} {a : State s}

/-- The data of one insertion step over the stage `a` restricted to `[0, a.endTime]`: the
incident beam and its return, which defines the next cycle `j`; the cutoff and the profiles of
the localized wave; and the exact solution `Q` on `P × ℝ` produced by the insertion theorem, with
its parity normalization. `Insertion.child` assembles these data into the next stage.

The fields `ψ` and `Ψ` are the two profiles of the wave in the new angle, scalar fields on
`(P × ℝ) × [0, a.endTime]`: they are the arguments `u` and `v` of `Sprout` and `sound`, which
call `u` the profile and `v` its primitive. The derivative of `ψ` in the new angle is the slope
controlled in `sh`. -/
structure Insertion (a : State s) where
  /-- The beam of the incident wave: for each label a transported covector `k` together with the
  amplitudes of the incident oscillation. -/
  beam : a.Source
  /-- The next shear cycle; its starting time `j.t` is the return time of the beam. -/
  j : Cycle
  /-- The amplitude `η` of the wave; it is positive by `entry.pos`. -/
  e : ℝ
  /-- The next cycle has the prescribed speed `a.speed = scale 9 (a.i+1)`. -/
  hi : j.g=a.speed
  /-- The beam follows the restricted stage in the direction `a.dir` (`Resonance`): its covectors,
  their time derivatives and its coefficient are those determined by the deformation tensor
  `frames a.ι a.path` and the temperature gradient `grad a.ι a.temp`. -/
  res : Resonance beam (frames a.ι a.path) (grad a.ι a.temp) a.dir
  /-- The Gevrey bounds `Beam.Control` for the beam with radius `reach (previous a.i) a.i` and
  constants `arc (reserve a.i)` and
  `reach (previous a.i) a.i / previous a.i * arc (reserve a.i)`. -/
  control : beam.Control (reach (previous a.i) a.i) (arc (reserve a.i))
    (reach (previous a.i) a.i / previous a.i * arc (reserve a.i))
  /-- The return of the central ray (`Reentry`), with `τ`, `g`, `δ` those of `a.c`: `0 < e`, and at
  the time `j.t`, which lies strictly between `τ + 1/g` and `τ + 2.1/(δρg)`, the amplitude `A`
  vanishes, the unit covector is `-(j.δ, j.L)` with `2δ/5 ≤ j.δ ≤ 3δ/5`, the length `|k|` of the
  covector satisfies `1 ≤ δ|k| ≤ 12`, and `e` times the gain equals `j.G`. Moreover `e` times the
  gain is at most `2·j.G/a.c.factor` on `[0, τ + 1/g]` and at most `12·j.G` on `[0, a.endTime]`,
  and the pressure quantity `coefficient` is nonpositive on `[τ + 1/g, a.endTime]`. -/
  entry : Reentry a.c j (track a.pos a.ι a.temp a.path) beam.path e
  /-- The separation `Spaced a.c j` of the two cycles: `1 ≤ g`, `2δ/5 ≤ j.δ ≤ 3δ/5`,
  `τ + 1/g < j.t < τ + 2.1/(δρg)` and `100·g ≤ j.δ^16·j.g`. -/
  space : Spaced a.c j
  /-- The cutoff of the wave in the labels, a mask for the set `a.disk`. -/
  f : Field a.P a.endTime
  /-- The profile of the wave in the new angle; `sh` controls its slope. -/
  ψ : Field (a.P × ℝ) a.endTime
  /-- The primitive of the profile `ψ` in the new angle. -/
  Ψ : Field (a.P × ℝ) a.endTime
  /-- The localized wave is ready for insertion (`Sprout`) over the restricted stage: with cutoff
  set `a.disk`, radius `a.radius`, size `scale 14 a.i`, bound `scale 9 a.i` for the cutoff and the
  profiles, `a.d` angles, tolerance `quota a.i = 2^{-(i+5)}` for the pressure coefficient and the
  bound `dip (previous a.i) a.i` on the negative part of the slope of `ψ`. -/
  sh : Sprout beam a.ι a.Γ a.temp a.path a.dir entry.pos f ψ Ψ a.disk a.radius
    (Scales.scale 14 a.i) (Scales.scale 9 a.i) a.d (quota a.i) (dip (previous a.i) a.i)
  /-- The displacement, with its two time derivatives, of the new exact solution on the label space
  `P × ℝ` and the time interval `[0, a.endTime]`. -/
  Q : Body (a.P × ℝ) a.endTime
  /-- The insertion has been carried out (`Sprout.StepMade`) with wavelength `a.wave`: `Q` is an
  exact solution for the embedding `a.extension`, the periods `nextPeriods a.Γ` and the new
  temperature, and its error `impact` is at most `tolerance a.i = level 19 (-1/10) a.i`. The other
  constants are `scale 15 a.i`, `incoming (6/5) a.i`, `scale 17 a.i` and `outgoing (6/5) a.i`. -/
  go : sh.StepMade (Scales.scale 15 a.i) (incoming (6/5) a.i) (Scales.scale 17 a.i) a.wave
    (outgoing (6/5) a.i) (tolerance a.i) (tolerance a.i) Q
  /-- The new solution satisfies the parity normalization `Parity.Core` for the embedding
  `a.extension` and the periods `nextPeriods a.Γ = a.Γ × ℤ`. -/
  core : Parity.Core a.extension (nextPeriods a.Γ)
    ((sound beam a.ι a.temp a.path a.dir entry.pos f ψ Ψ).temp a.temp a.wave) Q

/-- Every stage admits an insertion step: for each `a : State s` there is an `Insertion a`. The
proof restricts the stage to `[0, a.endTime]`, launches the beam and finds its return
(`Active.launch`), builds the localized wave (`Canvas.sprout`), applies the insertion theorem
(`Sprout.advance`) and propagates the parity normalization; all numerical hypotheses are taken
from `a.plan`. Companion: "From estimates to an actual sequence". -/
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
  obtain ⟨f,ψ,Ψ,sh⟩ := a.canvas.sprout m w u (a.active.size.trans a.funds)
    a.active.lower (a.c.direction_ne _ a.active.atStart) z.suit v.pos t (q.trans z.gauge) g
  have b' := v.gain a.active.stop
  rw [p] at b'
  have small := a.core.cut_time a.valid
  have sym := Parity.sym_sprout (Parity.patch a.core.periods _) sh
  obtain ⟨Q,go⟩ := sym.advance b' (fun r t => (a.real r t).speed) a.active.admission.pres
    (a.embed.trans (next_in a.i)) z.terms z.fit z.impact
  have mark := small.more z.suit.short go (Parity.avg_even f) (Parity.diff_odd ψ)
    (Parity.avg_even Ψ)
  exact ⟨⟨d,b,e,l,w,u,v,y,_,_,_,sym,Q,go,mark⟩⟩

/-- An insertion step over the stage `a`, selected by classical choice from `State.extend`. -/
def State.add (a : State s) : Insertion a := Classical.choice a.extend

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales
variable {s : Start} {a : State s}

namespace Insertion
variable (z : Insertion a)
/-- The scale data of the next stage: index `a.i + 1`, `a.d + 1` angles and the cycle `z.j`
(`Slot.later`). -/
def slot := a.slot.later 1 one_le_two z.j z.hi z.space
/-- The localized wave of the insertion (`sound`), built over the restricted stage from the beam,
the direction `a.dir`, the amplitude `z.e`, the cutoff `z.f` and the profiles `z.ψ`, `z.Ψ`. -/
def signal := sound z.beam a.ι a.temp a.path a.dir z.entry.pos z.f z.ψ z.Ψ
/-- The temperature of the next stage on `P × ℝ`: the old restricted temperature, constant in the
new angle, plus `a.wave` times the temperature profile of the wave `z.signal`. -/
def heat := z.signal.temp a.temp a.wave

/-- The new solution `(z.heat, z.Q)` on `[0, a.endTime]` satisfies the record `Station` at the
next index: for the embedding `a.extension`, the periods `nextPeriods a.Γ` and the cycle `z.j`,
with `a.d + 1` angles, radius `previous (a.i+1)`, size `scale 13 (a.i+1)`, constants
`M = H = allotted (a.i+1)` and bounds `scale 12 (a.i+1)`, `motionBound (a.i+1)`. -/
lemma station :
    Station a.extension (nextPeriods a.Γ) a.pos (a.d+1) (previous (a.i+1))
      (Scales.scale 13 (a.i+1)) z.heat z.Q z.j (allotted (a.i+1)) (allotted (a.i+1))
      (Scales.scale 12 (a.i+1)) (motionBound (a.i+1)) := by
  have q := a.plan.next_bound
  exact z.go.station a.smaller a.real rfl z.entry z.space
    (by unfold State.amplitude;linarith only [q,quota_pos a.i]) q (a.plan.next_fit _ z.hi)

/-- The next stage produced by the insertion `z`: label space `P × ℝ`, embedding `a.extension`,
periods `a.Γ × ℤ`, temperature `z.heat` and displacement `z.Q`, defined up to the old end time
`a.endTime`, with index `a.i + 1`, `a.d + 1` angles and cycle `z.j`. -/
def child : State s where
  slot := z.slot
  ok := a.ok.trans (Nat.le_succ _)
  P := a.P × ℝ
  ι := a.extension
  Γ := nextPeriods a.Γ
  canvas := a.canvas.extend _ _
  embed := (z.go.flight.bound z.go.fit).trans (next_out a.i)
  T := a.endTime
  ht := a.pos
  θ := z.heat
  X := z.Q
  core := z.core
  station := z.station

/-- At the central label `0` and every time `t ∈ [0, a.endTime]`, the physical temperature
gradient of the next stage differs from the old one plus the principal change
`z.beam.gradient z.e t` of the wave (`e` times the temperature amplitude times the covector, at
label `0`) by at most `tolerance a.i`, in the maximum norm of `ℝ²`. -/
lemma change (t : Time a.endTime) :
    ‖(atPath z.child.ι z.child.θ z.child.X 0 t).g-
      ((atPath a.ι a.temp a.path 0 t).g+z.beam.gradient z.e t)‖ ≤ tolerance a.i :=
  (z.go.central t).2

end Insertion

/-- A first stage exists over every threshold `s`. It is obtained by inserting one wave, with
direction `-ν` and wavelength `wavelength 1 i`, into the fluid at rest on the plane (zero
temperature and displacement, identity embedding), for a slot of index `i ≥ s.least + 1` whose
cycle starts at time `0`. The resulting stage has label space `ℝ² × ℝ`, periods `{0} × ℤ`, one
angle, and existence time equal to the end of its cycle. -/
theorem Start.seed (s : Start) : Nonempty (State s) := by
  obtain ⟨x,u,_,t⟩ := Slot.seed (s.least+1)
  have a := s.ready x (Nat.le_of_succ_le u)
  have z := a.first
  have k := reach_pos x.i zero_lt_one
  have l := reach_le x.i zero_lt_one
  obtain ⟨d,w,h⟩ := Rest.launch x.c.positive x.c k l z.start
  have r := (Rest.material x.c.positive).shrink k l
  have o : |(pair (-x.c.ν) (-x.c.ν))⁻¹| ≤ 1 := by
    change |(sq (-x.c.ν))⁻¹| ≤ 1
    rw [Rest.minus_unit,inv_one,abs_one]
  have g : ∀ t, d.gain x.c.G 0 t ≤ x.c.G := fun t => (Rest.gain w _ t).le
  obtain ⟨f,ψ,Ψ,sh⟩ := Canvas.base.sprout r w h (Rest.minus_norm _) o
    (Rest.minus_ne _) z.suit x.c.magnitude le_rfl
    ((d.gauge_norm x.c.magnitude 0 g).trans z.gauge)
    (fun t => (Rest.torque w 0 t).trans (quota_pos _).le)
  have core := Parity.rest x.c.stop
  have sym := Parity.sym_sprout (Parity.patch core.periods _) sh
  obtain ⟨Q,go⟩ := sym.advance g Rest.noSpeed (Rest.press Rest.base)
    (norm_id_le.trans (first_in x.i)) z.terms z.fit z.impact
  have mark := core.more z.suit.short go (Parity.avg_even f) (Parity.diff_odd ψ) (Parity.avg_even Ψ)
  have b := a.first_bound
  have i := Rest.station go le_rfl t (by linarith only [b,quota_pos x.i] :
    0+4*tolerance x.i ≤ allotted x.i) b a.first_fit
  let p : Slot := { x with d := 1, depth_le := by omega }
  exact ⟨{
    slot := p, ok := Nat.le_of_succ_le u, P := Plane × ℝ,
    ι := tower Rest.base (-x.c.ν) (wavelength 1 x.i),
    Γ := nextPeriods {0}, canvas := Canvas.base.extend _ _,
    embed := (go.flight.bound go.fit).trans (first_out x.i).le,
    T := x.c.stop, ht := x.c.positive, θ := _, X := Q, core := mark, station := i }⟩

/-- A first stage over `s`, selected by classical choice from `Start.seed`. -/
def Start.birth (s : Start) : State s := Classical.choice s.seed
/-- The sequence of stages over `s`: `run 0` is the first stage `s.birth`, and `run (n+1)` is the
child of the chosen insertion step over `run n`. -/
def Start.run (s : Start) : ℕ → State s
  | 0 => s.birth
  | n+1 => (s.run n).add.child

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales
variable {s : Start} {a : State s}

namespace Start

variable (s : Start)
/-- The starting time `τ_n` of the shear cycle of the `n`-th stage. -/
def stamp (n : ℕ) := (s.run n).c.t
/-- The end time `s_n = τ_n + 3/(δ_n ρ_n g_n)` of the shear cycle of the `n`-th stage. -/
def stop (n : ℕ) := (s.run n).c.stop
/-- The limit time `S_* = sup_n τ_n` of the sequence of stages (the supremum of the starting
times of the cycles). -/
def expiry := ⨆ n, s.stamp n

/-- The starting times are strictly increasing: `τ_n < τ_m` for `n < m`. -/
lemma rising : StrictMono s.stamp :=
  strictMono_nat_of_lt_succ fun n => (s.run n).add.space.start
/-- The end times are strictly decreasing: `s_m < s_n` for `n < m`. -/
lemma falling : StrictAnti s.stop :=
  strictAnti_nat_of_succ_lt fun n => (s.run n).add.space.finish
/-- Every cycle has positive length: `τ_n < s_n`. -/
lemma span (n : ℕ) : s.stamp n < s.stop n := (s.run n).c.span
/-- Every starting time precedes every end time: `τ_n < s_k` for all `n` and `k`. -/
lemma before (n k : ℕ) : s.stamp n < s.stop k := by
  rcases le_total n k with h|h
  · exact (s.rising.monotone h).trans_lt (s.span _)
  exact (s.span _).trans_le (s.falling.antitone h)
/-- The limit time is at most every end time: `S_* ≤ s_k`. -/
lemma stay (k : ℕ) : s.expiry ≤ s.stop k :=
  ciSup_le fun n => (s.before n k).le
/-- The set of starting times `τ_n` is bounded above (by `s_0`). -/
lemma bounded : BddAbove (Set.range s.stamp) :=
  ⟨s.stop 0,by rintro _ ⟨n,rfl⟩;exact (s.before n _).le⟩
/-- Every starting time is strictly before the limit time: `τ_n < S_*`. -/
lemma interior (n : ℕ) : s.stamp n < s.expiry :=
  (s.rising (Nat.lt_succ_self n)).trans_le (le_ciSup s.bounded _)
/-- The limit time is strictly before every end time: `S_* < s_n`. -/
lemma after (n : ℕ) : s.expiry < s.stop n :=
  (s.stay (n+1)).trans_lt (s.falling (Nat.lt_succ_self n))
/-- The limit time is positive: `0 < S_*`. -/
lemma duration : 0 < s.expiry :=
  (s.run 0).c.start.trans_lt (s.interior 0)
/-- The starting times converge to the limit time: `τ_n → S_*` as `n → ∞`. -/
lemma limit : Tendsto s.stamp atTop (𝓝 s.expiry) :=
  tendsto_atTop_ciSup s.rising.monotone s.bounded
/-- Every time `t < S_*` precedes the starting times `τ_n` of all sufficiently late stages. -/
lemma covered {t : ℝ} (h : t<s.expiry) : ∀ᶠ n in atTop, t < s.stamp n :=
  s.limit.eventually_const_lt h
/-- Every stage is defined beyond the limit time: `S_* < T_n`, where `T_n` is the existence time
of the `n`-th stage. -/
lemma spare (n : ℕ) : s.expiry < (s.run n).T := (s.after n).trans_le (s.run n).valid

/-- The index of the `n`-th stage is the index of the first stage plus `n`. -/
lemma indices (n : ℕ) : (s.run n).i = s.birth.i+n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

/-- The sequence of stages as a `Horizon` on `ℕ`: the filter `atTop` with the index map
`n ↦ (s.run n).i`, which tends to infinity. It serves to evaluate growth estimates in the index
along the sequence. -/
def horizon : Horizon ℕ where
  along := atTop
  idx := fun n => (s.run n).i
  late := by
    apply Filter.tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with n h
    rw [s.indices n]
    omega

/-- The speeds `g_n` of the cycles of the stages tend to infinity. -/
lemma grows : Tendsto (fun n => (s.run n).c.g) atTop atTop := by
  apply (s.horizon.huge 9 zero_lt_one).congr'
  exact Eventually.of_forall fun n => (s.run n).slot.speed.symm

end Start

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales
variable {s : Start} {a : State s}

namespace State
variable (a : State s)
/-- Minus the vertical temperature gradient at the central label: `-g₂`, where `g` is the
temperature gradient in physical coordinates of the stage at the label `0` and time `t`. The time
is clamped to the interval `[0, a.T]`. -/
def central (t : ℝ) := -(track a.ht a.ι a.θ a.X t).g.2
/-- At the starting time `τ` of its cycle a stage satisfies `G/2 ≤ a.central τ`, where `G = g²`.
This follows from the dominance bound `‖g + G·ν‖ ≤ δ^10·G` at `τ` and `L ≥ 9/10`. -/
lemma peak : a.c.G/2 ≤ a.central a.c.t := by
  have h := a.drive.heat 0 ⟨le_rfl,by norm_num⟩
  rw [a.c.zero] at h
  have i : |(track a.ht a.ι a.θ a.X a.c.t).g.2+a.c.G*a.c.L| ≤ a.c.δ^10*a.c.G :=
    (abs_snd _).trans h
  have u := pow_le_pow_of_le_one a.c.pos.le a.c.le (by decide : 1≤10)
  rw [pow_one] at u
  unfold central
  nlinarith [(abs_le.mp i).2,a.c.tiny,a.c.up,a.c.magnitude]

end State

namespace Insertion
variable (z : Insertion a)

/-- For every time `t ∈ [0, a.endTime]` with `t ≤ τ + 1/g` (`a.c.early`), the central gain
`z.beam.gain z.e 0 t` of the inserted wave (amplitude `e` times temperature amplitude times
covector length at label `0`) is at most `quota a.i = 2^{-(i+5)}`. -/
lemma early_gain (t : Time a.endTime) (u : t.val ≤ a.c.early) :
    z.beam.gain z.e 0 t ≤ quota a.i := by
  have i := z.entry.small t u
  rw [Cycle.G,z.hi] at i
  have o : 0 ≤ a.slot.earlyG := (z.beam.gain_pos z.entry.pos 0 t).le.trans i
  have h : 0 ≤ 16*a.c.stop*motionBound a.i :=
    mul_nonneg (mul_nonneg (by norm_num) a.c.positive.le) (level_pos _ _ _).le
  exact i.trans ((le_mul_of_one_le_left o (le_add_of_nonneg_right h)).trans a.plan.signed)

/-- An insertion barely changes the central temperature gradient before the starting time of the
old cycle: for `t ∈ [0, τ]` with `τ = a.c.t`,
`a.central t + 2·allotted a.i ≤ z.child.central t + 2·allotted z.child.i`. The loss is paid by
the summable allowances `allotted (i+1) - allotted i`. -/
lemma backward {t : ℝ} (h : t ∈ Icc 0 a.c.t) :
    a.central t + 2*allotted a.i ≤ z.child.central t + 2*allotted z.child.i := by
  have k : t∈Icc 0 a.endTime := ⟨h.1,h.2.trans a.c.span.le⟩
  let v : Time a.endTime := ⟨t,k⟩
  have w := a.station.flow
  have e := cut_track a.ι w.energy.nice w.heat.smooth a.ht a.pos a.valid k
  have y : ‖(track z.child.ht z.child.ι z.child.θ z.child.X t).g -
      (track a.ht a.ι a.θ a.X t).g‖ ≤ 4*z.beam.gain z.e 0 v+tolerance a.i := by
    rw [← e]
    change ‖(track a.pos a.extension z.heat z.Q v).g -
      (track a.pos a.ι a.temp a.path v).g‖ ≤ _
    rw [track_eq,track_eq]
    exact (z.go.change (p:=0) (a.real 0 v).speed).2.2
  have i := (abs_le.mp ((abs_snd _).trans y)).2
  change (track z.child.ht z.child.ι z.child.θ z.child.X t).g.2 -
    (track a.ht a.ι a.θ a.X t).g.2 ≤ _ at i
  have r := z.early_gain v (h.2.trans a.c.start_lt.le)
  have l : allotted a.i+2*quota a.i+4*tolerance a.i ≤ allotted (a.i+1) := a.plan.next_bound
  change -(track a.ht a.ι a.θ a.X t).g.2 + _ ≤
    -(track z.child.ht z.child.ι z.child.θ z.child.X t).g.2 + 2*allotted (a.i+1)
  linarith only [i,l,r,show 0 < tolerance a.i from level_pos _ _ _]

end Insertion

namespace Start
variable (s : Start)

/-- Persistence of the peaks with allowances: for `j ≤ n`,
`G_j/2 ≤ (s.run n).central τ_j + 2·allotted i_n`, where `G_j = g_j²` and `τ_j` belong to the
`j`-th stage and `i_n` is the index of the `n`-th stage. -/
lemma persistent {j n : ℕ} (h : j≤n) :
    (s.run j).c.G/2 ≤ (s.run n).central (s.stamp j) + 2*allotted (s.run n).i := by
  induction n,h using Nat.le_induction with
  | base =>
    exact (s.run j).peak.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (allotted_nn _)))
  | succ n h ih => exact ih.trans ((s.run n).add.backward ⟨(s.run j).c.start,s.rising.monotone h⟩)

/-- Persistence of the peaks: for `j ≤ n`, at the starting time `τ_j` of the `j`-th cycle the
`n`-th stage satisfies `G_j/2 - 2 ≤ (s.run n).central τ_j`, that is, minus its vertical
temperature gradient at the central label is at least `G_j/2 - 2`. -/
lemma lower {j n : ℕ} (h : j≤n) :
    (s.run j).c.G/2-2 ≤ (s.run n).central (s.stamp j) := by
  linarith only [s.persistent h,allotted_le (s.run n).i]

/-- The lower bounds `G_j/2 - 2` of `Start.lower` tend to infinity as `j → ∞`. -/
lemma peak_growth : Tendsto (fun j => (s.run j).c.G/2-2) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro k
  filter_upwards [s.grows.eventually (eventually_ge_atTop (2*k+5))] with j i
  unfold Cycle.G
  nlinarith [sq_nonneg ((s.run j).c.g-1)]

end Start

end
end BoussinesqWholePlane.Fiber
