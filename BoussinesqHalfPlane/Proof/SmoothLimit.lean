/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.EulerianLimit

/-!
# Smoothness of the limit in space

Under the hypothesis `Windows`, which `Start.singleStep` and `Start.propagate` prove for every
start, each iterated directional derivative of the increment from one stage to the next is
eventually bounded by a geometric sequence, in L² and in the supremum norm. The stages, viewed as
maps from labels to time paths, then converge with all derivatives to a smooth map (`series_smooth`,
`SmoothSeq.limit`), whose scalar values are the smooth profiles (`represents`, `reg`). Uniqueness of
pointwise limits identifies these profiles with the material fields for which the vorticity supremum
was estimated (`smoothSlice`). The inverse function theorem gives a smooth label map, and velocity,
vorticity and temperature are smooth in space at every time in `[0, s.expiry)` (`smoothFields`).
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Endpoint Phase

namespace Converge

open BoussinesqWholePlane.Fiber.Converge

variable {s : Start} {T : ℝ}

/-- The scalar `h` (a component of displacement, velocity or acceleration, or the temperature) of
the stage `s.run i`, restricted to the physical plane and to times in `[0, T]`, where `T <
s.expiry`: `scalar t h i y = (s.run i).component h ((s.run i).ι y)`. All stages thereby become maps
from the plane to the fixed space `C([0,T], ℝ)`. -/
def scalar (t : T<s.expiry) (h : Piece) (i : ℕ) : Scalar T :=
  physical (s.run i).ι (Fiber.cut (s.within t i) ((s.run i).component h))

/-- For `T < s.expiry`, every scalar `h` and every stage `i`, some `C^∞` map `v` from the plane to
`Record T` depicts `scalar t h i` (`Depicts`): `v y` records the translate of the scalar by `y`,
both as a path in `L²` and as a path of bounded continuous functions. -/
lemma scalar_view (t : T<s.expiry) (h : Piece) (i : ℕ) :
    ∃ v, ContDiff ℝ ∞ v ∧ Depicts v (scalar t h i) :=
  energy_view (((s.run i).component_energy h).cut (s.within t i))

/-- A chosen `C^∞` view depicting `scalar t h i`. It places stage `i` in the Banach space `Record
T`, which does not depend on the stage. -/
def series (t : T<s.expiry) (h : Piece) (i : ℕ) := (scalar_view t h i).choose

/-- The view `series t h i` is of class `C^∞` on the plane. -/
lemma smooth (t : T<s.expiry) (h : Piece) (i : ℕ) :
    ContDiff ℝ ∞ (series t h i) := (scalar_view t h i).choose_spec.1

/-- The view `series t h i` depicts the scalar `scalar t h i`. -/
lemma displays (t : T<s.expiry) (h : Piece) (i : ℕ) :
    Depicts (series t h i) (scalar t h i) := (scalar_view t h i).choose_spec.2

/-- For every list `l` of directions, the difference of the iterated directional derivatives along
`l` of the stages `i + 1` and `i` on the physical plane is the restriction, through the embedding
`(s.run i).extension`, of the derivative `s.gap t h l i` of the increment in the enlarged parameter
space. That space has two more phase variables than the space of stage `i`. -/
lemma gap (t : T<s.expiry) (h : Piece) (i : ℕ) (l : List Plane) :
    jet l (scalar t h (i+1)) - jet l (scalar t h i) =
      physical (s.run i).extension (s.gap t h l i) := by
  have y (n : ℕ) := (displays t h n).smooth (smooth t h n)
  rw [← sub_jet (y _) (y _),Start.gap,←jet_physical ((s.run i).delta_reg h |>.cut _)]
  rfl

/-- Assume `s.Windows` and `T < s.expiry`. For every scalar `h` the views `series t h i` form a
`SmoothSeq`: each is `C^∞`, and for every list `l` of directions there are a constant `C` and an
index from which on `‖jet l (series t h (i+1)) x - jet l (series t h i) x‖ ≤ C 2⁻ⁱ` for all points
`x`. The proof takes `C = 1`. This carries the estimate `Start.decay` over to the fixed space
`Record T`. -/
theorem series_smooth (w : s.Windows) (t : T<s.expiry) (h : Piece) : SmoothSeq (series t h) := by
  refine ⟨smooth t h,fun l => ⟨1,?_⟩⟩
  filter_upwards [s.decay w t h l] with i d
  obtain ⟨_,a,b⟩ := d
  intro x
  rw [one_mul]
  have j (n : ℕ) := (displays t h n).chain (smooth t h n) l
  have u := (j (i+1)).sub (j i)
  rw [gap] at u
  exact view_norm u b a x

/-- The limit record of the scalar `h` on `[0, T]`, `T < s.expiry`: the pointwise limit of the views
`series t h i` as `i → ∞`. Under `s.Windows` the limit exists at every point (`data_limit`). -/
def data (t : T<s.expiry) (h : Piece) : Converge.View T := Limit.lim (series t h)

/-- The limiting scalar field of `h` on the physical plane and on `[0, T]`, `T < s.expiry`: the
scalar read off from the limit record `data t h` by evaluating its bounded continuous entry at the
origin. -/
def profile (t : T<s.expiry) (h : Piece) : Scalar T := values (data t h)

variable (w : s.Windows)

include w

/-- Under `s.Windows` and `T < s.expiry`, the limit record `data t h` is `C^∞` as a map from the
plane to `Record T`. -/
lemma data_smooth (t : T<s.expiry) (h : Piece) :
    ContDiff ℝ ∞ (data t h) := (series_smooth w t h).limit.1

/-- Under `s.Windows` and `T < s.expiry`, `series t h i x` converges to `data t h x` in `Record T`
as `i → ∞`, for every point `x`. -/
lemma data_limit (t : T<s.expiry) (h : Piece) (x : Plane) :
    Tendsto (fun i => series t h i x) atTop (𝓝 (data t h x)) :=
  (series_smooth w t h).limit.2.1 x

/-- Under `s.Windows` and `T < s.expiry`, the limit record `data t h` depicts the limiting scalar
`profile t h`: its `L²` entry and its bounded continuous entry both record the translates of
`profile t h`. -/
theorem represents (t : T<s.expiry) (h : Piece) : Depicts (data t h) (profile t h) :=
  Depicts.limit (displays t h) (data_limit w t h)

/-- Under `s.Windows` and `T < s.expiry`, the limiting scalar `profile t h` is `C^∞` as a map from
the plane to `C([0,T], ℝ)`. -/
lemma reg (t : T<s.expiry) (h : Piece) : Reg (profile t h) :=
  (represents w t h).smooth (data_smooth w t h)

/-- Under `s.Windows` and `T < s.expiry`, `scalar t h i p` converges to `profile t h p` in `C([0,T],
ℝ)`, that is, uniformly in time, for every point `p` of the plane. -/
lemma point (t : T<s.expiry) (h : Piece) : Point (scalar t h) (profile t h) := by
  intro p
  apply (((evaluateAt 0).continuous.tendsto _).comp (data_limit w t h p)).congr'
  exact Eventually.of_forall fun n => congrFun (displays t h n).recover p

end Converge

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail

noncomputable section

open Endpoint Set Filter Topology ContinuousLinearMap

open scoped ENNReal ContDiff

variable {s : Start} {t : ℝ}

/-- Translation between the two index types for the seven scalars of a stage: the components of
displacement `.dx`, `.dy`, velocity `.ux`, `.uy` and acceleration `.ax`, `.ay`, and the temperature
`.temp`, as elements of `Component`, are sent to `d₁`, `d₂`, `v₁`, `v₂`, `a₁`, `a₂` and `temp` of
`Piece`. -/
def Component.entry : Component → Piece
  | .dx => .d₁
  | .dy => .d₂
  | .ux => .v₁
  | .uy => .v₂
  | .ax => .a₁
  | .ay => .a₂
  | .temp => .temp

/-- For `0 ≤ t < s.expiry`, the scalar `Converge.scalar` of stage `n` on the time interval `[0, t]`,
evaluated at the label `y` and at the final time `t`, equals `slice (s.run n) i t y`. -/
lemma readSlice (h : t ∈ Ico 0 s.expiry) (i : Component) (n : ℕ) (y : Plane) :
    Converge.scalar h.2 i.entry n y ⟨t,h.1,le_rfl⟩ = slice (s.run n) i t y := by
  let a := s.run n
  let u : Time a.T := ⟨t,h.1,s.within h.2 n⟩
  have e : clampTime a.ht t = u := clamp_eq _ u
  change a.component i.entry (a.ι y) u = field a i (a.ι y) (clampTime a.ht t)
  rw [e]
  cases i <;> rfl

/-- Under `s.Windows`, for `0 ≤ t < s.expiry` each of the seven limiting material scalars
`limitSlice s i t` is `C^∞` in the label. By uniqueness of pointwise limits it is the value at time
`t` of the smooth limit `Converge.profile` on `[0, t]`. -/
theorem smoothSlice (w : s.Windows) (i : Component) (h : t ∈ Ico 0 s.expiry) :
    ContDiff ℝ ∞ (limitSlice s i t) := by
  let u : Time t := ⟨t,h.1,le_rfl⟩
  have e : limitSlice s i t =
      (ContinuousMap.evalCLM ℝ u) ∘ (Converge.profile h.2 i.entry) := by
    funext y
    exact tendsto_nhds_unique_of_eventuallyEq (slice_converges i h y)
      ((Converge.point w h.2 i.entry).eval y u)
      (Eventually.of_forall fun n => (readSlice h i n y).symm)
  rw [e]
  exact (ContinuousMap.evalCLM ℝ u).contDiff.comp (Converge.reg w h.2 i.entry)

/-- Under `s.Windows`, for `0 ≤ t < s.expiry` the inverse particle map `label s t` is `C^∞` on the
plane, by the inverse function theorem. -/
theorem smoothLabel (w : s.Windows) (h : t ∈ Ico 0 s.expiry) : ContDiff ℝ ∞ (label s t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨p,rfl⟩ := (chart_bijective h).2 x
  have a : ContDiffAt ℝ ∞ (chart s t) p :=
    (contDiff_id.add ((smoothSlice w .dx h).prodMk (smoothSlice w .dy h))).contDiffAt
  have d : HasFDerivAt (chart s t) (Atlas.invLin (unimodular h p) : Hom Plane Plane) p :=
    chart_deriv (limit_deriv .dx h p) (limit_deriv .dy h p)
  exact Atlas.smooth_inverse a d (Eventually.of_forall (label_chart h))

/-- Under `s.Windows`, for each `0 ≤ t < s.expiry` the Eulerian velocity `velocity s t`, the
clockwise vorticity `omega s t` and the temperature `theta s t` are `C^∞` functions on the plane.
This is smoothness in space at a fixed time. -/
theorem smoothFields (w : s.Windows) (h : t ∈ Ico 0 s.expiry) :
    ContDiff ℝ ∞ (velocity s t) ∧ ContDiff ℝ ∞ (omega s t) ∧ ContDiff ℝ ∞ (theta s t) := by
  have v : ContDiff ℝ ∞ (velocity s t) :=
    ((smoothSlice w .ux h).prodMk (smoothSlice w .uy h)).comp (smoothLabel w h)
  have d := v.fderiv_right (m:=∞) (by simp)
  exact ⟨v, (d.clm_apply (contDiff_const (c:=ey))).fst.sub
    (d.clm_apply (contDiff_const (c:=ex))).snd,
      ((smoothSlice w .temp h).comp (smoothLabel w h)).neg⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail
