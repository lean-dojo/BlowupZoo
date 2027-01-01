/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.SpaceTime
import BoussinesqHalfPlane.Proof.StreamFunction
import BoussinesqBlowup.Boundary.Interfaces.Statements

/-!
# Blowup in the upper half-plane

The reflection in the horizontal axis fixes the label of every particle on the wall, so these
particles stay there and the normal velocity vanishes (`no_flux`). The normalised stream function of
the limiting velocity is therefore zero on the wall, and it solves the Poisson equation for the
clockwise vorticity. The solution `sol` starts at half of the lifespan of the construction, which
makes the initial time an interior time of the equations. `classical_solution` proves the
vorticity-stream system in the upper half-plane, and `of_windows` proves `FiniteTimeBlowup` from
`Windows`. The main theorem `half_plane_blowup` has no hypotheses. The solution is the restriction
of a symmetric solution on the whole plane: its vorticity is odd in the vertical variable, hence
zero on the wall, and the theorem does not locate the growth.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail.Wall

noncomputable section

open Endpoint Set Filter Topology ContinuousLinearMap MeasureTheory

open Boussinesq Boussinesq.BoundaryBlowup

open BoussinesqWholePlane.VectorForm (coords)
open BoussinesqWholePlane.Stream (Potential)

open scoped ContDiff ENNReal

variable {s : Start} {t : ℝ}

/-- For `0 < t < s.expiry` the second (vertical) component of the Eulerian velocity vanishes at
every point `(r, 0)` of the wall. The label of a wall particle is fixed by the reflection `(y₁, y₂)
↦ (y₁, -y₂)`, so its trajectory stays on the wall at all times. -/
lemma no_flux (h : t ∈ Ioo 0 s.expiry) (r : ℝ) : (velocity s t (r,0)).2 = 0 := by
  let y := label s t (r,0)
  have q : t ∈ Ico 0 s.expiry := ⟨h.1.le,h.2⟩
  have i : Mirror.map .R y = y := by
    unfold y
    rw [←label_mirror q,show Mirror.map .R (r,0) = (r,0) by simp [Mirror.map]]
  have j : HasDerivAt (fun u => (chart s u y).2) (velocity s t (chart s t y)).2 t :=
    (snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (trajectory h y)
  have p : HasDerivAt (fun u => (chart s u y).2) 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds h] with u k
    have w := chart_mirror (s:=s) (t:=u) ⟨k.1.le,k.2⟩ .R y
    rw [i] at w
    have b : (chart s u y).2 = -(chart s u y).2 := congrArg Prod.snd w
    linarith only [b]
  rw [show chart s t y = (r,0) from chart_label q _] at j
  exact j.unique p

/-- The first (horizontal) component of the Eulerian velocity `velocity s t`. -/
def u (s : Start) (t : ℝ) (x : Plane) := (velocity s t x).1

/-- The second (vertical) component of the Eulerian velocity `velocity s t`. -/
def v (s : Start) (t : ℝ) (x : Plane) := (velocity s t x).2

/-- For `0 ≤ t < s.expiry` the derivatives of the two velocity components at `x` in the direction
`y` are the two components of the derivative of `velocity s t` at `x` applied to `y`. -/
lemma scalar_derivatives (h : t ∈ Ico 0 s.expiry) (x y : Plane) :
    Stream.D y (u s t) x = (fderiv ℝ (velocity s t) x y).1 ∧
    Stream.D y (v s t) x = (fderiv ℝ (velocity s t) x y).2 := by
  have e := ((velocity_c1 h).differentiable (by simp) x).hasFDerivAt
  exact ⟨congrArg (fun D : Hom Plane ℝ => D y) e.fst.fderiv,
    congrArg (fun D : Hom Plane ℝ => D y) e.snd.fderiv⟩

/-- `Pot s t ψ` says that `ψ` is the normalised stream function, on the Euclidean plane, of the
Eulerian velocity `velocity s t`: it is `C^∞`, `ψ(0) = 0` and `(-∂₂ψ, ∂₁ψ)` is the velocity. -/
abbrev Pot (s : Start) (t : ℝ) (ψ : VectorForm.E → ℝ) :=
  Potential coords (u s t ∘ coords) (v s t ∘ coords) ψ

/-- Under `s.Windows`, for `0 ≤ t < s.expiry` the Eulerian velocity `velocity s t` has a normalised
stream function on the Euclidean plane. The velocity is smooth by `smoothFields` and divergence-free
by `incompressible`. -/
lemma potential (w : s.Windows) (h : t ∈ Ico 0 s.expiry) : ∃ ψ, Pot s t ψ := by
  have a := (smoothFields w h).1
  apply Stream.exists_euclid a.fst a.snd
  intro x
  change Stream.D ex (u s t) x + Stream.D ey (v s t) x = 0
  rw [(scalar_derivatives h x _).1,(scalar_derivatives h x _).2,(velocity_deriv h x).fderiv]
  simp only [linear_rows,ContinuousLinearMap.prod_apply,carrier_x,carrier_y]
  exact incompressible h _

variable {ψ : VectorForm.E → ℝ}

/-- Under `s.Windows`, for `0 ≤ t < s.expiry` a normalised stream function `ψ` of the velocity at
time `t` satisfies `-Δψ = omega s t` at every point of the plane. -/
lemma poisson (w : s.Windows) (h : t ∈ Ico 0 s.expiry) (a : Pot s t ψ) (x : VectorForm.E) :
    -PDE.laplacian ψ x = omega s t (coords x) := by
  have b := (smoothFields w h).1
  have q := a.poisson b.fst b.snd x
  rw [(scalar_derivatives h _ _).1,(scalar_derivatives h _ _).2] at q
  exact q

/-- Under `s.Windows`, for `0 ≤ t < s.expiry` the velocity `(-∂₂ψ, ∂₁ψ)` of a normalised stream
function `ψ` at time `t` is square integrable over the upper half-plane. -/
lemma energy (w : s.Windows) (h : t ∈ Ico 0 s.expiry) (a : Pot s t ψ) :
    MemLp (IncompressibleFlow.planarStreamVelocity ψ) 2 (volume.restrict upperHalfPlane) := by
  have b := (smoothFields w h).1
  have m := finite_energy h
  have i : MemLp (u s t) 2 volume := m.mono b.fst.continuous.aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_fst_le _)
  have j : MemLp (v s t) 2 volume := m.mono b.snd.continuous.aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_snd_le _)
  apply a.energy b.fst b.snd
  · simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm i.aestronglyMeasurable).mp i
  simpa only [Real.norm_eq_abs,sq_abs] using
    (memLp_two_iff_integrable_sq_norm j.aestronglyMeasurable).mp j

/-- For `0 ≤ t < s.expiry` the pair `(omega s t, theta s t)`, read on the Euclidean plane, satisfies
`IsSymmetricData`: the vorticity is odd in `x₁`, the temperature is even in `x₁`, and the
temperature vanishes where `x₁ = 0`. -/
lemma sym (h : t ∈ Ico 0 s.expiry) :
    IsSymmetricData (omega s t ∘ coords) (theta s t ∘ coords) :=
  ⟨fun x _ => omega_odd h .S (coords x),fun x _ => theta_even h (coords x),
    fun x i _ => theta_axis h (coords x) i⟩

/-- The supremum norm over the upper half-plane of `omega s t`, read on the Euclidean plane, is
`supUpper s t`. This holds for every real `t`. -/
lemma norm_eq (s : Start) (t : ℝ) :
    supNormOn upperHalfPlane (omega s t ∘ coords) = supUpper s t :=
  coords.surjective.iSup_comp (fun p : Plane => ⨆ (_ : 0 < p.2), ‖omega s t p‖ₑ)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail.Wall

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail.Wall

noncomputable section

open Endpoint Set Filter Topology ContinuousLinearMap MeasureTheory

open Boussinesq Boussinesq.BoundaryBlowup

open BoussinesqWholePlane.VectorForm (coords)

open scoped ContDiff ENNReal

variable {s : Start} {t : ℝ} (w : s.Windows)

/-- Half of the lifespan of the construction, `s.expiry / 2`. It is both the time at which the final
solution starts and the length of its lifespan. -/
def half (s : Start) := s.expiry/2

/-- If `0 ≤ t < half s`, then the shifted time `half s + t` lies in the open interval `(0,
s.expiry)`. In particular the initial time `t = 0` corresponds to an interior time of the
construction. -/
lemma inside (h : t ∈ Ico 0 (half s)) : half s + t ∈ Ioo 0 s.expiry :=
  ⟨add_pos_of_pos_of_nonneg (half_pos s.duration) h.1,by
    simpa only [half,add_halves] using add_lt_add_right h.2 (half s)⟩

/-- If `0 ≤ t < half s`, then the shifted time `half s + t` lies in the half-open interval `[0,
s.expiry)`. -/
lemma valid (h : t ∈ Ico 0 (half s)) : half s + t ∈ Ico 0 s.expiry :=
  ⟨(inside h).1.le,(inside h).2⟩

open Classical in
/-- The stream function of the final solution at time `t`: for `0 ≤ t < half s`, a normalised stream
function of the velocity at time `half s + t`, given by `potential`; at other times, zero. It is
chosen separately at each time, and no regularity in time is asserted. -/
def stream (w : s.Windows) (t : ℝ) : VectorForm.E → ℝ :=
  if i : t ∈ Ico 0 (half s) then (potential w (valid i)).choose else 0

/-- The final solution, as fields on the Euclidean plane: the clockwise vorticity `omega s`, the
temperature `theta s` and the stream function `stream w`, with the time shifted by `half s`, so that
time `t` corresponds to time `half s + t` of the construction. The argument `w` is the hypothesis
`s.Windows`. -/
def sol (w : s.Windows) : VorticityStreamFields where
  vorticity x t := omega s (half s + t) (coords x)
  temperature x t := theta s (half s + t) (coords x)
  streamFunction x t := stream w t x

/-- For `0 ≤ t < half s`, `stream w t` is a normalised stream function of the Eulerian velocity at
time `half s + t`. -/
lemma on_slab (h : t ∈ Ico 0 (half s)) :
    Pot s (half s + t) (stream w t) := by
  rw [stream,dite_eq_left h]
  exact (potential w (valid h)).choose_spec

/-- For `0 ≤ t < half s` the velocity `(-∂₂ψ, ∂₁ψ)` reconstructed from the stream function of `sol
w` is, at every `x`, the Eulerian velocity `velocity s (half s + t)` at `coords x`, viewed as a
vector of the Euclidean plane. -/
lemma pullback (h : t ∈ Ico 0 (half s)) (x : VectorForm.E) :
    vorticityStreamVelocity (sol w) x t = coords.symm (velocity s (half s + t) (coords x)) :=
  (on_slab w h).velocity x

/-- The change of variables from (position, time) of the final solution to (time, position) of the
construction: `(x, t) ↦ (half s + t, coords x)`. -/
def shift (s : Start) (z : VectorForm.E × ℝ) : Temporal.ST := (half s + z.2,coords z.1)

/-- Under `s.Windows` the vorticity and the temperature of `sol w` are jointly of class `C¹` in
position and time at every point `(x, t)` with `0 ≤ t < half s`. At `t = 0` this is meant on a full
neighbourhood in time, since the initial time is interior to the construction. -/
lemma joint (p : VectorForm.E × ℝ) (h : p.2 ∈ Ico 0 (half s)) :
    ContDiffAt ℝ 1 (fun z : VectorForm.E × ℝ => (sol w).vorticity z.1 z.2) p ∧
    ContDiffAt ℝ 1 (fun z : VectorForm.E × ℝ => (sol w).temperature z.1 z.2) p := by
  have i : shift s p ∈ Temporal.cylinder s.expiry := inside h
  have q : ContDiffAt ℝ 1 (shift s) p := (contDiffAt_const.add contDiffAt_snd).prodMk
    (coords.contDiff.contDiffAt.comp p contDiffAt_fst)
  exact ⟨(omega_joint w i).comp p q,(theta_joint w i).comp p q⟩

/-- Under `s.Windows` the fields of `sol w` have the regularity required of a classical solution on
`[0, half s)`: vorticity and temperature are jointly `C¹` in space and time and differentiable in
time at every such time, and the stream function is `C²` in space at each time. -/
theorem regularity :
    HasClassicalVorticityStreamRegularityOn (sol w) (Ico 0 (half s)) := by
  refine ⟨fun p i => (joint w p i.2).1.contDiffWithinAt,
    fun p i => (joint w p i.2).2.contDiffWithinAt,?_,?_,?_⟩
  · intro x t i
    exact ((joint w (x,t) i).1.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)
  · intro x t i
    exact ((joint w (x,t) i).2.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)
  intro t i
  exact (on_slab w i).smooth.of_le (by simp)

/-- Let `0 ≤ t < half s` and let `f (half s + t)` be `C^∞` on the plane. The material derivative of
the shifted function `(x, r) ↦ f (half s + r) (coords x)`, formed on the Euclidean plane at time `t`
with the velocity of `sol w`, equals `∂ₜf + D f · velocity s` at time `half s + t` and position
`coords x`. -/
lemma advection (h : t ∈ Ico 0 (half s)) (x : VectorForm.E)
    {f : ℝ → Plane → ℝ} (c : ContDiff ℝ ∞ (f (half s + t))) :
    deriv (fun r => f (half s + r) (coords x)) t +
      PDE.advectiveDerivative (fun y => vorticityStreamVelocity (sol w) y t)
        (f (half s+t) ∘ coords) x =
    deriv (fun r => f r (coords x)) (half s + t) +
      fderiv ℝ (f (half s+t)) (coords x) (velocity s (half s+t) (coords x)) := by
  rw [deriv_comp_const_add (fun r => f r (coords x)) (half s) t]
  change _ + Stream.D (vorticityStreamVelocity (sol w) x t) (f (half s+t) ∘ coords) x = _
  rw [Stream.coordinate_deriv c,pullback w h,coords.apply_symm_apply]
  rfl

/-- Under `s.Windows` the fields `sol w` are a classical solution of the Boussinesq system in
vorticity-stream form in the upper half-plane on `[0, half s)`: `∂ₜω + u · ∇ω = ∂₁θ`, `∂ₜθ + u · ∇θ
= 0` and `-Δψ = ω` for `x₂ > 0`, with `u = (-∂₂ψ, ∂₁ψ)` and `ψ = 0` on the wall `x₂ = 0`.

The equations hold on the whole plane by `equations` and `poisson`, and are restricted to the
half-plane. The boundary condition follows from `no_flux`. -/
theorem classical_solution :
    IsClassicalVorticityStreamSolutionOn (sol w) (Ico 0 (half s)) := by
  refine ⟨regularity w,?_,?_,?_,?_⟩
  · intro x t _ h
    have a := (smoothFields w (valid h)).2
    have i := advection w h x (f:=omega s) a.1
    have b : Stream.D (VectorForm.axis 0) (theta s (half s+t) ∘ coords) x =
        fderiv ℝ (theta s (half s+t)) (coords x) ex := by
      rw [Stream.coordinate_deriv a.2,←Stream.axis_zero,Stream.X,coords.apply_symm_apply]
      rfl
    exact i.trans (((equations w (inside h) (coords x)).1).trans b.symm)
  · intro x t _ h
    exact (advection w h x (f:=theta s) (smoothFields w (valid h)).2.2).trans
      (equations w (inside h) (coords x)).2
  · intro x t _ h
    exact poisson w (valid h) (on_slab w h) x
  intro r t h
  exact (on_slab w h).boundary (no_flux (inside h)) r

/-- The supremum of the absolute vorticity over the open upper half-plane at time `half s + r` tends
to infinity as `r` increases to `half s`. -/
lemma growth (s : Start) :
    Tendsto (fun r => supUpper s (half s+r)) (𝓝[<] (half s)) (𝓝 ⊤) := by
  have d : Tendsto (fun r => half s + r) (𝓝[<] (half s)) (𝓝[<] s.expiry) := by
    apply tendsto_nhdsWithin_iff.mpr
    have e : half s + half s = s.expiry := add_halves _
    constructor
    · simpa only [e,id_eq] using
        (tendsto_const_nhds (x:=half s)).add
          (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=half s) (s:=Iio (half s))))
    filter_upwards [self_mem_nhdsWithin] with x i
    exact (add_lt_add_right i _).trans_eq e
  exact (supUpper_diverges s).comp d

/-- If some start `s` satisfies `s.Windows`, then `FiniteTimeBlowup` holds. The initial data are
`omega s` and `theta s` at time `half s`, the blowup time is `half s`, and the solution is `sol w`.
The proof checks every clause: smooth compactly supported data with the required symmetry, a
classical solution on `[0, half s)` with these data, square-integrable velocity, bounded vorticity
and smooth fields at each time, and divergence of the supremum of the vorticity at the final time.

The hypothesis `Windows` is a theorem for every start (`Start.singleStep`, `Start.propagate`). -/
theorem of_windows (w : s.Windows) : Boussinesq.BoundaryBlowup.FiniteTimeBlowup := by
  have d : 0 < half s := half_pos s.duration
  have h : (0:ℝ) ∈ Ico 0 (half s) := ⟨le_rfl,d⟩
  have a := (smoothFields w (valid h)).2
  have b := compact_fields (valid h)
  refine ⟨omega s (half s + 0) ∘ coords,theta s (half s + 0) ∘ coords,
    a.1.comp coords.contDiff,a.2.comp coords.contDiff,b.1.comp_homeomorph coords.toHomeomorph,
    b.2.comp_homeomorph coords.toHomeomorph,sym (valid h),half s,d,sol w,classical_solution w,
    fun _ _ => ⟨rfl,rfl⟩,?_,?_⟩
  · intro t i
    have p := (smoothFields w (valid i)).2
    exact ⟨energy w (valid i) (on_slab w i),
      (norm_eq s _).trans_lt (supUpper_finite (valid i)),(p.1.comp coords.contDiff).contDiffOn,
      (p.2.comp coords.contDiff).contDiffOn⟩
  exact (growth s).congr' (Eventually.of_forall fun r => (norm_eq s (half s + r)).symm)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Tail.Wall

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Filter Topology Set

open scoped ContDiff

variable {s : Start}

/-- If some start `s` satisfies the one-step property `s.SingleStep`, then `FiniteTimeBlowup` holds.
The induction `Start.propagate` derives `s.Windows` from the one-step property, and `of_windows`
concludes. The property is proved for every start in `Start.singleStep`. -/
theorem blowup_of_singleStep (g : s.SingleStep) : Boussinesq.BoundaryBlowup.FiniteTimeBlowup :=
  Tail.Wall.of_windows (Start.propagate g).2

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Phase

/-- **Finite-time blowup for the unforced inviscid two-dimensional Boussinesq equations in the upper
half-plane.** There are smooth, compactly supported initial data `(ω₀, θ₀)`, with `ω₀` odd and `θ₀`
even in `x₁` and `θ₀ = 0` where `x₁ = 0`, a time `T > 0` and a classical solution on `[0, T)` with
these data such that at every time `t < T` the velocity is square integrable over the half-plane,
the vorticity is bounded, and vorticity and temperature are smooth up to the wall, while the
supremum of `|ω(t)|` over the half-plane tends to infinity as `t` increases to `T`.

The system is `∂ₜω + u · ∇ω = ∂₁θ`, `∂ₜθ + u · ∇θ = 0`, `u = (-∂₂ψ, ∂₁ψ)`, `-Δψ = ω`, with `ψ = 0`
on the wall; `ω` is the clockwise vorticity. The theorem has no hypotheses.

The solution is the restriction of a solution on the whole plane that is symmetric under reflection
in the wall. The vorticity vanishes on the wall at every time, so the growth does not take place
there. The theorem asserts neither where the vorticity grows, nor stability, nor uniqueness of the
solution. -/
theorem half_plane_blowup : Boussinesq.BoundaryBlowup.FiniteTimeBlowup := by
  obtain ⟨s⟩ := Start.exists
  exact blowup_of_singleStep s.singleStep

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired
