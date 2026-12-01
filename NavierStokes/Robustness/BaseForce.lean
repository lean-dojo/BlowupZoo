/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Iteration.Correction.Initialization.CommonWindow
import NavierStokes.Robustness.StressForce
import Questions.NavierStokes

/-!
# The residual of the base flow alone is unbounded

## Motivation

Questions `force` (Hou's second question; thought experiment `no-force`) and `truncation` (Hou's
fourth question; thought experiment `truncate`): does the vortex alone, the base flow of the
construction without its waves, need a force near the singular point, and how large is that
force? The paper says that the background alone needs an unbounded force: "For the background
alone, the momentum residual becomes unbounded as `t ↑ 1`" (Section 2; Section 2.2 says the same
of the external force needed to sustain the background). It names `q ^ (-3/2 - h)` as the scale
of the averaged radial stress divergence (Section 3.3). This file proves both statements in
Lean, at viscosity one, for the base flow `(u_B, p_B)` of Proposition 5.5, which is what the
paper calls the background (Section 3). It also proves the first statement for the base
velocity `u_B` with every pressure that is differentiable in space.

The bounds for the stress force, the main term of the residual, are in
`NavierStokes.Robustness.StressForce`. This file adds the error of the residual identity (5.41)
and the pressure.

## The idea

By the residual identity (5.41) the residual of `(u_B, p_B)` is the force of the physical stress
`T_phys` plus an error that is small to every order in the similarity scale `q`. On the circles
`t = 1 - q`, `r = √(2 q X)`, `z = 0`, for one radius `X` of the active annulus and all small
`q > 0`, the residual of `(u_B, p_B)` lies between two positive multiples of
`q ^ (-(3/2 + h))`, and so does the stress force (`NavierStokes.Robustness.StressForce`). On
these circles `q = 1 - t`, so the rate is `(1 - t) ^ (-(3/2 + h))`, and the circles shrink to
the singular point `(1, 0)`. For every pressure `p` that is differentiable in space, each circle
of the same kind (again for one radius of the active annulus; the two statements each assert a
radius, and the radii are not compared) has a point where the residual of `(u_B, p)` is at
least a positive multiple of `q ^ (-(3/2 + h))`, with a constant that does not depend on `p`.
So for every such pressure the residual of the base velocity is not bounded near the singular
point. The statements about the residual are proved here for every base flow of the family
whose profile has a full true cone, and so for the base flow of the construction (the
`selected_` statements).

How it works. `NavierStokes.Robustness.StressForce` treats the stress force. At the point of
the plane `z = 0` with scale `q`, radial variable `X > 0` and angle `θ` the stress force is
`-a e_θ - b e_z`, where `e_θ = (-sin θ, cos θ, 0)` and `a`, `b` are `q ^ (-(3/2 + h))` times
weighted radial divergences of the normalized stress `T̂ (q, ·)`. By the comparison (5.43) these
differ by `O(q ^ h)` from the weighted divergences of the leading stress `T₀`, and on a full true
cone the angular one of `T₀` is not zero at some radius of the active annulus. This file adds
the error of (5.41). It is bounded on the circles, so for small `q` it is smaller than the lower
bound for the stress force.

For another pressure `p` the residual changes by `∇(p - p_B)`. On a circle about the axis the
function `p - p_B` is periodic in the angle, so by Rolle's theorem its derivative in the angle
vanishes at some angle. There the angular components of the residuals of `(u_B, p)` and of
`(u_B, p_B)` agree, and the second one is `-a` plus the angular component of the error.

## Main results

The points `planePoint X θ q`, the component `angularComponent θ V` of a vector `V` of space
along `e_θ`, and the pair `leadingDivergence H v X` of the weighted radial divergences of the
leading stress `T₀` at `(X, 0)` are defined in `NavierStokes.Robustness.StressForce`.

The statements with the scope word `family` are for a cone certificate `H`, a finite modulation
`v`, every `upper` and every `B`, as in `NavierStokes.AnnularSlowBase`. The theorems with the
hypothesis `hcone` need a full true cone (Theorem 4.6); `X_a < X < X_b` is the active annulus.
The norm of a pair of real numbers is the larger of the two absolute values. All are at
viscosity one.

* **general lemma** `NavierStokes.BaseForce.tendsto_planePoint`: for every `X` and every angle
  `θ` the points `planePoint X θ q` tend to the singular point `(1, 0)` as `q` tends to zero
  from above.
* **family** `NavierStokes.BaseForce.eventually_error_le`: for `0 ≤ X ≤ X_b` and every `n ≥ 0`
  the error of (5.41) at `planePoint X θ q` is at most `C q ^ n` for small `q`, for all angles
  at once.
* **family** `NavierStokes.BaseForce.residual_norm_bounds`: the residual identity (5.41) in
  norms: at every point of space-time the norm of the residual of `(u_B, p_B)` differs from the
  norm of the stress force by at most the norm of the error.
* **family** `NavierStokes.BaseForce.eventually_residual_ge`,
  `NavierStokes.BaseForce.eventually_residual_le`: the two bounds for the Navier–Stokes residual
  of `(u_B, p_B)` at `planePoint X θ q`, with the constant `‖leadingDivergence H v X‖ / 4` in
  the lower bound.
* **family** `NavierStokes.BaseForce.exists_planePoint_residual_bounds`: on a full true cone
  there are a radius `X` in the active annulus, `c > 0`, `C` and `q₀ > 0` such that the residual
  of `(u_B, p_B)` at `planePoint X θ q` lies between `c q ^ (-(3/2 + h))` and
  `C q ^ (-(3/2 + h))` for `0 < q ≤ q₀` and every angle.
* **family** `NavierStokes.BaseForce.residual_unbounded`, `NavierStokes.BaseForce.force_unbounded`,
  `NavierStokes.BaseForce.exists_seq_residual_tendsto`: on a full true cone the residual of
  `(u_B, p_B)` exceeds every bound in every neighbourhood of `(1, 0)` at a point with `t < 1`; a
  force that equals it before time `1` near `(1, 0)` is not bounded there; it tends to infinity
  along a sequence of points with `t < 1` that tends to `(1, 0)`.
* **family** `NavierStokes.BaseForce.exists_residual_ge_of_pressure`: on a full true cone there
  are a radius `X` in the active annulus, `c > 0` and `q₀ > 0` such that for every pressure `p`
  that is differentiable in space on the circle of the points `planePoint X θ q`, `0 < q ≤ q₀`,
  the angular component of the residual of `(u_B, p)` is at least `c q ^ (-(3/2 + h))` in
  absolute value at some point of the circle. This is a lower bound only.
* **family** `NavierStokes.BaseForce.residual_unbounded_of_pressure`,
  `NavierStokes.BaseForce.force_unbounded_of_pressure`: on a full true cone, for every pressure
  that is differentiable in space at the points with `t < 1` of a neighbourhood of `(1, 0)`, the
  residual of the base velocity with that pressure exceeds every bound there; a force that
  equals it is not bounded there. Both are pointwise statements.
* **construction** `NavierStokes.BaseForce.selected_exists_planePoint_residual_bounds`,
  `NavierStokes.BaseForce.selected_exists_residual_ge_of_pressure`,
  `NavierStokes.BaseForce.selected_force_unbounded_of_pressure`: the statements
  `exists_planePoint_residual_bounds`, `exists_residual_ge_of_pressure` and
  `force_unbounded_of_pressure` for the profile `SelectedPrimary` of the construction of
  Theorem 1.1, whose full true cone is a field of `NavierStokes.AnnularSlowBase.ProfileData`.

## Relations

* Used from the default library: the residual identity (5.41)
  `NavierStokes.AnnularSlowBase.residual_identity` and the bound
  `NavierStokes.AnnularSlowBase.error_jetRate` for its error.
* Used from `NavierStokes.Robustness.StressForce`, the first part of the split: the bounds
  `eventually_stressForce_ge` and `exists_stressForce_le` for the stress force, its angular
  component `angularComponent_stressForce_planePoint`, the radii of
  `exists_leadingDivergence_ne_zero` and `exists_angularDivergence_ne_zero`, the comparison
  `exists_divergencePair_sub_le`, and the chart `cartesianChart_planePoint` of a plane point.
* For the base pressure: `eventually_stressForce_ge` and `eventually_error_le` give
  `eventually_residual_ge`; with `eventually_residual_le` this gives
  `exists_planePoint_residual_bounds`, whose corollaries are `residual_unbounded`,
  `force_unbounded` and `exists_seq_residual_tendsto`.
* For every pressure: `exists_angularDivergence_ne_zero` and Rolle's theorem on each circle give
  `exists_residual_ge_of_pressure`, whose corollaries are `residual_unbounded_of_pressure` and
  `force_unbounded_of_pressure`. The radii of the two families of circles are not compared, so
  neither `exists_planePoint_residual_bounds` nor `exists_residual_ge_of_pressure` is a case of
  the other. The three `selected_` statements are the cases of the profile `SelectedPrimary`.
* Used later: `NavierStokesR3.ResidualLine.selected_unboundedForEveryPressure`
  (`residual_unbounded_of_pressure` for the selected profile),
  `NavierStokes.ForceClass.exists_region_residual_ge` (the lower bound on a region of
  space-time), `NavierStokes.Experiments.BandCut.exists_residual_ge` and
  `NavierStokes.Experiments.BandCut.residual_unbounded` (every velocity that agrees with the
  base velocity near the circles).

## What stays open

* These are statements about the base flow alone. Nothing here is about the flow of Theorem 1.1
  or about its force. Near the singular point and at viscosity one, that flow is the base flow
  plus the waves and the corrections of Sections 7 to 9, and all derivatives of its force
  vanish at the singular point (`NavierStokesR3.breakdown_refined`).
* Nothing is proved here for any other flow: a base flow from a profile without the cone condition,
  the base flow plus an axisymmetric correction, or a flow that keeps finitely many scales of
  waves. The file does not show that waves are the only way to remove the unbounded part.
* The pressure. The two-sided rate is for the pair `(u_B, p_B)` only. For another pressure `p`
  the file proves the lower bound at one point of each circle, and the point depends on `p`.
  It proves no upper bound and no bound at every angle for `(u_B, p)`. The pressure must be
  differentiable in space at the points of the circles; without this the gradient in the
  residual has no meaning. Nothing is assumed about the dependence of `p` on time.
* The constants `c`, `C`, `q₀`, the radius `X` and the numbers `‖leadingDivergence H v X‖` and
  `|(leadingDivergence H v X).1|` are not computed. They come from existence statements;
  the profile itself exists by choice.
* The bounds for the residual are at points of the plane `z = 0`; for them nothing is proved
  here at other points. The lower bound for `(u_B, p_B)` needs a radius where the weighted
  divergences of `T₀` are not both zero, and the lower bound for every pressure needs a radius
  where the angular one is not zero. On a full true cone one radius with both properties exists
  (`exists_angularDivergence_ne_zero` of `NavierStokes.Robustness.StressForce`), and the two
  files do not say which radii have these properties.
* The residual is `NavierStokes.ProblemStatement.navierStokesResidual`, at viscosity one, as in
  Proposition 5.5. For the rescaled base flow at `ν > 0`: `NavierStokes.Experiments.BaseGerm`.

## Implementation notes

The error bound is `NavierStokes.AnnularSlowBase.error_jetRate` for the error itself, without
derivatives, along the filter of the points `planePoint X θ q` with `q → 0` and `θ` in
`[0, 2π]`. No private lemma of the default library is used. The declarations are in the
namespace `NavierStokes.BaseForce`, which this file shares with
`NavierStokes.Robustness.StressForce`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections 2 and 2.2: the residual of the background alone becomes unbounded as `t ↑ 1`;
  Section 3.3: the scale `q^(-3/2-h)` of the radial stress divergence; Proposition 5.5: the
  residual identity (5.41) and the comparison (5.43); Theorem 4.6: the leading profile and its
  stress cone.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.BaseForce

open ProblemStatement SlowBorelBase AnnularSlowBase CorrectionInitialization

/-! ### Real identities -/

/-- `|b| ≤ |a| + |a - b|`. -/
private theorem abs_le_abs_add_abs_sub (a b : ℝ) : |b| ≤ |a| + |a - b| := by
  have h := abs_add_le a (-(a - b))
  rw [abs_neg] at h
  have he : a + -(a - b) = b := by ring
  rwa [he] at h

/-! ### Points of the plane `z = 0` -/

/-- The plane points depend continuously on the scale and the angle. -/
private theorem continuous_planePoint (X : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ planePoint X p.2 p.1) := by
  unfold planePoint AxisymmetricResidual.pack
  fun_prop

/-- At the scale zero every plane point is the singular point. -/
private theorem planePoint_at_zero (X θ : ℝ) : planePoint X θ 0 = ((1 : ℝ), (0 : Space)) := by
  simp [planePoint, AxisymmetricResidual.pack]

/-- For every angle the plane points tend to the singular point `(1, 0)` as `q` tends to
zero. -/
theorem tendsto_planePoint (X θ : ℝ) :
    Tendsto (planePoint X θ) (𝓝[>] 0) (𝓝 ((1 : ℝ), (0 : Space))) := by
  have hc : Continuous (planePoint X θ) :=
    (continuous_planePoint X).comp (continuous_id.prodMk continuous_const)
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [planePoint_at_zero] at h

/-- Every plane point is a plane point with an angle in `[0, 2π]`. -/
theorem exists_angle_Icc (X q θ : ℝ) :
    ∃ θ' ∈ Icc (0 : ℝ) (2 * Real.pi), planePoint X θ' q = planePoint X θ q := by
  have hper : Function.Periodic (fun φ : ℝ ↦ planePoint X φ q) (2 * Real.pi) := fun φ ↦ by
    simp only [planePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨θ', hθ', he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  exact ⟨θ', ⟨hθ'.1, hθ'.2.le⟩, he.symm⟩

/-- Every neighbourhood of the singular point contains the plane points of every angle, for all
small `q > 0`. -/
theorem eventually_planePoint_mem (X : ℝ) {U : Set SpaceTime}
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space))) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ, planePoint X θ q ∈ U := by
  have hK : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), θ),
      planePoint X z.2 z.1 ∈ U := fun θ _ ↦ by
    have hU' : U ∈ 𝓝 (planePoint X θ 0) := by
      rw [planePoint_at_zero]
      exact hU
    exact ((continuous_planePoint X).tendsto ((0 : ℝ), θ)).eventually_mem hU'
  have h := (isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun q θ ↦ planePoint X θ q ∈ U) hK).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [h] with q hq θ
  obtain ⟨θ', hθ', he⟩ := exists_angle_Icc X q θ
  rw [← he]
  exact hq θ' hθ'

/-- The plane points with a fixed radius `X` and an angle in `[0, 2π]`, as `q` tends to zero,
are a physical approach to the singular point with radial variable in `[0, X]`. -/
def planeApproach {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {X : ℝ} (hX : 0 ≤ X) :
    BaseResidual.PhysicalApproach
      (map (fun p : ℝ × ℝ ↦ planePoint X p.2 p.1)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓟 (Icc (0 : ℝ) (2 * Real.pi)))) h 0 X where
  carrier := (fun p : ℝ × ℝ ↦ planePoint X p.2 p.1) '' (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi))
  compact := (isCompact_Icc.prod isCompact_Icc).image (continuous_planePoint X)
  in_carrier := by
    rw [eventually_map]
    filter_upwards [prod_mem_prod (Ioc_mem_nhdsGT zero_lt_one) (mem_principal_self _)] with p hp
    exact mem_image_of_mem _ ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩
  past := by
    rw [eventually_map]
    filter_upwards [prod_mem_prod self_mem_nhdsWithin (mem_principal_self _)] with p hp
    exact sub_lt_self 1 hp.1
  radial := by
    rw [eventually_map]
    filter_upwards [prod_mem_prod self_mem_nhdsWithin (mem_principal_self _)] with p hp
    rw [cartesianChart_planePoint hh hh1 hX hp.1]
    exact ⟨hX, le_rfl⟩
  scale := by
    rw [tendsto_map'_iff]
    refine (tendsto_fst.mono_right nhdsWithin_le_nhds).congr' ?_
    filter_upwards [prod_mem_prod self_mem_nhdsWithin (mem_principal_self _)] with p hp
    simp only [Function.comp_apply, cartesianChart_planePoint hh hh1 hX hp.1]

/-! ### The angular component -/

/-- The angular component is additive. -/
private theorem angularComponent_add (θ : ℝ) (U V : Space) :
    angularComponent θ (U + V) = angularComponent θ U + angularComponent θ V := by
  simp only [angularComponent, PiLp.add_apply]
  ring

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **The error on the circles.** For `0 ≤ X ≤ X_b`, with `X_b` the terminal radius of the active
annulus, and every `n ≥ 0` the error `E_B` of the residual identity (5.41) at `planePoint X θ q`
is at most `C q ^ n` for all small `q > 0` and all angles `θ`. The constant depends on `n` and
is not computed.

Why it matters: on the circles the error of (5.41) is smaller than every power of `q`, so it
does not change the rate `q ^ (-(3/2 + h))` of the stress force.
Proof idea: `AnnularSlowBase.error_jetRate` along the plane points with `q → 0`, `θ ∈ [0, 2π]`. -/
theorem eventually_error_le (upper : ℝ) (B : ℕ) {X : ℝ} (hX : 0 ≤ X)
    (hXr : X ≤ NominalConeAssembly.activeRight W) (n : ℝ) (hn : 0 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      ‖AnnularSlowBase.error H v upper B (planePoint X θ q)‖ ≤ C * q ^ n := by
  obtain ⟨C, hC, hb⟩ := error_jetRate H v upper B
    (planeApproach F.data.h_pos F.data.h_lt_half hX) (hXr.trans (le_max_right _ _)) 0 n hn
  refine ⟨C, hC, ?_⟩
  rw [eventually_map, eventually_prod_principal_iff] at hb
  filter_upwards [hb, self_mem_nhdsWithin] with q hq hq0 θ
  obtain ⟨θ', hθ', he⟩ := exists_angle_Icc X q θ
  have h := hq θ' hθ'
  rw [← he]
  simpa only [norm_iteratedFDeriv_zero,
    cartesianChart_planePoint F.data.h_pos F.data.h_lt_half hX hq0] using h

/-- The residual identity (5.41) in norms: the residual differs from the stress force by at most
the error. -/
theorem residual_norm_bounds (upper : ℝ) (B : ℕ) (z : SpaceTime) :
    ‖AnnularSlowBase.stressForce H v upper B z‖ - ‖AnnularSlowBase.error H v upper B z‖ ≤
        ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
          (AnnularSlowBase.pressure H v upper B) z.1 z.2‖ ∧
      ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
          (AnnularSlowBase.pressure H v upper B) z.1 z.2‖ ≤
        ‖AnnularSlowBase.stressForce H v upper B z‖ + ‖AnnularSlowBase.error H v upper B z‖ := by
  rw [residual_identity H v upper B z]
  have h := norm_add_le
    (AnnularSlowBase.stressForce H v upper B z + AnnularSlowBase.error H v upper B z)
    (-AnnularSlowBase.error H v upper B z)
  rw [add_neg_cancel_right, norm_neg] at h
  exact ⟨by linarith, norm_add_le _ _⟩

/-- **The residual on the circles, from below.** For `X` in the active annulus with
`leadingDivergence H v X ≠ 0` the Navier–Stokes residual of the base flow `(u_B, p_B)` at
`planePoint X θ q` is at least `‖leadingDivergence H v X‖ / 4` times `q ^ (-(3/2 + h))` for all
small `q > 0` and all angles `θ`.

Why it matters: it is the lower half of the two-sided rate of the residual of `(u_B, p_B)`.
Proof idea: `residual_norm_bounds` with `eventually_stressForce_ge`; the error is bounded
(`eventually_error_le`), hence smaller for small `q`. -/
theorem eventually_residual_ge (upper : ℝ) (B : ℕ) {X : ℝ}
    (hX : X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W))
    (hL : leadingDivergence H v X ≠ 0) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      ‖leadingDivergence H v X‖ / 4 * q ^ (-(3 / 2 + F.data.h)) ≤
        ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
          (AnnularSlowBase.pressure H v upper B) (planePoint X θ q).1 (planePoint X θ q).2‖ := by
  have hX0 : 0 < X := (NominalConeAssembly.activeLeft_pos W).trans hX.1
  obtain ⟨C, -, herr⟩ := eventually_error_le H v upper B hX0.le hX.2.le 0 le_rfl
  have hLpos : 0 < ‖leadingDivergence H v X‖ := norm_pos_iff.2 hL
  have hr : -(3 / 2 + F.data.h) < 0 := by linarith [F.data.h_pos]
  have h2 : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      C ≤ ‖leadingDivergence H v X‖ / 4 * q ^ (-(3 / 2 + F.data.h)) :=
    ((tendsto_rpow_neg_nhdsGT_zero hr).const_mul_atTop
      (div_pos hLpos (by norm_num))).eventually_ge_atTop C
  filter_upwards [eventually_stressForce_ge H v upper B hX hL, h2, herr] with q hq1 hq2 hq3 θ
  have hq3' := hq3 θ
  rw [Real.rpow_zero, mul_one] at hq3'
  have hres := (residual_norm_bounds H v upper B (planePoint X θ q)).1
  linarith [hq1 θ]

/-- **The residual on the circles, from above.** For `X` in the active annulus there is `C` such
that the Navier–Stokes residual of the base flow `(u_B, p_B)` at `planePoint X θ q` is at most
`C q ^ (-(3/2 + h))` for all small `q > 0` and all angles `θ`.

Why it matters: it is the upper half of the two-sided rate of the residual of `(u_B, p_B)`.
Proof idea: `exists_stressForce_le`, `eventually_error_le` and `1 ≤ q ^ (-(3/2 + h))`. -/
theorem eventually_residual_le (upper : ℝ) (B : ℕ) {X : ℝ}
    (hX : X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
        (AnnularSlowBase.pressure H v upper B) (planePoint X θ q).1 (planePoint X θ q).2‖ ≤
        C * q ^ (-(3 / 2 + F.data.h)) := by
  have hX0 : 0 < X := (NominalConeAssembly.activeLeft_pos W).trans hX.1
  obtain ⟨C₁, -, hforce⟩ := exists_stressForce_le H v upper B hX
  obtain ⟨C₂, hC₂, herr⟩ := eventually_error_le H v upper B hX0.le hX.2.le 0 le_rfl
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [herr, Ioc_mem_nhdsGT zero_lt_one] with q hq1 hq2 θ
  have hq1' := hq1 θ
  rw [Real.rpow_zero, mul_one] at hq1'
  have hE : 1 ≤ q ^ (-(3 / 2 + F.data.h)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq2.1 hq2.2 (by linarith [F.data.h_pos])
  have h1 := hforce q hq2.1 hq2.2 θ
  have h2 := (residual_norm_bounds H v upper B (planePoint X θ q)).2
  have h3 := mul_le_mul_of_nonneg_left hE hC₂
  linarith

/-- **The residual of the base flow on shrinking circles.** On a full true cone there are a
radius `X` in the active annulus, `c > 0`, `C` and `q₀ > 0` such that for every `0 < q ≤ q₀` and
every angle `θ` the norm of the Navier–Stokes residual of the base flow `(u_B, p_B)` at
`planePoint X θ q` lies between `c q ^ (-(3/2 + h))` and `C q ^ (-(3/2 + h))`. This is a
statement about the base flow alone, with its pressure `p_B` and at viscosity one. The constants
and the radius are not computed.

Why it matters: the vortex alone, without the waves, needs a force of the size
`q ^ (-(3/2 + h)) = (1 - t) ^ (-(3/2 + h))` on circles that shrink to the singular point. This
is the statement of Section 2 of the paper with the rate of its Section 3.3.
Proof idea: at the radius of `exists_leadingDivergence_ne_zero` the bounds
`eventually_residual_ge` and `eventually_residual_le` hold for all small `q`. -/
@[answers force truncation : family]
theorem exists_planePoint_residual_bounds (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ c C : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ θ : ℝ,
        c * q ^ (-(3 / 2 + F.data.h)) ≤
          ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
            (AnnularSlowBase.pressure H v upper B) (planePoint X θ q).1 (planePoint X θ q).2‖ ∧
        ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
            (AnnularSlowBase.pressure H v upper B) (planePoint X θ q).1 (planePoint X θ q).2‖ ≤
          C * q ^ (-(3 / 2 + F.data.h)) := by
  obtain ⟨X, hX, hL⟩ := exists_leadingDivergence_ne_zero H v hcone
  obtain ⟨C, hC⟩ := eventually_residual_le H v upper B hX
  obtain ⟨q₀, hq₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((eventually_residual_ge H v upper B hX hL).and hC)
  exact ⟨X, hX, ‖leadingDivergence H v X‖ / 4, C, div_pos (norm_pos_iff.2 hL) (by norm_num), q₀,
    hq₀, fun q hq hq' θ ↦ ⟨(hsub ⟨hq, hq'⟩).1 θ, (hsub ⟨hq, hq'⟩).2 θ⟩⟩

/-- **The residual of the base flow is not bounded near the singular point.** On a full true
cone, for every bound `M` and every neighbourhood `U` of the singular point `(1, 0)` there is a
point of `U` with `t < 1` where the Navier–Stokes residual of the base flow `(u_B, p_B)` exceeds
`M`. The paper states this in Section 2.

Why it matters: it is the statement of the paper in a pointwise form, without the rate.
Proof idea: the lower bound of `exists_planePoint_residual_bounds` tends to infinity as `q → 0`. -/
theorem residual_unbounded (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ)
    (M : ℝ) {U : Set SpaceTime} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space))) :
    ∃ z ∈ U, z.1 < 1 ∧
      M < ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
        (AnnularSlowBase.pressure H v upper B) z.1 z.2‖ := by
  obtain ⟨X, -, c, _, hc, q₀, hq₀, hb⟩ := exists_planePoint_residual_bounds H v hcone upper B
  have hr : -(3 / 2 + F.data.h) < 0 := by linarith [F.data.h_pos]
  have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), M < c * q ^ (-(3 / 2 + F.data.h)) :=
    ((tendsto_rpow_neg_nhdsGT_zero hr).const_mul_atTop hc).eventually_gt_atTop M
  have h2 : ∀ᶠ q in 𝓝[>] (0 : ℝ), q ∈ Ioc 0 q₀ := Ioc_mem_nhdsGT hq₀
  obtain ⟨q, hqU, hqM, hq⟩ :=
    (((tendsto_planePoint X 0).eventually_mem hU).and (h1.and h2)).exists
  exact ⟨planePoint X 0 q, hqU, sub_lt_self 1 hq.1, hqM.trans_le (hb q hq.1 hq.2 0).1⟩

/-- **No bounded force for the base flow with its pressure.** On a full true cone, if a force
`f` equals the Navier–Stokes residual of the base flow `(u_B, p_B)` at the points with `t < 1`
of a neighbourhood `U` of the singular point `(1, 0)`, then `f` exceeds every bound `M` at such
a point. This is `residual_unbounded` for a function that equals the residual. The pressure is
`p_B`; `force_unbounded_of_pressure` is the statement for every pressure.

Why it matters: no bounded force sustains `(u_B, p_B)` up to the singular time. -/
theorem force_unbounded (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ)
    {f : VelocityField} {U : Set SpaceTime} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hf : ∀ z ∈ U, z.1 < 1 → navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) z.1 z.2 = f z) (M : ℝ) :
    ∃ z ∈ U, z.1 < 1 ∧ M < ‖f z‖ := by
  obtain ⟨z, hz, ht, hM⟩ := residual_unbounded H v hcone upper B M hU
  exact ⟨z, hz, ht, by rwa [← hf z hz ht]⟩

/-- **The residual of the base flow tends to infinity along a sequence.** On a full true cone
there is a sequence of space-time points with `t < 1` that tends to the singular point `(1, 0)`
and along which the norm of the Navier–Stokes residual of the base flow `(u_B, p_B)` tends to
infinity.

Why it matters: it is `residual_unbounded` as a limit along a sequence of points.
Proof idea: the points `planePoint X 0 (1 / (n + 1))` and `exists_planePoint_residual_bounds`. -/
theorem exists_seq_residual_tendsto (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) :
    ∃ z : ℕ → SpaceTime, (∀ n, (z n).1 < 1) ∧
      Tendsto z atTop (𝓝 ((1 : ℝ), (0 : Space))) ∧
      Tendsto (fun n ↦ ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
        (AnnularSlowBase.pressure H v upper B) (z n).1 (z n).2‖) atTop atTop := by
  obtain ⟨X, -, c, _, hc, q₀, hq₀, hb⟩ := exists_planePoint_residual_bounds H v hcone upper B
  have hr : -(3 / 2 + F.data.h) < 0 := by linarith [F.data.h_pos]
  have hq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun _ ↦ mem_Ioi.2 Nat.one_div_pos_of_nat⟩
  have hres : Tendsto (fun q : ℝ ↦ ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) (planePoint X 0 q).1 (planePoint X 0 q).2‖)
      (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_neg_nhdsGT_zero hr).const_mul_atTop hc)
    filter_upwards [Ioc_mem_nhdsGT hq₀] with q hq
    exact (hb q hq.1 hq.2 0).1
  exact ⟨fun n ↦ planePoint X 0 (1 / ((n : ℝ) + 1)),
    fun _ ↦ sub_lt_self 1 Nat.one_div_pos_of_nat, (tendsto_planePoint X 0).comp hq,
    hres.comp hq⟩

/-! ### Every pressure -/

/-- Component `i` of the pressure gradient is the derivative of the pressure in the direction of
the coordinate vector `i`. -/
theorem pressureGradient_apply (p : PressureField) (t : ℝ) (x : Space) (i : Fin 3) :
    pressureGradient p t x i = fderiv ℝ (fun y : Space ↦ p (t, y)) x (coordinateVector i) := by
  unfold pressureGradient
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [coordinateVector]

/-- The angular component of the pressure gradient is the derivative of the pressure in the
direction `e_θ = (-sin θ, cos θ, 0)`. -/
private theorem angularComponent_pressureGradient (p : PressureField) (t : ℝ) (x : Space)
    (θ : ℝ) :
    angularComponent θ (pressureGradient p t x) =
      fderiv ℝ (fun y : Space ↦ p (t, y)) x
        (AxisymmetricResidual.pack (-Real.sin θ) (Real.cos θ) 0) := by
  have hv : AxisymmetricResidual.pack (-Real.sin θ) (Real.cos θ) 0 =
      (-Real.sin θ) • coordinateVector 0 + Real.cos θ • coordinateVector 1 := by
    rw [AxisymmetricResidual.pack, zero_smul, add_zero]
  rw [angularComponent, pressureGradient_apply, pressureGradient_apply, hv,
    ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    smul_eq_mul, smul_eq_mul]

/-- If the pressure gradients of two pressures have the same angular component at a point, so
do the Navier–Stokes residuals of one velocity with the two pressures. -/
private theorem angularComponent_residual_eq (u : VelocityField) (p p' : PressureField) (t : ℝ)
    (x : Space) (θ : ℝ)
    (h : angularComponent θ (pressureGradient p t x) =
      angularComponent θ (pressureGradient p' t x)) :
    angularComponent θ (navierStokesResidual u p t x) =
      angularComponent θ (navierStokesResidual u p' t x) := by
  rw [navierStokesResidual, navierStokesResidual, angularComponent_add, angularComponent_add, h]

/-- When the angle varies, the plane point moves in the direction `e_θ = (-sin θ, cos θ, 0)`
with speed `√(2 q X)`. -/
private theorem hasDerivAt_planePoint (X q θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ (planePoint X φ q).2)
      (Real.sqrt (2 * (q * X)) • AxisymmetricResidual.pack (-Real.sin θ) (Real.cos θ) 0) θ := by
  have hc := (Real.hasDerivAt_cos θ).const_mul (Real.sqrt (2 * (q * X)))
  have hs := (Real.hasDerivAt_sin θ).const_mul (Real.sqrt (2 * (q * X)))
  have h := ((hc.smul_const (coordinateVector 0)).add (hs.smul_const (coordinateVector 1))).add
    (hasDerivAt_const θ ((0 : ℝ) • coordinateVector 2))
  have he : (Real.sqrt (2 * (q * X)) * -Real.sin θ) • coordinateVector 0 +
      (Real.sqrt (2 * (q * X)) * Real.cos θ) • coordinateVector 1 + 0 =
      Real.sqrt (2 * (q * X)) • AxisymmetricResidual.pack (-Real.sin θ) (Real.cos θ) 0 := by
    simp only [AxisymmetricResidual.pack, smul_add, smul_smul, zero_smul, add_zero]
  exact h.congr_deriv he

/-- **An angle at which the pressure does not matter.** Let `0 < X`, `0 < q`, and let the
pressure `p` be differentiable in space at every point `planePoint X θ q` of the circle. Then
there is an angle `θ` at which the pressure gradients of `p` and of the base pressure `p_B` have
the same angular component: `p - p_B` is periodic along the circle, so its derivative in the
angle vanishes somewhere (Rolle's theorem). -/
private theorem exists_angle_pressureGradient (upper : ℝ) (B : ℕ) {X q : ℝ} (hX : 0 < X)
    (hq : 0 < q) (p : PressureField)
    (hp : ∀ θ : ℝ, DifferentiableAt ℝ (fun y : Space ↦ p (1 - q, y)) (planePoint X θ q).2) :
    ∃ θ : ℝ, angularComponent θ (pressureGradient p (1 - q) (planePoint X θ q).2) =
      angularComponent θ (pressureGradient (AnnularSlowBase.pressure H v upper B) (1 - q)
        (planePoint X θ q).2) := by
  have hr : Real.sqrt (2 * (q * X)) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos two_pos (mul_pos hq hX))).ne'
  have hB : ∀ θ : ℝ, DifferentiableAt ℝ
      (fun y : Space ↦ AnnularSlowBase.pressure H v upper B (1 - q, y)) (planePoint X θ q).2 :=
    fun θ ↦ by
      have hmem : ((1 - q, (planePoint X θ q).2) : SpaceTime) ∈ BaseResidual.past :=
        ⟨sub_lt_self 1 hq, mem_univ _⟩
      have hd : DifferentiableAt ℝ (AnnularSlowBase.pressure H v upper B)
          (1 - q, (planePoint X θ q).2) :=
        ((pressure_smooth H v upper B).contDiffAt
          (BaseResidual.past_isOpen.mem_nhds hmem)).differentiableAt (by simp)
      exact hd.comp (planePoint X θ q).2
        ((differentiableAt_const (1 - q)).prodMk differentiableAt_id)
  have hg : ∀ θ : ℝ, HasDerivAt
      (fun φ : ℝ ↦ p (1 - q, (planePoint X φ q).2) -
        AnnularSlowBase.pressure H v upper B (1 - q, (planePoint X φ q).2))
      (fderiv ℝ (fun y : Space ↦ p (1 - q, y)) (planePoint X θ q).2
          (Real.sqrt (2 * (q * X)) • AxisymmetricResidual.pack (-Real.sin θ) (Real.cos θ) 0) -
        fderiv ℝ (fun y : Space ↦ AnnularSlowBase.pressure H v upper B (1 - q, y))
          (planePoint X θ q).2
          (Real.sqrt (2 * (q * X)) • AxisymmetricResidual.pack (-Real.sin θ) (Real.cos θ) 0))
      θ := fun θ ↦
    ((hp θ).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_planePoint X q θ)).sub
      ((hB θ).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_planePoint X q θ))
  have hend : p (1 - q, (planePoint X 0 q).2) -
      AnnularSlowBase.pressure H v upper B (1 - q, (planePoint X 0 q).2) =
      p (1 - q, (planePoint X (2 * Real.pi) q).2) -
        AnnularSlowBase.pressure H v upper B (1 - q, (planePoint X (2 * Real.pi) q).2) := by
    have he : planePoint X (2 * Real.pi) q = planePoint X 0 q := by
      simp only [planePoint, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    rw [he]
  have key : ∃ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      fderiv ℝ (fun y : Space ↦ p (1 - q, y)) (planePoint X θ q).2
          (Real.sqrt (2 * (q * X)) • AxisymmetricResidual.pack (-Real.sin θ) (Real.cos θ) 0) -
        fderiv ℝ (fun y : Space ↦ AnnularSlowBase.pressure H v upper B (1 - q, y))
          (planePoint X θ q).2
          (Real.sqrt (2 * (q * X)) • AxisymmetricResidual.pack (-Real.sin θ) (Real.cos θ) 0) =
        0 :=
    exists_hasDerivAt_eq_zero Real.two_pi_pos
      (fun φ _ ↦ (hg φ).continuousAt.continuousWithinAt) hend (fun φ _ ↦ hg φ)
  obtain ⟨θ, -, hθ⟩ := key
  refine ⟨θ, ?_⟩
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, ← smul_sub, smul_eq_mul,
    mul_eq_zero] at hθ
  rw [angularComponent_pressureGradient, angularComponent_pressureGradient]
  exact sub_eq_zero.1 (hθ.resolve_left hr)

/-- **Every pressure: a lower bound on each circle.** On a full true cone there are a radius `X`
in the active annulus, `c > 0` and `q₀ > 0` such that for every pressure `p` and every
`0 < q ≤ q₀`: if `p` is differentiable in space at every point `planePoint X θ q` of the circle,
then there is an angle `θ` such that the angular component of the Navier–Stokes residual of the
base velocity `u_B` with the pressure `p` at `planePoint X θ q` is at least
`c q ^ (-(3/2 + h))` in absolute value. The norm of that residual is then at least as large
(`abs_angularComponent_le`). The constants and the radius do not depend on the pressure and are
not computed; the angle depends on the pressure. Viscosity one. This is a lower bound only.

Why it matters: a change of the pressure does not remove the unbounded part. For every pressure
that is differentiable in space the base velocity needs, somewhere on each small circle, a
force of size at least `c q ^ (-(3/2 + h))`, with `c` independent of the pressure.
Proof idea: on a circle `p - p_B` is periodic in the angle, so its derivative in the angle
vanishes at some angle (Rolle's theorem). There the angular component of the residual is that
of `(u_B, p_B)`: minus `q ^ (-(3/2 + h))` times the angular weighted divergence of `T̂ (q, ·)`,
which `exists_angularDivergence_ne_zero` and (5.43) bound below, plus a bounded error. -/
@[answers force truncation : family]
theorem exists_residual_ge_of_pressure (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ (p : PressureField) (q : ℝ), 0 < q → q ≤ q₀ →
        (∀ θ : ℝ, DifferentiableAt ℝ (fun y : Space ↦ p (1 - q, y)) (planePoint X θ q).2) →
        ∃ θ : ℝ, c * q ^ (-(3 / 2 + F.data.h)) ≤
          |angularComponent θ (navierStokesResidual (AnnularSlowBase.velocity H v upper B) p
            (planePoint X θ q).1 (planePoint X θ q).2)| := by
  -- A radius where the angular weighted divergence of the leading stress is not zero.
  obtain ⟨X, hX, hL⟩ := exists_angularDivergence_ne_zero H v hcone
  have hX0 : 0 < X := (NominalConeAssembly.activeLeft_pos W).trans hX.1
  obtain ⟨K, -, hK⟩ := exists_divergencePair_sub_le H v upper B hX
  obtain ⟨C, -, herr⟩ := eventually_error_le H v upper B hX0.le hX.2.le 0 le_rfl
  have hLpos : 0 < |(leadingDivergence H v X).1| := abs_pos.2 hL
  have hr : -(3 / 2 + F.data.h) < 0 := by linarith [F.data.h_pos]
  -- For small `q` the comparison error and the error of (5.41) are small against the main term.
  have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), K * q ^ F.data.h ≤ |(leadingDivergence H v X).1| / 2 := by
    have hz : Tendsto (fun q : ℝ ↦ q ^ F.data.h) (𝓝 0) (𝓝 (0 ^ F.data.h)) :=
      (Real.continuousAt_rpow_const 0 F.data.h (Or.inr F.data.h_pos.le)).tendsto
    rw [Real.zero_rpow F.data.h_pos.ne'] at hz
    have ht := (hz.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul K
    rw [mul_zero] at ht
    exact ht.eventually_le_const (half_pos hLpos)
  have h2 : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      C ≤ |(leadingDivergence H v X).1| / 4 * q ^ (-(3 / 2 + F.data.h)) :=
    ((tendsto_rpow_neg_nhdsGT_zero hr).const_mul_atTop
      (div_pos hLpos (by norm_num))).eventually_ge_atTop C
  obtain ⟨q₀, hq₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (h1.and (h2.and (herr.and (Ioc_mem_nhdsGT zero_lt_one))))
  refine ⟨X, hX, |(leadingDivergence H v X).1| / 4, div_pos hLpos (by norm_num), q₀, hq₀,
    fun p q hq hq' hp ↦ ?_⟩
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hsub ⟨hq, hq'⟩
  -- An angle at which the gradients of `p` and of `p_B` have the same angular component.
  obtain ⟨θ, hθ⟩ := exists_angle_pressureGradient H v upper B hX0 hq p hp
  refine ⟨θ, ?_⟩
  have hE : 0 < q ^ (-(3 / 2 + F.data.h)) := Real.rpow_pos_of_pos hq _
  -- There the angular component of the residual is that of `(u_B, p_B)`: stress force plus error.
  have hres : angularComponent θ (navierStokesResidual (AnnularSlowBase.velocity H v upper B) p
      (planePoint X θ q).1 (planePoint X θ q).2) =
      -(q ^ (-(3 / 2 + F.data.h)) *
        (divergencePair X (normalizedStress H v upper B (q, (X, 0)))
          (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0)))).1) +
        angularComponent θ (AnnularSlowBase.error H v upper B (planePoint X θ q)) := by
    have h := angularComponent_residual_eq (AnnularSlowBase.velocity H v upper B) p
      (AnnularSlowBase.pressure H v upper B) (1 - q) (planePoint X θ q).2 θ hθ
    have hid : navierStokesResidual (AnnularSlowBase.velocity H v upper B)
        (AnnularSlowBase.pressure H v upper B) (1 - q) (planePoint X θ q).2 =
        AnnularSlowBase.stressForce H v upper B (planePoint X θ q) +
          AnnularSlowBase.error H v upper B (planePoint X θ q) :=
      residual_identity H v upper B (planePoint X θ q)
    rw [hid, angularComponent_add,
      angularComponent_stressForce_planePoint H v upper B hX0 hq θ] at h
    exact h
  rw [hres]
  have hd : |(leadingDivergence H v X).1| - K * q ^ F.data.h ≤
      |(divergencePair X (normalizedStress H v upper B (q, (X, 0)))
        (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0)))).1| := by
    have h := (norm_fst_le _).trans (hK q hq hq4.2)
    rw [Prod.fst_sub, Real.norm_eq_abs] at h
    linarith [abs_le_abs_add_abs_sub
      (divergencePair X (normalizedStress H v upper B (q, (X, 0)))
        (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0)))).1
      (leadingDivergence H v X).1]
  have herr' : |angularComponent θ (AnnularSlowBase.error H v upper B (planePoint X θ q))| ≤
      C := by
    have h := hq3 θ
    rw [Real.rpow_zero, mul_one] at h
    exact (abs_angularComponent_le _ _).trans h
  have key := abs_sub_abs_le_abs_add
    (-(q ^ (-(3 / 2 + F.data.h)) *
      (divergencePair X (normalizedStress H v upper B (q, (X, 0)))
        (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0)))).1))
    (angularComponent θ (AnnularSlowBase.error H v upper B (planePoint X θ q)))
  rw [abs_neg, abs_mul, abs_of_pos hE] at key
  have hmul := mul_le_mul_of_nonneg_left hd hE.le
  have hmul' := mul_le_mul_of_nonneg_left hq1 hE.le
  linarith

/-- **For every pressure that is differentiable in space, the residual of the base velocity is
not bounded near the singular point.** On a full true cone, let `p` be a pressure that is
differentiable in space at the points with `t < 1` of a neighbourhood `U` of the singular point
`(1, 0)`. Then for every bound
`M` there is a point of `U` with `t < 1` where the Navier–Stokes residual of the base velocity
`u_B` with the pressure `p` exceeds `M`. Nothing is assumed about the dependence of `p` on
time. Viscosity one. This is a pointwise statement, not a statement about a Lebesgue class.

Why it matters: the vortex alone has no bounded force near the singular point, whatever the
pressure. A bounded force there needs a velocity other than the base velocity; the file does
not show that the waves of the construction are the only way to get one.
Proof idea: for small `q` the whole circle of scale `q` lies in the neighbourhood, and
`exists_residual_ge_of_pressure` gives a point of it where the norm of the residual is at least
`c q ^ (-(3/2 + h))`. -/
@[answers force : family]
theorem residual_unbounded_of_pressure (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) (p : PressureField) {U : Set SpaceTime}
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hp : ∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2) (M : ℝ) :
    ∃ z ∈ U, z.1 < 1 ∧
      M < ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B) p z.1 z.2‖ := by
  obtain ⟨X, -, c, hc, q₀, hq₀, hb⟩ := exists_residual_ge_of_pressure H v hcone upper B
  have hr : -(3 / 2 + F.data.h) < 0 := by linarith [F.data.h_pos]
  have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), M < c * q ^ (-(3 / 2 + F.data.h)) :=
    ((tendsto_rpow_neg_nhdsGT_zero hr).const_mul_atTop hc).eventually_gt_atTop M
  have h2 : ∀ᶠ q in 𝓝[>] (0 : ℝ), q ∈ Ioc 0 q₀ := Ioc_mem_nhdsGT hq₀
  obtain ⟨q, hqU, hqM, hq⟩ := ((eventually_planePoint_mem X hU).and (h1.and h2)).exists
  obtain ⟨θ, hθ⟩ := hb p q hq.1 hq.2
    fun θ ↦ hp (planePoint X θ q) (hqU θ) (sub_lt_self 1 hq.1)
  exact ⟨planePoint X θ q, hqU θ, sub_lt_self 1 hq.1,
    hqM.trans_le (hθ.trans (abs_angularComponent_le _ _))⟩

/-- **No bounded force for the base velocity, whatever the pressure.** On a full true cone, let
`p` be a pressure that is differentiable in space at the points with `t < 1` of a neighbourhood
`U` of the singular point `(1, 0)`. If a force `f` equals the Navier–Stokes residual of the base
velocity `u_B` with the pressure `p` at these points, then `f` exceeds every bound `M` at one
of them. This is `residual_unbounded_of_pressure` for a function that equals the residual.

Why it matters: for the base velocity no pressure gives a force that is bounded there. -/
theorem force_unbounded_of_pressure (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) (p : PressureField) {f : VelocityField} {U : Set SpaceTime}
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hp : ∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : ∀ z ∈ U, z.1 < 1 →
      navierStokesResidual (AnnularSlowBase.velocity H v upper B) p z.1 z.2 = f z) (M : ℝ) :
    ∃ z ∈ U, z.1 < 1 ∧ M < ‖f z‖ := by
  obtain ⟨z, hz, ht, hM⟩ := residual_unbounded_of_pressure H v hcone upper B p hU hp M
  exact ⟨z, hz, ht, by rwa [← hf z hz ht]⟩

end Base

/-! ### The profile of the construction -/

/-- **The base flow of the construction on shrinking circles.** The two-sided bound
`exists_planePoint_residual_bounds` for the profile `SelectedPrimary` of the construction of
Theorem 1.1, with `upper = SelectedPrimary.upper` and every `B` (the construction uses
`B = SelectedCandidateConstruction.selectedBudget`): there are a radius `X` in the active
annulus, `c > 0`, `C` and `q₀ > 0` such that for `0 < q ≤ q₀` and every angle `θ` the
Navier–Stokes residual of the base flow alone, with its pressure, lies between
`c q ^ (-(3/2 + h))` and `C q ^ (-(3/2 + h))` at `planePoint X θ q`. This is not a statement
about the flow of Theorem 1.1 or about its force. The constants are not computed.

Why it matters: the selected profile has a full true cone (its field `fullTrueCone`, which is
the proof), so for the base flow of the constructed flow the two-sided rate has no hypothesis. -/
theorem selected_exists_planePoint_residual_bounds (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal),
      ∃ c C : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ θ : ℝ,
        c * q ^ (-(3 / 2 + SelectedPrimary.h)) ≤
          ‖navierStokesResidual
            (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B)
            (AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B) (planePoint X θ q).1 (planePoint X θ q).2‖ ∧
        ‖navierStokesResidual
            (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B)
            (AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B) (planePoint X θ q).1 (planePoint X θ q).2‖ ≤
          C * q ^ (-(3 / 2 + SelectedPrimary.h)) :=
  exists_planePoint_residual_bounds SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

/-- **The base velocity of the construction with every pressure.** The lower bound
`exists_residual_ge_of_pressure` for the profile `SelectedPrimary` of the construction of
Theorem 1.1, with `upper = SelectedPrimary.upper` and every `B` (the construction uses
`B = SelectedCandidateConstruction.selectedBudget`): there are a radius `X` in the active
annulus, `c > 0` and `q₀ > 0` such that for every pressure `p` and every `0 < q ≤ q₀`: if `p` is
differentiable in space at every point `planePoint X θ q` of the circle, then there is an angle
`θ` such that the angular component of the Navier–Stokes residual of the base velocity with the
pressure `p` at `planePoint X θ q` is at least `c q ^ (-(3/2 + h))` in absolute value. The
constants and the radius do not depend on the pressure and are not computed. This is not a
statement about the flow of Theorem 1.1 or about its force. Viscosity one.

Why it matters: for the vortex of the constructed flow, without its waves, the lower bound for
every pressure has no hypothesis. Proof idea: the field `fullTrueCone` of the selected profile. -/
theorem selected_exists_residual_ge_of_pressure (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal),
      ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ (p : PressureField) (q : ℝ), 0 < q → q ≤ q₀ →
        (∀ θ : ℝ, DifferentiableAt ℝ (fun y : Space ↦ p (1 - q, y)) (planePoint X θ q).2) →
        ∃ θ : ℝ, c * q ^ (-(3 / 2 + SelectedPrimary.h)) ≤
          |angularComponent θ (navierStokesResidual
            (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B) p (planePoint X θ q).1 (planePoint X θ q).2)| :=
  exists_residual_ge_of_pressure SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

/-- **No bounded force for the base velocity of the construction, whatever the pressure.** Let
`p` be a pressure that is differentiable in space at the points with `t < 1` of a neighbourhood
`U` of the singular point `(1, 0)`. If a force `f` equals, at these points, the Navier–Stokes
residual of the base velocity of the profile `SelectedPrimary` (with
`upper = SelectedPrimary.upper` and any `B`; the construction uses
`B = SelectedCandidateConstruction.selectedBudget`) with the pressure `p`, then `f` exceeds
every bound `M` at one of them. This is not a statement about the flow of Theorem 1.1 or about
its force. Viscosity one.

Why it matters: the vortex of the constructed flow alone has no bounded force near the singular
point, for every pressure that is differentiable in space. Proof idea: the field `fullTrueCone`
of the selected profile. -/
theorem selected_force_unbounded_of_pressure (B : ℕ) (p : PressureField) {f : VelocityField}
    {U : Set SpaceTime} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hp : ∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : ∀ z ∈ U, z.1 < 1 → navierStokesResidual
      (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B) p z.1 z.2 = f z) (M : ℝ) :
    ∃ z ∈ U, z.1 < 1 ∧ M < ‖f z‖ :=
  force_unbounded_of_pressure SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B p hU hp hf M

end NavierStokes.BaseForce
