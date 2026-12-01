/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.Statements
public import EulerBlowup.Boundary.Support
public import PDE.Analysis.ODE.Flow.Basic
public import PDE.Analysis.ODE.SublinearGrowth
import PDE.Fluid.Boussinesq.HalfPlane.Lagrangian

/-!
# Supports carried by the particles of the rescaled Euler system

## Motivation

The temperature and the vorticity of the rescaled Euler system are transported with a linear
growth rate and, for the vorticity, a source. If they vanish outside a disk at the initial
time, in which region can they be nonzero later? The answer is the region that the particles
of the initial support reach (the support of the rescaled solution, used in the bootstrap,
step 4 of the Euler outline; question `bb-euler`).

## The idea

For a solution of the rescaled system (6.13) (`IsRescaledSolutionOn`), the particles move by the
transport field `c_l(t) x + u(x, t)` (`transportField`), which is tangent to the wall `y = 0`
because the stream function vanishes there. The rescaled velocity carries the coefficient
`C_l / r`, read as zero on the axis `r = 0`, which is not continuous across the axis. So the
particles are moved by an extension `v` of the transport field from a disk of radius
`ρ₂ / C_l(t)` around the support. Under the hypotheses `IsSupportControlled` (a continuous rate
`c_l ≥ c₀ > 0`, bounded rates `c_ω`, `c_θ`, fields vanishing outside the disk of radius
`ρ₁ / C_l(t)`, `ρ₁ < ρ₂ ≤ 1`, and a jointly continuous, uniformly Lipschitz, tangent `v` with
`‖v(t, x)‖ ≤ c_l(t) ‖x‖ + A (1 + ‖x‖)^(1-δ)` on the closed upper half-plane), a particle
starting at `|x| ≤ S̊(0)` stays where
`1 + |x| ≤ exp (∫₀ᵗ c_l) ((1 + S̊(0))^δ + A / c₀)^(1/δ)`
(`PDE.Analysis.ODE.one_add_norm_le_sublinearBound` with
`PDE.Analysis.ODE.sublinearBound_le_of_le_rate`), and the fields vanish outside this region
(`eq_zero_of_lt_norm`).

A point outside the region at time `t` has a label outside the initial support. Along its
trajectory `θ` solves `g' = c_θ g`: where the particle is in the rescaled domain this is the
temperature equation, and elsewhere the particle is beyond the support radius, with a margin,
so the fields vanish near it. So `θ = 0` along every such trajectory, hence on the image of an
open set of labels, which is open; the source `θ_x / r⁴` of the vorticity equation therefore
vanishes along the trajectory, and `ω' = c_ω ω` gives `ω = 0`. Points of the wall are limits of
interior points.

## Main results

* `transportField`: the field `c_l(t) x + u(x, t)` that moves the particles (definition).
* `IsSupportControlled`: the hypotheses of the support control, with a particle field `v` that
  extends the transport field from a neighbourhood of the support (definition).
* `eq_zero_of_sublinearBound_lt`: if the fields vanish at time `0` on the closed upper
  half-plane outside the disk of radius `R`, they vanish at time `t` where
  `sublinearBound c_l A δ R t < 1 + ‖x‖` (**all** solutions of the rescaled system on `[0, T)`
  with the hypotheses `IsSupportControlled`, `c₀ > 0`, `A ≥ 0`, `δ > 0`).
* `eq_zero_of_lt_norm`: the case `R = S̊(0)` with the bound for a rate `c_l ≥ c₀`: the fields
  vanish outside the region reached by the initial support (the same scope).
* `eq_zero_of_supportRadius_lt_norm`: the initial fields vanish on the closed upper half-plane
  outside the disk of radius `S̊(0)` (**all** solutions on `[0, T)`, `T > 0`).
* `IsRescaledSolutionOn.eq_zero_of_supportSize_lt_norm`,
  `IsRescaledSolutionOn.eq_zero_of_scale_mul_lt`: the fields vanish on the closed upper
  half-plane beyond the support size `S(t)`, and beyond `ρ / C_l(t)` when
  `C_l(t)(1 + S(t)) < ρ` (**all** solutions, on any set of times).
* `partialDeriv_zero_eq_zero_of_boundary`: a function that vanishes on the line `y = 0` has
  zero derivative in `x` along it (**all** functions). Applied to the stream function it says
  that the velocity component `φ_x` vanishes on the wall.

## Relations

`IsRescaledSolutionOn`, `rescaledVelocity` and `rescaledDomain` are from
`Interfaces/Statements.lean`, the support radius and the support size from `Support.lean`. The
flow of a Lipschitz field (`PDE.Analysis.ODE.flowOn`), the growth bound of a path with a
sublinear velocity and the chain rule along a path are from PDEAtlas.

`SupportControl.lean` turns `eq_zero_of_lt_norm` into the bound of `C_l(t) (1 + S(t))`, and
`SupportPropagation.lean` applies `eq_zero_of_sublinearBound_lt` from a later starting time.
`IsWallNormalizationSetting.isSupportControlled` (`Normalization/ParticleField.lean`) verifies
`IsSupportControlled` for the normalized rescaling of a solution near the wall. The modules of
`Stability` write the evolution along the particles with `transportField`, and use
`IsRescaledSolutionOn.eq_zero_of_scale_mul_lt` to turn the support assumption of the bootstrap
into the vanishing of the fields (`Stability/StateEvolution.lean`,
`Stability/RemainderTendency.lean`, `Stability/GlobalExistence.lean`).
`Normalization/OriginJets.lean` uses `partialDeriv_zero_eq_zero_of_boundary`.

## What stays open

The hypotheses `IsSupportControlled` are not verified here; in particular the tangency of the
particle field and its sublinear growth are fields of the structure. The tangency of the
transport field itself is not stated as a theorem.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Definition 6.2 and Section 6.5.
* J. Chen and T. Y. Hou, *Finite time blowup of 2D Boussinesq and 3D Euler equations with
  C^{1,α} velocity and boundary*, Comm. Math. Phys. 383 (2021), Section 9.3.5.
-/

@[expose] public section

open PDE (partialDeriv_congr_nhds)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq PDE.Analysis.ODE
open scoped Topology NNReal

set_option linter.missingDocs true

noncomputable section

/-- The field `c_l(t) x + u(x, t)` that moves the particles of the rescaled system, with `u` the
rescaled velocity of the stream function at the scale `C_l(t)`. -/
def transportField (sol : VorticityStreamFields) (scale cl : ℝ → ℝ) (t : ℝ) (x : ℝ^2) : ℝ^2 :=
  cl t • x + rescaledVelocity (scale t) (fun q ↦ sol.streamFunction q t) x

variable {sol : VorticityStreamFields} {scale cl cω cθ : ℝ → ℝ} {T : ℝ}

/-- A function that vanishes on the line `x₁ = 0` has zero partial derivative along it. -/
theorem partialDeriv_zero_eq_zero_of_boundary {f : ℝ^2 → ℝ}
    (hf : ∀ x : ℝ^2, x 1 = 0 → f x = 0) {x : ℝ^2} (hx : x 1 = 0) :
    (∂[(0 : Fin 2)] f) x = 0 := by
  have hline : (fun s : ℝ ↦ f (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      fun _ ↦ 0 := by
    funext s
    exact hf _ (by simp [hx])
  by_cases hd : DifferentiableAt ℝ f x
  · have h := hd.lineDeriv_eq_fderiv (v := EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simp only [PDE.partialDeriv, ← h, lineDeriv, hline, deriv_const]
  · simp [PDE.partialDeriv, fderiv_zero_of_not_differentiableAt hd]

/-- At the initial time the fields vanish on the closed upper half-plane outside the disk of
radius `S̊(0)`. -/
theorem eq_zero_of_supportRadius_lt_norm (hsol : IsRescaledSolutionOn sol scale cl cω cθ (Ico 0 T))
    (hT : 0 < T) {y : ℝ^2} (hy : 0 ≤ y 1) (hlt : supportRadius sol 2 (scale 0) 0 < ‖y‖) :
    sol.temperature y 0 = 0 ∧ sol.vorticity y 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hc := hsol.scale_pos 0 h0
  have hsupp (z : ℝ^2) (hz : 0 ≤ z 1) (hzr : 1 / (2 * scale 0) ≤ ‖z‖) :
      sol.temperature z 0 = 0 ∧ sol.vorticity z 0 = 0 :=
    (hsol.support 0 h0 z hz hzr).symm
  by_cases hcell : y ∈ cell 2 (scale 0)
  · refine eq_zero_of_supportRadius_lt ⟨1 / (2 * scale 0), by positivity, fun z hz hzr ↦ ?_⟩
      hcell hlt
    exact hsupp z hz.2.1 hzr
  · refine hsupp y hy ?_
    have h0' : |y 0| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le (p := 2) y 0
    have h1' : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le (p := 2) y 1
    simp only [cell, mem_ofPred_eq, not_and_or, not_le] at hcell
    have hc2 : 1 / (2 * scale 0) ≤ 1 / scale 0 := by
      rw [div_le_div_iff₀ (by positivity) hc]; linarith
    rcases hcell with h | h | h
    · have : 2 / (2 * scale 0) = 1 / scale 0 := by field_simp
      rw [this] at h
      linarith
    · linarith
    · have := (le_abs_self (y 1)).trans h1'
      linarith

/-- If a function vanishes near a point of the open upper half-plane, its derivative there is
zero. -/
private theorem fderiv_eq_zero_of_eventually {f : ℝ^2 → ℝ} {p : ℝ^2}
    (h : f =ᶠ[𝓝 p] fun _ ↦ 0) : fderiv ℝ f p = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply _

/-- A function of time that vanishes on a right neighbourhood of `s` and is differentiable at
`s` has derivative zero there. -/
private theorem deriv_eq_zero_of_eventually_right {f : ℝ → ℝ} {s : ℝ}
    (hd : DifferentiableAt ℝ f s) (h : f =ᶠ[𝓝[≥] s] fun _ ↦ 0) : deriv f s = 0 := by
  have h1 : HasDerivWithinAt f (deriv f s) (Ici s) s := hd.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Ici s) s :=
    (hasDerivWithinAt_const s (Ici s) (0 : ℝ)).congr_of_eventuallyEq h
      (h.eq_of_nhdsWithin self_mem_Ici)
  exact (uniqueDiffWithinAt_Ici s).eq_deriv _ h1 h2

/-- Beyond the support radius `ρ₁ / C_l(s)` both fields vanish near the point at the time `s`, and
at the point on a right neighbourhood of `s` in time. -/
private theorem eventually_eq_zero_of_lt_norm {ρ₁ : ℝ}
    (hsupp : ∀ t ∈ Ico 0 T, ∀ x : ℝ^2, 0 ≤ x 1 → ρ₁ / scale t ≤ ‖x‖ →
      sol.temperature x t = 0 ∧ sol.vorticity x t = 0)
    (hscale : ∀ t ∈ Ico 0 T, 0 < scale t) (hcont : ∀ t ∈ Ico 0 T, ContinuousAt scale t)
    {s : ℝ} (hs : s ∈ Ico 0 T) {p : ℝ^2} (hp : 0 < p 1) (hfar : ρ₁ / scale s < ‖p‖) :
    ((fun z ↦ sol.temperature z s) =ᶠ[𝓝 p] fun _ ↦ 0) ∧
      ((fun z ↦ sol.vorticity z s) =ᶠ[𝓝 p] fun _ ↦ 0) ∧
      ((fun r ↦ sol.temperature p r) =ᶠ[𝓝[≥] s] fun _ ↦ 0) ∧
      ((fun r ↦ sol.vorticity p r) =ᶠ[𝓝[≥] s] fun _ ↦ 0) := by
  have hopen : IsOpen ({z : ℝ^2 | 0 < z 1} ∩ {z | ρ₁ / scale s < ‖z‖}) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).inter
      (isOpen_lt continuous_const continuous_norm)
  have hspace : ∀ᶠ z in 𝓝 p, sol.temperature z s = 0 ∧ sol.vorticity z s = 0 := by
    filter_upwards [hopen.mem_nhds ⟨hp, hfar⟩] with z hz
    exact hsupp s hs z hz.1.le hz.2.le
  have hc : ContinuousAt (fun r ↦ ρ₁ / scale r) s :=
    continuousAt_const.div (hcont s hs) (hscale s hs).ne'
  have htime : ∀ᶠ r in 𝓝[≥] s, sol.temperature p r = 0 ∧ sol.vorticity p r = 0 := by
    have h1 : ∀ᶠ r in 𝓝 s, ρ₁ / scale r < ‖p‖ := hc.eventually (gt_mem_nhds hfar)
    filter_upwards [nhdsWithin_le_nhds h1, Ico_mem_nhdsGE hs.2] with r hr hrT
    exact hsupp r ⟨hs.1.trans hrT.1, hrT.2⟩ p hp.le hr.le
  exact ⟨hspace.mono fun _ h ↦ h.1, hspace.mono fun _ h ↦ h.2, htime.mono fun _ h ↦ h.1,
    htime.mono fun _ h ↦ h.2⟩

/-- The hypotheses of the support control on `[0, T)`, for a particle field `v` and radii
`ρ₁ < ρ₂ ≤ 1` (measured at the physical scale, so `ρ / C_l` in rescaled units):

* the rate `c_l` is continuous with `c_l ≥ c₀`, and `c_ω`, `c_θ` are bounded on compact time
  intervals;
* the fields vanish on the closed upper half-plane outside the disk of radius `ρ₁ / C_l(t)` (an a
  priori support bound, for instance `ρ₁ = 1/2` from `IsRescaledSolutionOn`, or the bootstrap
  bound `C_l (1 + S) < 4⁻⁶` of Part I, Assumption 1);
* `v` is jointly continuous and uniformly Lipschitz in space on compact time intervals, tangent to
  the wall, equal to the transport field `c_l(t) x + u(x, t)` on the closed upper half-plane inside
  the disk of radius `ρ₂ / C_l(t)`, and `‖v(t, x)‖ ≤ c_l(t) ‖x‖ + A (1 + ‖x‖)^(1 - δ)` on the closed
  upper half-plane.

The particle field is an extension of the transport field: the raw rescaled velocity has the
totalized coefficient `C_l / r` and is not continuous across the axis `r = 0`, so it is only used
where it agrees with `v`, which is away from the axis since `ρ₂ ≤ 1`. -/
structure IsSupportControlled (sol : VorticityStreamFields) (scale cl cω cθ : ℝ → ℝ)
    (v : ℝ → ℝ^2 → ℝ^2) (T c₀ A δ ρ₁ ρ₂ : ℝ) : Prop where
  /-- The rate `c_l` is continuous. -/
  continuousOn_cl : ContinuousOn cl (Ico 0 T)
  /-- The rate `c_l` is at least `c₀`. -/
  le_cl : ∀ t ∈ Ico 0 T, c₀ ≤ cl t
  /-- The rates `c_ω`, `c_θ` are bounded on compact time intervals. -/
  rates_bounded : ∀ t₁ ∈ Ico 0 T, ∃ M, ∀ t ∈ Icc 0 t₁, |cω t| ≤ M ∧ |cθ t| ≤ M
  /-- The a priori support bound. -/
  support : ∀ t ∈ Ico 0 T, ∀ x : ℝ^2, 0 ≤ x 1 → ρ₁ / scale t ≤ ‖x‖ →
    sol.temperature x t = 0 ∧ sol.vorticity x t = 0
  /-- The radii. -/
  radius_lt : ρ₁ < ρ₂
  /-- The agreement region stays away from the axis. -/
  radius_le_one : ρ₂ ≤ 1
  /-- The particle field is jointly continuous and uniformly Lipschitz on compact intervals. -/
  lipschitz : ∀ t₁ ∈ Ico 0 T, ∃ K : ℝ≥0, IsLipschitzFieldOn v 0 t₁ K
  /-- The particle field is the transport field near the support. -/
  eq_transportField : ∀ t ∈ Ico 0 T, ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ < ρ₂ / scale t →
    v t x = transportField sol scale cl t x
  /-- The particle field is tangent to the wall. -/
  tangent : ∀ t ∈ Ico 0 T, ∀ x : ℝ^2, x 1 = 0 → v t x 1 = 0
  /-- The sublinear growth of the particle field on the closed upper half-plane. -/
  norm_le : ∀ t ∈ Ico 0 T, ∀ x : ℝ^2, 0 ≤ x 1 →
    ‖v t x‖ ≤ cl t * ‖x‖ + A * (1 + ‖x‖) ^ (1 - δ)

/-- **The fields vanish beyond the support size**, on the whole closed upper half-plane. -/
theorem IsRescaledSolutionOn.eq_zero_of_supportSize_lt_norm {sol : VorticityStreamFields}
    {scale cl cω cθ : ℝ → ℝ} {times : Set ℝ} (hsol : IsRescaledSolutionOn sol scale cl cω cθ times)
    {σ : ℝ} (hσ : σ ∈ times) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hlt : supportSize sol 2 scale σ < ‖x‖) :
    sol.temperature x σ = 0 ∧ sol.vorticity x σ = 0 := by
  have hc := hsol.scale_pos σ hσ
  have hsupp (z : ℝ^2) (hz : 0 ≤ z 1) (hzr : 1 / (2 * scale σ) ≤ ‖z‖) :
      sol.temperature z σ = 0 ∧ sol.vorticity z σ = 0 :=
    (hsol.support σ hσ z hz hzr).symm
  by_cases hcell : x ∈ cell 2 (scale σ)
  · exact eq_zero_of_supportSize_lt ⟨1 / (2 * scale σ), by positivity,
      fun z hz hzr ↦ hsupp z hz.2.1 hzr⟩ hcell hlt
  · refine hsupp x hx ?_
    have h0' : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 0
    have h1' : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 1
    simp only [cell, mem_ofPred_eq, not_and_or, not_le] at hcell
    have hc2 : 1 / (2 * scale σ) ≤ 1 / scale σ := by
      rw [div_le_div_iff₀ (by positivity) hc]; linarith
    rcases hcell with h | h | h
    · have : 2 / (2 * scale σ) = 1 / scale σ := by field_simp
      rw [this] at h
      linarith
    · linarith
    · have := (le_abs_self (x 1)).trans h1'
      linarith

/-- **Assumption 1' gives the a priori support**: if `C_l(σ) (1 + S(σ)) < ρ`, the fields vanish on
the closed upper half-plane outside the disk of radius `ρ / C_l(σ)`. -/
theorem IsRescaledSolutionOn.eq_zero_of_scale_mul_lt {sol : VorticityStreamFields}
    {scale cl cω cθ : ℝ → ℝ} {times : Set ℝ} (hsol : IsRescaledSolutionOn sol scale cl cω cθ times)
    {σ ρ : ℝ} (hσ : σ ∈ times) (hlt : scale σ * (1 + supportSize sol 2 scale σ) < ρ) {x : ℝ^2}
    (hx : 0 ≤ x 1) (hxr : ρ / scale σ ≤ ‖x‖) :
    sol.temperature x σ = 0 ∧ sol.vorticity x σ = 0 := by
  have hc := hsol.scale_pos σ hσ
  refine hsol.eq_zero_of_supportSize_lt_norm hσ hx ?_
  have h1 : supportSize sol 2 scale σ < ρ / scale σ := by
    rw [lt_div_iff₀ hc]
    nlinarith
  linarith

/-- **The fields vanish off the region reached from an initial support radius.** Let the fields
vanish at time `0` on the closed upper half-plane outside the disk of radius `R`. At a time `t`
and a point `x` of the closed upper half-plane with `sublinearBound c_l A δ R t < 1 + ‖x‖` (the
growth bound of `PDE.Analysis.ODE.one_add_norm_le_sublinearBound` for the particles starting in
the disk), both `θ` and `ω` vanish. It is the general form of the support bounds of this folder:
the starting radius `R` is arbitrary. Proof: the label of `x` lies outside the disk; along the
trajectories of such labels `θ` solves a linear equation with zero datum, so `θ` and the source
`θ_x` vanish there, and then `ω` solves a linear equation with zero datum. -/
theorem eq_zero_of_sublinearBound_lt (hsol : IsRescaledSolutionOn sol scale cl cω cθ (Ico 0 T))
    {c₀ A δ : ℝ} (hc₀ : 0 < c₀) (hA : 0 ≤ A) (hδ : 0 < δ)
    {v : ℝ → ℝ^2 → ℝ^2} {ρ₁ ρ₂ : ℝ} (hctl : IsSupportControlled sol scale cl cω cθ v T c₀ A δ ρ₁ ρ₂)
    {R₀ : ℝ} (hR₀0 : 0 ≤ R₀)
    (hU0 : ∀ y : ℝ^2, 0 ≤ y 1 → R₀ < ‖y‖ → sol.temperature y 0 = 0 ∧ sol.vorticity y 0 = 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hlt : sublinearBound cl A δ R₀ t < 1 + ‖x‖) :
    sol.temperature x t = 0 ∧ sol.vorticity x t = 0 := by
  rcases eq_or_lt_of_le ht.1 with h0 | htpos
  · subst h0
    rw [sublinearBound_zero hδ (by linarith)] at hlt
    exact hU0 x hx (by linarith)
  obtain ⟨M, hM⟩ := hctl.rates_bounded t ht
  obtain ⟨K', hv⟩ := hctl.lipschitz t ht
  have hclt : ContinuousOn cl (Icc 0 t) := hctl.continuousOn_cl.mono (Icc_subset_Ico_right ht.2)
  have hsub_t : ∀ s ∈ Icc 0 t, s ∈ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have htan : ∀ r ∈ Icc 0 t, ∀ y : ℝ^2, y 1 = 0 → v r y 1 = 0 := fun r hr _ hy ↦
    hctl.tangent r (hsub_t r hr) _ hy
  have hscale : ∀ s ∈ Ico 0 T, 0 < scale s := fun s hs ↦ hsol.scale_pos s hs
  have hscont : ∀ s ∈ Ico 0 T, ContinuousAt scale s := fun s hs ↦
    (hsol.scale_hasDerivAt s hs).continuousAt
  -- inside the agreement disk a point of the open half-plane is in the rescaled domain, and
  -- outside it the point is beyond the support radius
  have hdom : ∀ s ∈ Ico 0 T, ∀ p : ℝ^2, 0 < p 1 → ‖p‖ < ρ₂ / scale s →
      p ∈ rescaledDomain (scale s) := by
    intro s hs p hp hpn
    have h0' : |p 0| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le (p := 2) p 0
    have h1' : |p 1| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le (p := 2) p 1
    have hle : ρ₂ / scale s ≤ 1 / scale s :=
      div_le_div_of_nonneg_right hctl.radius_le_one (hscale s hs).le
    exact ⟨by linarith, hp, by linarith [(le_abs_self (p 1)).trans h1']⟩
  have hfar : ∀ s ∈ Ico 0 T, ∀ p : ℝ^2, ρ₂ / scale s ≤ ‖p‖ → ρ₁ / scale s < ‖p‖ :=
    fun s hs p hp ↦ (div_lt_div_of_pos_right hctl.radius_lt (hscale s hs)).trans_le hp
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have htt : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
  set X : ℝ → ℝ^2 → ℝ^2 := fun s y ↦ flowOn v 0 t s 0 y with hXdef
  have hXpos : ∀ s ∈ Icc 0 t, ∀ y : ℝ^2, 0 < y 1 → 0 < X s y 1 := fun s hs y hy ↦
    hv.mapsTo_flowOn_pos (j := 1) htan hs h0t hy
  have hXnonneg : ∀ s ∈ Icc 0 t, ∀ y : ℝ^2, 0 ≤ y 1 → 0 ≤ X s y 1 := fun s hs y hy ↦
    hv.mapsTo_flowOn_nonneg (j := 1) htan hs h0t hy
  have hXderiv : ∀ y : ℝ^2, ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun r ↦ X r y) (v s (X s y)) (Icc 0 t) s := fun y s hs ↦
    hv.hasDerivWithinAt_flowOn hs h0t y
  have hX0 : ∀ y, X 0 y = y := fun y ↦ hv.flowOn_self h0t y
  -- the forward bound for particles from the initial support
  have hfwd : ∀ y : ℝ^2, 0 ≤ y 1 → ‖y‖ ≤ R₀ → 1 + ‖X t y‖ ≤ sublinearBound cl A δ R₀ t := by
    intro y hy hyR
    have hbound : ∀ s ∈ Ico 0 t, ‖v s (X s y)‖ ≤
        cl s * ‖X s y‖ + A * (1 + ‖X s y‖) ^ (1 - δ) := by
      intro s hs
      have hsI := Ico_subset_Icc_self hs
      exact hctl.norm_le s (hsub_t s hsI) _ (hXnonneg s hsI y hy)
    have h := one_add_norm_le_sublinearBound (γ := fun r ↦ X r y) (γ' := fun r ↦ v r (X r y))
      (T := t) hδ hA hclt (fun s hs ↦ hc₀.le.trans (hctl.le_cl s (hsub_t s hs)))
      (hv.continuousOn_flowOn_time h0t y)
      (fun s hs ↦ (hv.hasDerivAt_flowOn (Ico_subset_Icc_self hs) h0t y).hasDerivWithinAt)
      hbound htt
    simp only [hX0] at h
    exact h.trans (sublinearBound_mono hδ hA ht.1 (by linarith [norm_nonneg y]) hyR)
  -- the label of `x`
  set a := flowOn v 0 t 0 t x with hadef
  have hXa : X t a = x := hv.flowOn_flowOn_self h0t htt x
  have ha0 : 0 ≤ a 1 := hv.mapsTo_flowOn_nonneg (j := 1) htan h0t htt hx
  have haR : R₀ < ‖a‖ := by
    by_contra hle
    have h := hfwd a ha0 (not_lt.1 hle)
    rw [hXa] at h
    linarith
  -- labels outside the initial support
  set U : Set (ℝ^2) := {y | 0 < y 1} ∩ {y | R₀ < ‖y‖} with hUdef
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).inter
      (isOpen_lt continuous_const continuous_norm)
  have hU0 : ∀ y ∈ U, sol.temperature y 0 = 0 ∧ sol.vorticity y 0 = 0 := fun y hy ↦
    hU0 y hy.1.le hy.2
  have hIcc : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  -- `θ` vanishes along the trajectories of these labels
  have hθ : ∀ y ∈ U, ∀ s ∈ Icc 0 t, sol.temperature (X s y) s = 0 := by
    intro y hy
    have hchain : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun r ↦ sol.temperature (X r y) r)
        (fderiv ℝ (fun z ↦ sol.temperature z s) (X s y) (v s (X s y)) +
          deriv (fun r ↦ sol.temperature (X s y) r) s) (Icc 0 t) s := fun s hs ↦
      Boussinesq.HalfPlane.hasDerivWithinAt_comp_path htpos hIcc
        hsol.regularity.temperature_contDiffOn
        (fun h ↦ hsol.regularity.temperature_differentiableAt_time h) hs (hXderiv y s hs)
    have hid : ∀ s ∈ Icc 0 t,
        fderiv ℝ (fun z ↦ sol.temperature z s) (X s y) (v s (X s y)) +
          deriv (fun r ↦ sol.temperature (X s y) r) s = cθ s * sol.temperature (X s y) s := by
      intro s hs
      have hpos := hXpos s hs y hy.1
      by_cases hin : ‖X s y‖ < ρ₂ / scale s
      · have h := hsol.temperature_equation s (hsub_t s hs) (X s y)
          (hdom s (hsub_t s hs) _ hpos hin)
        rw [hctl.eq_transportField s (hsub_t s hs) _ hpos.le hin, ← h, add_comm]
        rfl
      · obtain ⟨h1, -, h3, -⟩ := eventually_eq_zero_of_lt_norm hctl.support hscale hscont
          (hsub_t s hs) hpos (hfar s (hsub_t s hs) _ (not_lt.1 hin))
        rw [fderiv_eq_zero_of_eventually h1,
          deriv_eq_zero_of_eventually_right
            (hsol.regularity.temperature_differentiableAt_time (hsub_t s hs)) h3,
          h1.eq_of_nhds]
        simp
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun r ↦ sol.temperature (X r y) r) (K := M)
      (fun s hs ↦ (hchain s hs).continuousWithinAt)
      (fun s hs ↦ (hchain s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2⟩))
      (by simp only [hX0]; exact (hU0 y hy).1)
      (fun s hs ↦ by
        rw [hid s (Ico_subset_Icc_self hs), norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM s (Ico_subset_Icc_self hs)).2)
          (norm_nonneg _))
    exact hzero
  -- so the forcing `θ_x` vanishes at these particles
  have hθx : ∀ y ∈ U, ∀ s ∈ Icc 0 t,
      (∂[(0 : Fin 2)] (fun z ↦ sol.temperature z s)) (X s y) = 0 := by
    intro y hy s hs
    have hYcont : Continuous fun z ↦ flowOn v 0 t 0 s z :=
      hv.continuousOn_flowOn.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun z ↦ ⟨h0t, hs, mem_univ _⟩)
    have hmem : flowOn v 0 t 0 s (X s y) ∈ U := by
      rw [show flowOn v 0 t 0 s (X s y) = y from hv.flowOn_flowOn_self hs h0t y]
      exact hy
    have hev : (fun z ↦ sol.temperature z s) =ᶠ[𝓝 (X s y)] fun _ ↦ 0 := by
      filter_upwards [hYcont.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hmem)] with z hz
      have hz' : X s (flowOn v 0 t 0 s z) = z := hv.flowOn_flowOn_self h0t hs z
      rw [← hz']
      exact hθ _ hz s hs
    rw [partialDeriv_congr_nhds 0 hev]
    simp [PDE.partialDeriv]
  -- `ω` vanishes along the same trajectories
  have hω : ∀ y ∈ U, ∀ s ∈ Icc 0 t, sol.vorticity (X s y) s = 0 := by
    intro y hy
    have hchain : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun r ↦ sol.vorticity (X r y) r)
        (fderiv ℝ (fun z ↦ sol.vorticity z s) (X s y) (v s (X s y)) +
          deriv (fun r ↦ sol.vorticity (X s y) r) s) (Icc 0 t) s := fun s hs ↦
      Boussinesq.HalfPlane.hasDerivWithinAt_comp_path htpos hIcc
        hsol.regularity.vorticity_contDiffOn
        (fun h ↦ hsol.regularity.vorticity_differentiableAt_time h) hs (hXderiv y s hs)
    have hid : ∀ s ∈ Icc 0 t,
        fderiv ℝ (fun z ↦ sol.vorticity z s) (X s y) (v s (X s y)) +
          deriv (fun r ↦ sol.vorticity (X s y) r) s = cω s * sol.vorticity (X s y) s := by
      intro s hs
      have hpos := hXpos s hs y hy.1
      by_cases hin : ‖X s y‖ < ρ₂ / scale s
      · have h := hsol.vorticity_equation s (hsub_t s hs) (X s y)
          (hdom s (hsub_t s hs) _ hpos hin)
        rw [hθx y hy s hs, zero_div, add_zero] at h
        rw [hctl.eq_transportField s (hsub_t s hs) _ hpos.le hin, ← h, add_comm]
        rfl
      · obtain ⟨-, h2, -, h4⟩ := eventually_eq_zero_of_lt_norm hctl.support hscale hscont
          (hsub_t s hs) hpos (hfar s (hsub_t s hs) _ (not_lt.1 hin))
        rw [fderiv_eq_zero_of_eventually h2,
          deriv_eq_zero_of_eventually_right
            (hsol.regularity.vorticity_differentiableAt_time (hsub_t s hs)) h4,
          h2.eq_of_nhds]
        simp
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun r ↦ sol.vorticity (X r y) r) (K := M)
      (fun s hs ↦ (hchain s hs).continuousWithinAt)
      (fun s hs ↦ (hchain s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2⟩))
      (by simp only [hX0]; exact (hU0 y hy).2)
      (fun s hs ↦ by
        rw [hid s (Ico_subset_Icc_self hs), norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM s (Ico_subset_Icc_self hs)).1)
          (norm_nonneg _))
  -- points of the open upper half-plane
  have hopen_case : ∀ z : ℝ^2, 0 < z 1 → sublinearBound cl A δ R₀ t < 1 + ‖z‖ →
      sol.temperature z t = 0 ∧ sol.vorticity z t = 0 := by
    intro z hz hzlt
    set b := flowOn v 0 t 0 t z
    have hXb : X t b = z := hv.flowOn_flowOn_self h0t htt z
    have hb0 : 0 < b 1 := hv.mapsTo_flowOn_pos (j := 1) htan h0t htt hz
    have hbR : R₀ < ‖b‖ := by
      by_contra hle
      have h := hfwd b hb0.le (not_lt.1 hle)
      rw [hXb] at h
      linarith
    rw [← hXb]
    exact ⟨hθ b ⟨hb0, hbR⟩ t htt, hω b ⟨hb0, hbR⟩ t htt⟩
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · -- a wall point is a limit of interior points
    set e : ℝ^2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hpath : Tendsto (fun ε : ℝ ↦ x + ε • e) (𝓝[>] 0) (𝓝 x) := by
      have h : Tendsto (fun ε : ℝ ↦ x + ε • e) (𝓝 0) (𝓝 (x + (0 : ℝ) • e)) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0)
      rw [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hW : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sublinearBound cl A δ R₀ t < 1 + ‖x + ε • e‖ :=
      hpath.eventually ((isOpen_lt continuous_const (continuous_const.add
        continuous_norm)).mem_nhds hlt)
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (x + ε • e) 1 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp [e, ← hx0, hε.out]
    have hzero : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        sol.temperature (x + ε • e) t = 0 ∧ sol.vorticity (x + ε • e) t = 0 := by
      filter_upwards [hW, hpos] with ε h1 h2
      exact hopen_case _ h2 h1
    have hsliceθ : Continuous fun z ↦ sol.temperature z t :=
      continuous_iff_continuousAt.2 fun z ↦
        ((hsol.regularity.temperature_contDiffOn.continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun _ _ ↦ ⟨mem_univ _, ht⟩)).continuousAt (univ_mem))
    have hsliceω : Continuous fun z ↦ sol.vorticity z t :=
      continuous_iff_continuousAt.2 fun z ↦
        ((hsol.regularity.vorticity_contDiffOn.continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun _ _ ↦ ⟨mem_univ _, ht⟩)).continuousAt (univ_mem))
    refine ⟨tendsto_nhds_unique ((hsliceθ.tendsto x).comp hpath)
      (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.1.symm)),
      tendsto_nhds_unique ((hsliceω.tendsto x).comp hpath)
      (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.2.symm))⟩
  · exact hopen_case x hxpos hlt

/-- **The fields vanish off the region reached by the initial support.** At a time `t` and a point
`x` of the closed upper half-plane with `exp (∫₀ᵗ c_l) ((1 + S̊(0))^δ + A / c₀)^(1/δ) < 1 + ‖x‖`,
both `θ` and `ω` vanish. The support control is built on this bound. Proof:
`eq_zero_of_sublinearBound_lt` with `R = S̊(0)`, and the bound of `sublinearBound` for a rate
`c_l ≥ c₀ > 0`. -/
theorem eq_zero_of_lt_norm (hsol : IsRescaledSolutionOn sol scale cl cω cθ (Ico 0 T))
    {c₀ A δ : ℝ} (hc₀ : 0 < c₀) (hA : 0 ≤ A) (hδ : 0 < δ)
    {v : ℝ → ℝ^2 → ℝ^2} {ρ₁ ρ₂ : ℝ} (hctl : IsSupportControlled sol scale cl cω cθ v T c₀ A δ ρ₁ ρ₂)
    {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hlt : Real.exp (∫ r in (0)..t, cl r) *
      ((1 + supportRadius sol 2 (scale 0) 0) ^ δ + A / c₀) ^ (1 / δ) < 1 + ‖x‖) :
    sol.temperature x t = 0 ∧ sol.vorticity x t = 0 := by
  have hT : 0 < T := ht.1.trans_lt ht.2
  have hR₀0 : 0 ≤ supportRadius sol 2 (scale 0) 0 := Real.sInf_nonneg fun _ h ↦ h.1
  refine eq_zero_of_sublinearBound_lt hsol hc₀ hA hδ hctl hR₀0
    (fun y hy hyR ↦ eq_zero_of_supportRadius_lt_norm hsol hT hy hyR) ht hx
    ((sublinearBound_le_of_le_rate hδ hA hc₀
      (hctl.continuousOn_cl.mono (Icc_subset_Ico_right ht.2))
      (fun s hs ↦ hctl.le_cl s ⟨hs.1, hs.2.trans_lt ht.2⟩) hR₀0 ⟨ht.1, le_rfl⟩).trans_lt hlt)

end

end Euler.BoundaryBlowup
