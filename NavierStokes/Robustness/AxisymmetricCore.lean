/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Local.Angular.Growth
import NavierStokes.Robustness.LateRest
import Questions.NavierStokes

/-!
# Near the origin the flow is the base flow, and the base flow is axisymmetric

## Motivation

Questions `analytic` (Hou's third question; thought experiment `analytic-force`) and `zoom`
(Hou's fifth question; thought experiment `zoom`): is the constructed velocity exactly symmetric
about the axis near the singular point, and on which region? Exact axisymmetry on a shrinking
core is one of the two properties of the construction that the regularity criterion of
Constantin, Ignatova and Vicol for an analytic force uses. This module proves it for the
velocity, for every strictly increasing schedule of cutoff scales: on the ball
`‖x‖ < c √(1 - t)` around the origin, for `t` close to `1`, the velocity is the base velocity,
and the base velocity commutes with the rotations about the vertical axis. So a zoom into the
singular point meets no wave on this ball.

## The idea

The local field of the forced Navier–Stokes blowup is the cut sum of the base flow and of
corrections. The corrections vanish outside the active cone `X_a ≤ r² / (2 q) ≤ X_b`, where `q`
is the similarity scale. Outside the cone, where the first cutoff of the sum is on its plateau
and the cutoffs in time and space of the compact fields equal one, the velocity is therefore
the base velocity. A ball `‖x‖ < c √(1 - t)` with `c² = min (1/2, X_a)` lies in that region for
`t` close to `1`: on it `1 - t ≤ q ≤ 2 (1 - t)`, so `r² / 2 < X_a q`, and `q` is as small as the
cutoffs need. The base velocity is given by the formula (4.5) from two profiles that depend on
`(t, r² / 2, z)` only, and every field of this form commutes with the rotations about the
vertical axis.

In Lean the hypothesis on the corrections is `NavierStokes.SelectedExteriorPrefix.ExteriorStages`,
and the compact velocity is that of Proposition 10.1.

## Main results

* **general lemma** `NavierStokes.AxisymmetricCore.velocity_frame`: for all profiles `H`, `K`
  differentiable at the profile point of `(t, x)`, the field `AxisymmetricFields.velocity H K`
  satisfies `u (t, R_θ x) = R_θ (u (t, x))` for every rotation `R_θ = CylindricalResidual.frame θ`
  about the vertical axis.
* **family** `NavierStokes.AxisymmetricCore.baseVelocity_frame`,
  `NavierStokes.AxisymmetricCore.annularVelocity_frame`: the same for the base velocity of
  Section 5 at every time `t < 1`, for every strictly increasing schedule, `0 < h < 1/2` and
  smooth coefficients, and for the summed base velocity of every certificate.
* **family** `NavierStokes.AxisymmetricCore.velocity_eq_base`: for stage sequences with
  `ExteriorStages` and every strictly increasing schedule, at a point of the exterior of the
  active cone with `t < 1`, `q < Q_Nr`, `|a₀ q| < 1/2`, `t ≥ 3/4` and `x` on the plateau of the
  spatial cutoff, the compact velocity built from the cut sums is the base velocity.
* **family** `NavierStokes.AxisymmetricCore.exists_core`: for stage sequences with
  `ExteriorStages` and every strictly increasing schedule of positive scales there are `c > 0`
  and `T < 1` such that for `T < t < 1` and `‖x‖ < c √(1 - t)` the compact velocity built from
  the cut sums equals the base velocity at `(t, x)`.

## Relations

* `annularVelocity_frame` is a case of `baseVelocity_frame`, which is a case of `velocity_frame`.
* `velocity_eq_base` is `NavierStokes.LocalAngularGrowth.rawVelocity_eq_base` of the default
  library, passed to the compact velocity. `exists_core` is a corollary of `velocity_eq_base`:
  the ball lies in the exterior of the cone. It uses
  `NavierStokes.LateRest.physicalQ_le_of_norm_sq_le` and
  `NavierStokes.LocalScaleGeometry.time_dist_le` for the similarity scale on the ball.
* Used later: `NavierStokesR3.selected_candidate_one_core` applies `exists_core` to the stages
  and the schedule of the selected witness, and with `annularVelocity_frame` it gives the
  axisymmetric core of `NavierStokesR3.breakdown_refined`.
  `NavierStokes.GappedFlow.Flow.exists_core` and `NavierStokes.TruncatedFlow.exists_core` apply it
  to the schedules with gaps and to the stage sums cut after finitely many cycles.
  `NavierStokes.CriticalNorms.exists_velocity_origin` and
  `NavierStokes.SelfSimilar.coreIsBase_scheduleVelocity` use it for the velocity near the origin.

## What stays open

Only the velocity is shown to commute with the rotations, on the ball; no symmetry is proved for the
pressure or the force there, and none outside the ball, where the waves carry nonzero angular
modes. The ball contains only the part `|z| < c √(1 - t)` of the axis; no statement is made on a
neighbourhood of the whole axis. The constants `c` and `T` are not computed. The other property
that the criterion of Constantin, Ignatova and Vicol uses, the anisotropic bounds for the angular
mean, is not proved, and their theorem is not formalized.

## Implementation notes

`exists_core` is stated for arbitrary stage sequences and schedules;
`NavierStokes.Robustness.Theorem` applies it to the stages and the schedule of the selected
witness. The constant `c` is `√(min (1/2) X_a)` with `X_a` the left end of the active cone, and
`T` depends on the first scale of the schedule; neither is numerically specified, because the
profile and the schedule exist by choice. That the corrections vanish inside `X_a` is Step 5 of
the proof of Proposition 9.9 in the paper; `velocity_eq_base` is
`NavierStokes.LocalAngularGrowth.rawVelocity_eq_base` passed to the compact velocity by
`localized_eq_raw` of `NavierStokes.Local.Angular.Growth`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The axisymmetric fields (4.5); Proposition 9.9, Step 5: the corrections vanish inside `X_a`;
  Proposition 10.1: the compact fields.
* P. Constantin, M. Ignatova and V. Vicol, *Regularity of asymptotically axisymmetric solutions
  to the 3D Navier-Stokes equations with analytic forcing*,
  [arXiv:2609.20803v2](https://arxiv.org/abs/2609.20803v2). Exact axisymmetry on a core is one of
  the two features of the construction named in its abstract.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.AxisymmetricCore

open ProblemStatement AxisymmetricFields CorrectionInitialization
open CylindricalResidual (frame frame_apply)
open AxisymmetricResidual (pack_zero pack_one pack_two)

/-! ## Rotations about the axis -/

/-- A rotation about the vertical axis keeps `s = r² / 2`. -/
theorem radialEnergy_frame (θ : ℝ) (x : ℝ^3) : radialEnergy (frame θ x) = radialEnergy x := by
  simp only [radialEnergy, frame_apply, pack_zero, pack_one]
  linear_combination ((x 0 ^ 2 + x 1 ^ 2) / 2) * Real.cos_sq_add_sin_sq θ

/-- A rotation about the vertical axis keeps the profile point `(t, s, z)`. -/
theorem profilePoint_frame (t θ : ℝ) (x : ℝ^3) :
    profilePoint t (frame θ x) = profilePoint t x := by
  have h2 : frame θ x 2 = x 2 := by rw [frame_apply, pack_two]
  simp only [profilePoint, radialEnergy_frame, h2]

/-- A rotation about the vertical axis keeps the Euclidean norm. -/
theorem norm_frame (θ : ℝ) (x : ℝ^3) : ‖frame θ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  congr 1
  simp only [frame_apply, pack_zero, pack_one, pack_two, Real.norm_eq_abs, sq_abs]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- **Rotation equivariance of an axisymmetric field.** For profiles `H`, `K` differentiable at
the profile point of `(t, x)`, the velocity `AxisymmetricFields.velocity H K` of (4.5) satisfies
`u (t, R_θ x) = R_θ (u (t, x))` for every rotation `R_θ` about the vertical axis.

Why it matters: the base velocity of the construction has this form, so it is axisymmetric.
Proof idea: a rotation about the axis keeps the profile point `(t, r² / 2, z)`
(`profilePoint_frame`). The horizontal components of the velocity are linear in `(x₀, x₁)` with
coefficients that depend on the profile point only, and the axial component depends on the
profile point only. -/
theorem velocity_frame (H K : Profile) (t θ : ℝ) (x : ℝ^3)
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) :
    velocity H K (t, frame θ x) = frame θ (velocity H K (t, x)) := by
  have hp := profilePoint_frame t θ x
  have hH' : DifferentiableAt ℝ H (profilePoint t (frame θ x)) := by rwa [hp]
  have hK' : DifferentiableAt ℝ K (profilePoint t (frame θ x)) := by rwa [hp]
  ext i
  fin_cases i
  · change velocity H K (t, frame θ x) 0 = frame θ (velocity H K (t, x)) 0
    rw [velocity_zero H K t _ hH' hK', hp]
    simp only [frame_apply, pack_zero, pack_one, velocity_zero H K t x hH hK,
      velocity_one H K t x hH hK]
    ring
  · change velocity H K (t, frame θ x) 1 = frame θ (velocity H K (t, x)) 1
    rw [velocity_one H K t _ hH' hK', hp]
    simp only [frame_apply, pack_zero, pack_one, velocity_zero H K t x hH hK,
      velocity_one H K t x hH hK]
    ring
  · change velocity H K (t, frame θ x) 2 = frame θ (velocity H K (t, x)) 2
    rw [velocity_two H K t _ hH' hK', hp, radialEnergy_frame]
    simp only [frame_apply, pack_two, velocity_two H K t x hH hK]

/-- The base velocity of Section 5 commutes with the rotations about the vertical axis at every
time `t < 1`, for every strictly increasing schedule, `0 < h < 1/2` and smooth coefficients.

Why it matters: the base flow, which carries the blowup at the origin, is exactly axisymmetric
before the singular time.
Proof idea: the base velocity is the field `AxisymmetricFields.velocity` of two profiles that are
smooth, hence differentiable, at every profile point with `t < 1`; then `velocity_frame`. -/
theorem baseVelocity_frame {a : ℕ → ℕ} (ha : StrictMono a) {h : ℝ} (hh : 0 < h)
    (hh1 : h < 1 / 2) {d : SlowBorelBase.Coefficients} (hd : SlowBorelBase.SmoothCoefficients d)
    (C : ℝ) {t : ℝ} (ht : t < 1) (θ : ℝ) (x : ℝ^3) :
    SlowBorelBase.baseVelocity a h C d (t, frame θ x) =
      frame θ (SlowBorelBase.baseVelocity a h C d (t, x)) := by
  have hH := (SlowBorelBase.physicalProfile_smoothAt ha hh hh1
    (SlowBorelBase.bundleComponent_smooth hd C 0) (-CoordinateAlgebra.A h)
    (p := profilePoint t x) ht).differentiableAt (by simp)
  have hK := (SlowBorelBase.physicalProfile_smoothAt ha hh hh1
    (SlowBorelBase.bundleComponent_smooth hd C 1) (1 / 2 - CoordinateAlgebra.A h)
    (p := profilePoint t x) ht).differentiableAt (by simp)
  exact velocity_frame _ _ t θ x hH hK

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The summed base velocity `AnnularSlowBase.velocity` commutes with the rotations about the
vertical axis at every time `t < 1`: the base flow is axisymmetric. The statement is for every
certificate `H`, every modulation witness `v`, every `upper` and every budget `B`.

Why it matters: this is the base velocity that the velocity of the construction equals on the
core (`exists_core`), so the velocity is axisymmetric there.
Proof idea: `baseVelocity_frame` for the scales and the coefficients of `AnnularSlowBase`. -/
theorem annularVelocity_frame (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (θ : ℝ) (x : ℝ^3) :
    AnnularSlowBase.velocity H v upper B (t, frame θ x) =
      frame θ (AnnularSlowBase.velocity H v upper B (t, x)) :=
  baseVelocity_frame (AnnularSlowBase.scales_strictMono H v upper B) F.data.h_pos
    F.data.h_lt_half (AnnularSlowBase.coefficients_smooth H v) _ ht θ x

end Base

/-- `s = r² / 2` is at most half the square of the norm. -/
private theorem radialEnergy_le (x : ℝ^3) : radialEnergy x ≤ ‖x‖ ^ 2 / 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, radialEnergy]
  nlinarith [sq_nonneg (x 2)]

/-! ## The velocity near the origin -/

open NavierStokes.LocalAngularGrowth (localized_eq_raw)

section Core

variable {B Nr : ℕ} {A D : ℕ → VelocityField} {P : ℕ → PressureField} {a : ℕ → ℕ}

/-- **The velocity outside the active cone.** At a point `w` of the exterior of the active cone
(`t < 1`, `q < Q_Nr`, `r² / (2 q)` outside `[X_a, X_b]`) with `|a₀ q| < 1/2`, `t ≥ 3/4` and `x` on
the plateau of the spatial cutoff, the compact velocity of Proposition 10.1 built from the cut
sums of stages with `ExteriorStages`, for a strictly increasing schedule, is the base velocity.

Why it matters: outside the active cone the velocity of the construction has no wave and no
correction, for every schedule of cutoff scales.
Proof idea: after time `3/4` and on the plateau the compact velocity is the uncut velocity of
the sums (the lemma `localized_eq_raw`), and that velocity is the base velocity on the exterior
of the cone (`NavierStokes.LocalAngularGrowth.rawVelocity_eq_base`). -/
theorem velocity_eq_base (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) {w : SpaceTime} (hw : w ∈ SelectedExteriorPrefix.exteriorDomain Nr)
    (hsmall : |((a 0 : ℕ) : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h w| < 1 / 2)
    (ht : 3 / 4 ≤ w.1) (hx : w.2 ∈ SpatialLocalization.plateau) :
    R3CompactCandidate.velocity
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) w =
      AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B w := by
  have hat : Tendsto (fun j ↦ ((a j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  obtain ⟨t, x⟩ := w
  rw [localized_eq_raw ht hx]
  exact LocalAngularGrowth.rawVelocity_eq_base E hat hw hsmall

/-- **The core.** For stage sequences with `ExteriorStages` and a strictly increasing schedule
with `a₀ > 0` there are `c > 0` and `T < 1` such that, for every `t` with `T < t < 1` and every `x`
with `‖x‖ < c √(1 - t)`, the compact velocity built from the cut sums equals the base velocity at
`(t, x)`.

Why it matters: with `annularVelocity_frame` the velocity is exactly axisymmetric on a ball that
shrinks like `√(1 - t)`. This is the core that the regularity criterion of Constantin, Ignatova
and Vicol for an analytic force assumes, and on it a zoom into the singular point meets the base
flow alone. The statement is for every strictly increasing schedule with `a₀ > 0`, under the
hypothesis `ExteriorStages` on the stages, which the stages of the construction satisfy.
Proof idea: with `c² = min (1/2) X_a`, on the ball the similarity scale satisfies
`1 - t ≤ q ≤ 2 (1 - t)`, so `r² / 2 < X_a q`: the point lies between the axis and the active
cone. For `t` close to `1` the scale `q` is below `Q_Nr` and below `1 / (2 a₀)`, and the point
lies on the plateau of the spatial cutoff. Then `velocity_eq_base` applies. -/
@[answers analytic zoom : family]
theorem exists_core (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P) (hmono : StrictMono a)
    (ha0 : 0 < a 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3,
      ‖x‖ < c * Real.sqrt (1 - t) →
      R3CompactCandidate.velocity
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x) =
        AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (t, x) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hXa := NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal
  have ha : (0 : ℝ) < a 0 := Nat.cast_pos.2 ha0
  -- The constants: `c = √κ` with `κ = min (1/2) X_a`, and `T` so late that `2 (1 - t) < δ`.
  set κ : ℝ := min (1 / 2) (NominalConeAssembly.activeLeft SelectedPrimary.nominal) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) hXa
  set δ : ℝ := min (ChartScales.Q Nr) (1 / (2 * (a 0 : ℝ))) with hδ
  have hδ0 : 0 < δ := lt_min (ChartScales.Q_pos Nr) (by positivity)
  refine ⟨Real.sqrt κ, Real.sqrt_pos.2 hκ0, max (63 / 64) (1 - δ / 2),
    max_lt (by norm_num) (by linarith), fun t hT ht x hx ↦ ?_⟩
  have ht63 : 63 / 64 < t := (le_max_left _ _).trans_lt hT
  have htδ : 1 - δ / 2 < t := (le_max_right _ _).trans_lt hT
  have hτ : 0 < 1 - t := sub_pos.2 ht
  -- `‖x‖² < κ (1 - t)`.
  have hnorm : ‖x‖ ^ 2 < κ * (1 - t) := by
    have h1 : ‖x‖ ^ 2 < (Real.sqrt κ * Real.sqrt (1 - t)) ^ 2 :=
      pow_lt_pow_left₀ hx (norm_nonneg x) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt hκ0.le, Real.sq_sqrt hτ.le] at h1
  have hκhalf : κ ≤ 1 / 2 := min_le_left _ _
  have hκXa : κ ≤ NominalConeAssembly.activeLeft SelectedPrimary.nominal := min_le_right _ _
  -- On the ball the similarity scale is comparable to the time left: `1 - t ≤ q ≤ 2 (1 - t)`.
  have hq2 : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) ≤ 2 * (1 - t) :=
    LateRest.physicalQ_le_of_norm_sq_le hh hh1 (by linarith) ht
      (hnorm.le.trans (by nlinarith))
  have hqτ : 1 - t ≤ PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) := by
    have h1 := LocalScaleGeometry.time_dist_le hh hh1 (w := (t, x)) ht
    rwa [abs_sub_comm, abs_of_pos (sub_pos.2 ht)] at h1
  have hqδ : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < δ := by linarith
  have hqpos : 0 < PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) := hτ.trans_le hqτ
  -- The point lies inside the active cone's inner boundary.
  have hX : radialEnergy x <
      NominalConeAssembly.activeLeft SelectedPrimary.nominal *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) := by
    have h1 := radialEnergy_le x
    have h2 : κ * (1 - t) ≤ NominalConeAssembly.activeLeft SelectedPrimary.nominal *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) :=
      mul_le_mul hκXa hqτ hτ.le hXa.le
    nlinarith
  -- So the point is outside the active cone and in the exterior domain of the stages.
  have hout : ((t, x) : SpaceTime) ∉ SelectedPolarCoverage.active := by
    intro hact
    have hchart : (SlowBorelBase.cartesianChart SelectedPrimary.h (t, x)).2.1 =
        radialEnergy x / PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) := rfl
    have hmem : (SlowBorelBase.cartesianChart SelectedPrimary.h (t, x)).2.1 ∈
        Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
          (NominalConeAssembly.activeRight SelectedPrimary.nominal) := hact
    rw [hchart] at hmem
    have := (le_div_iff₀ hqpos).1 hmem.1
    linarith
  have hw : ((t, x) : SpaceTime) ∈ SelectedExteriorPrefix.exteriorDomain Nr :=
    SelectedExteriorPrefix.mem_exteriorDomain.2 ⟨ht, hqδ.trans_le (min_le_left _ _), hout⟩
  -- The first cutoff of the stage sum is on its plateau: `a₀ q < 1/2`.
  have hsmall : |((a 0 : ℕ) : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x)| <
      1 / 2 := by
    rw [abs_of_pos (mul_pos ha hqpos)]
    have h1 := mul_lt_mul_of_pos_left (hqδ.trans_le (min_le_right _ _)) ha
    have h2 : (a 0 : ℝ) * (1 / (2 * (a 0 : ℝ))) = 1 / 2 := by
      field_simp
    linarith
  -- The point lies on the plateau of the spatial cutoff.
  have hplateau : x ∈ SpatialLocalization.plateau := by
    have hsmall : ‖x‖ ^ 2 < 1 / 128 := by nlinarith
    have hr := radialEnergy_le x
    have hz := LateRest.sq_axial_le x
    refine ⟨?_, ?_⟩
    · change x 0 ^ 2 + x 1 ^ 2 < 1 / 32
      have : radialEnergy x = (x 0 ^ 2 + x 1 ^ 2) / 2 := rfl
      linarith
    · have h8 : x 2 ^ 2 < (1 / 8 : ℝ) ^ 2 := by linarith
      exact abs_lt_of_sq_lt_sq h8 (by norm_num)
  exact velocity_eq_base E hmono hw hsmall (by change (3 : ℝ) / 4 ≤ t; linarith) hplateau

end Core

end NavierStokes.AxisymmetricCore
