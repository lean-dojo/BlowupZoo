/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Module
import NavierStokes.AnalyticForce.Small
import NavierStokes.AnalyticForce.TimePartition
import NavierStokes.Profiles.Residual.Stress.Stability
import NavierStokes.Relax.Gap
import Questions.NavierStokes

/-!
# The companion of a flow of Theorem 1.1: Gaussian averages with summable correction jets

## Motivation

Can velocity and pressure of a flow of Theorem 1.1 be replaced, before the singular time, by
Gaussian averages in space, so that the new fields are still a smooth blowup of bounded energy?
This is the construction for question `analytic` (Hou's third question, "Could this blowup be
built with a real-analytic force?", thought experiment `analytic-force`). The answer of the
folder is yes in the space variable before the singular time, for a modified flow, the
companion. This file defines the companion and proves that it is a smooth blowup; the
analyticity is in `NavierStokes.AnalyticForce.Analytic`.

## The idea

The time interval `(0, 1)` is cut into slabs by a smooth partition of unity. On each slab the
velocity and the pressure are replaced by their Gaussian averages in space, with one small
width for each slab. The new force is the old force plus the correction that the momentum
equation then asks for. For widths that are small enough the changes are bounded with all
derivatives and decay in space, so the new fields are still a smooth blowup of bounded energy.

In formulas: let `(u, p, f, K)` be a flow with the properties of Theorem 1.1 at a viscosity `ν`
(`NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K`). With the partition of unity
`bump n`, `n : ℤ`, of the time interval `(0, 1)` and the wider bumps `wide n`
(`NavierStokes.AnalyticForce.TimePartition`), and a sequence of widths `ρ n > 0`, put

* `piece g n ρ = bump n(t) (mollify ρ (wide n(t) g) - wide n(t) g)` for a field `g`,
* `velCorr u ρ = ∑' n, piece u n (ρ n)`, `preCorr p ρ = ∑' n, piece p n (ρ n)`,
* `velocity u ρ = u + velCorr u ρ`, `pressure p ρ = p + preCorr p ρ`,
* `force ν u p f ρ = f + forceCorr ν u p ρ`, where `forceCorr` is
  `∂ₜd - ν Δd + ∇q + (d · ∇)u + (u · ∇)d + (d · ∇)d` for `d = velCorr u ρ`, `q = preCorr p ρ`,
  with the two terms that contain `u` written as the sum of the cross terms of the pieces.

Each time slab has one constant width `ρ n`. For admissible widths and `0 < t < 1` the new force
is the Navier-Stokes residual of the new velocity and pressure (`residual_companion`). It is not
defined as an average of the old force.

For admissible widths (`Admissible u p ρ`; all widths below positive thresholds are admissible,
`exists_admissible`) the three corrections are smooth on space-time, every derivative of each of
them decays faster than every power of `‖x‖` uniformly in time (`Decaying`), and they vanish at
the times outside `(0, 1)`. The new fields are a smooth flow of bounded energy that blows up at
time one in the class `NavierStokesR3.SmoothBlowup` (no support condition), with the new force
(`smoothBlowup_companion`). On `(0, 1)` the new velocity is
`∑ n, bump n(t) mollify (ρ n) (wide n(t) u)`, a locally finite sum of Gaussian averages;
`NavierStokes.AnalyticForce.Analytic` proves that it is real-analytic in space.

Why small widths are admissible: for a slab field `g`, each `wide n(t) g` is smooth with compact
support on space-time, so the correction `piece g n ρ` is `O(ρ)` in every weighted `C^k` norm
(`SlabField.small_piece`). A width below a threshold makes the weighted jets of the correction
number `n`, of order and weight exponent up to `|n|`, at most `2^(-|n|)`. Then the sum over `n`
is a decaying field.

Why the companion is still a blowup: the velocity of the flow is divergence free, and so is
each of its corrections, because the Gaussian average commutes with the divergence. The
correction of the velocity is bounded and at most a constant times `(1 + ‖x‖) ^ (-2)`. So the
energy stays bounded, the speed stays bounded before time one, and the speed stays unbounded
near time one.

## Main results

The statements about slab fields hold for every velocity and pressure that are smooth on
`[0, 1) × ℝ³` and vanish outside a compact set of space (`SlabField`). The statements about
flows of Theorem 1.1 hold at every real viscosity `ν`; no statement of this file asks `ν > 0`.

* **definition** `NavierStokes.AnalyticForce.SlabField g K`: the field `g` is smooth on
  `[0, 1) × ℝ³` and vanishes outside the compact set `K` of space at every time of `[0, 1)`.
* **definition** `NavierStokes.AnalyticForce.piece`, `crossPiece`: the corrections of one time
  slab.
* **definition** `NavierStokes.AnalyticForce.Admissible u p ρ`: the widths `ρ` are positive and
  the three sequences of pieces have summable jets.
* **definition** `NavierStokes.AnalyticForce.velocity`, `pressure`, `force`: the companion
  fields.
* **general lemma** `NavierStokes.AnalyticForce.residual_add`: the residual of a sum at viscosity
  `ν`, through jets, for fields that are smooth on an open set of space-time.
* **general lemma** `NavierStokes.AnalyticForce.exists_admissible`: for every velocity and pressure
  that are slab fields, so for every flow with the properties of Theorem 1.1 (`slabField_velocity`,
  `slabField_pressure`), all widths below positive thresholds are admissible, with prescribed
  bounds for the jets of order and weight exponent at most `|n|` of the corrections of slab `n`.
* **general lemma** `NavierStokes.AnalyticForce.smallAtEnds_tsum_piece`: for smooth corrections with
  such bounds `ε n`, and a function `η` of time with `ε n ≤ η t / 3` at the times at which `wide n`
  is not zero, the sum of the corrections is below `η`, with its weighted derivatives toward the
  ends of the time interval (`SmallAtEnds`).
* **general lemma** `NavierStokes.AnalyticForce.decaying_forceCorr`, with `decaying_velCorr`,
  `decaying_preCorr`, `velCorr_eq_zero`, `preCorr_eq_zero`, `forceCorr_eq_zero`: the
  corrections of the force, of the velocity and of the pressure are decaying fields that vanish
  at the times outside `(0, 1)`. The decay is for admissible widths; for `forceCorr_eq_zero` the
  velocity is a slab field and the widths are admissible.
* **general lemma** `NavierStokes.AnalyticForce.residual_velocity_pressure`: for slab fields and
  admissible widths, at every real viscosity, for `0 < t < 1` the residual of the companion
  fields is the residual of `(u, p)` plus `forceCorr`.
* **all** `NavierStokes.AnalyticForce.slabField_velocity`, `slabField_pressure`: the velocity
  and the pressure of every flow of Theorem 1.1 are slab fields.
* **construction** `NavierStokes.AnalyticForce.residual_companion`: for every flow of
  Theorem 1.1 and all admissible widths, for `0 < t < 1` the residual of the companion fields is
  the companion force.
* **construction** `NavierStokes.AnalyticForce.smoothBlowup_companion`: for every flow of
  Theorem 1.1 and all admissible widths the companion fields are a flow of the class
  `SmoothBlowup ν 1`, with the companion force.

## Relations

* Uses, of this folder: `Small.mollify_sub`, `Small.time_smul`, `Small.exists_width`,
  `SummableJets.of_small`, `SummableJets.decaying_tsum`, `SummableJets.fderiv_tsum` and
  `SmallAtEnds` of `NavierStokes.AnalyticForce.Small`; `mollify`, `fderiv_mollify`,
  `mollify_clm_comp` and `mollify_zero` of `NavierStokes.AnalyticForce.Gaussian`; `bump`, `wide`,
  `wide_eq_one`, `wide_pos`, `exists_Icc_wide`, `eventually_bump_eq_zero` and
  `exists_Icc_natAbs_le` of `NavierStokes.AnalyticForce.TimePartition`.
* Uses, of the older library: the jets `timeJet`, `laplaceJet`, `pressureJet`, `spaceRestriction`
  and lemmas of `NavierStokes.Profiles.Residual.Stress.Stability` (see the implementation notes);
  the class `NavierStokesR3.SmoothBlowup` and `BlowupAt.smoothBlowup` of `NavierStokes.Relax.Gap`;
  `NavierStokesR3.blowupAt_one_iff`; `NavierStokesR3.TimeCut.cut` with `cut_contDiff` and
  `spatialDivergence_cut`; `NavierStokes.MixedPeriodicAssembly.spatialDivergence_add`.
* Uses, of Mathlib: `integrable_one_add_norm`, for the energy of the correction of the velocity.
* Generalizes: `residual_add` extends the identity `residual_add_sub_on` from viscosity one to
  every real viscosity `ν`, and writes the added terms with the derivatives on space-time.
  `smoothBlowup_companion` is, for the companion, what `BlowupAt.smoothBlowup` is for the flow of
  Theorem 1.1 itself: membership in the class `SmoothBlowup ν 1`.
* Used by, in this folder: `NavierStokes.AnalyticForce.Analytic` and
  `NavierStokes.AnalyticForce.UniformAnalytic` (`SlabField`, `piece`, `residual_companion`), for
  the analyticity of the companion fields in space; `NavierStokes.AnalyticForce.ClayForce`
  (`decaying_forceCorr`, `forceCorr_eq_zero`), for the decay of the companion force;
  `NavierStokes.AnalyticForce.Theorem` (`exists_admissible`, `smallAtEnds_tsum_piece`,
  `smoothBlowup_companion` and the six statements on the corrections).

## What stays open

* This file proves nothing about analyticity. The analyticity of the companion fields in space
  at the times `0 < t < 1` is in `NavierStokes.AnalyticForce.Analytic`.
* The size of the correction of the force is not prescribed. The bounds `ε n` of
  `exists_admissible` are for the corrections of the velocity and of the pressure; the cross
  terms are summable and have no prescribed bound. `decaying_forceCorr` proves that constants
  for the weighted jets of `forceCorr` exist and gives no value for them.
* The widths and the thresholds are not evaluated. `exists_admissible` proves that thresholds
  `δ n > 0` exist; no value and no rate is computed for them.
* `smallAtEnds_tsum_piece` controls the derivatives of the sum of the corrections only at the
  times outside a compact interval inside `(0, 1)` that depends on the order (`SmallAtEnds`). At
  the other times of `(0, 1)` it bounds only the values by `η t`.
* The companion is put in the class `NavierStokesR3.SmoothBlowup ν 1`, which has no support
  condition. The properties of Theorem 1.1 (`CandidateProperties`), which ask compact support in
  space, do not hold for the companion (`not_analyticBlowup_of_candidate` in `Theorem.lean`).

## Implementation notes

Lemmas of `NavierStokes.Profiles.Residual.Stress.Stability` are used here: the perturbation
identity at viscosity one (`residual_add_sub_on`), the Laplacian of a sum
(`spatialLaplacian_add_on`), and the three lemmas that write the time derivative, the Laplacian
and the pressure gradient through the derivative on space-time (`temporalDerivative_eq_full`,
`spatialLaplacian_eq_full`, `pressureGradient_eq_full`). The field `c(t) g(t, x)` is
`NavierStokesR3.TimeCut.cut c g` of the library.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space SpaceTime VelocityField PressureField
  temporalDerivative spatialDerivative advection spatialDivergence pressureGradient
  spatialLaplacian coordinateVector)
open NavierStokesR3.ProblemStatement (CandidateProperties navierStokesResidual
  UniformFiniteEnergy SquareIntegrableAtTime kineticEnergy)
open NavierStokesR3.TimeCut (cut)
open NavierStokes.ResidualStability (spaceRestriction timeJet laplaceJet pressureJet
  space_fderiv_eq_full)

open NavierStokes.ResidualStability (residual_add_sub_on spatialLaplacian_add_on
  temporalDerivative_eq_full spatialLaplacian_eq_full pressureGradient_eq_full)

/-! ## The residual of a sum at viscosity `ν` -/

/-- The linear part `∂ₜw - ν Δw + ∇r` of the change of the residual, through jets. -/
def linearJet (ν : ℝ) (w : VelocityField) (r : PressureField) : VelocityField := fun z ↦
  timeJet (fderiv ℝ w z) - ν • laplaceJet (fderiv ℝ (fderiv ℝ w) z) + pressureJet (fderiv ℝ r z)

/-- The residual at viscosity `ν` is the residual at viscosity one plus `(1 - ν) Δu`. -/
private theorem residual_eq_one_add (ν : ℝ) (u : VelocityField) (p : PressureField) (t : ℝ)
    (x : Space) : navierStokesResidual ν u p t x =
      NavierStokes.ProblemStatement.navierStokesResidual u p t x +
        (1 - ν) • spatialLaplacian u t x := by
  simp only [navierStokesResidual, NavierStokes.ProblemStatement.navierStokesResidual]
  module

/-- **The residual of a sum.** On an open set on which `u`, `p`, `w`, `r` are smooth, the
residual of `(u + w, p + r)` at viscosity `ν` is the residual of `(u, p)` plus
`∂ₜw - ν Δw + ∇r + (w · ∇)u + (u · ∇)w + (w · ∇)w`, written with the derivatives on
space-time.

Why it matters: the correction of the force of the companion is read off this identity
(`residual_velocity_pressure`); the identity of the library, `residual_add_sub_on`, is at
viscosity one.

Proof idea: the residual at viscosity `ν` is the residual at viscosity one plus `(1 - ν) Δu`.
Apply `residual_add_sub_on` and the additivity of the Laplacian, and write the time derivative,
the Laplacian and the gradients through the derivative on space-time. -/
theorem residual_add {U : Set SpaceTime} (hU : IsOpen U) {u w : VelocityField}
    {p r : PressureField} (hu : ContDiffOn ℝ ∞ u U) (hw : ContDiffOn ℝ ∞ w U)
    (hp : ContDiffOn ℝ ∞ p U) (hr : ContDiffOn ℝ ∞ r U) (ν : ℝ) {z : SpaceTime} (hz : z ∈ U) :
    navierStokesResidual ν (fun y ↦ u y + w y) (fun y ↦ p y + r y) z.1 z.2 =
      navierStokesResidual ν u p z.1 z.2 + (linearJet ν w r z +
        spaceRestriction Space (fderiv ℝ u z) (w z) +
        spaceRestriction Space (fderiv ℝ w z) (u z) +
        spaceRestriction Space (fderiv ℝ w z) (w z)) := by
  -- the identity at viscosity one, and the Laplacian of the sum
  have h1 := residual_add_sub_on hU hu hw hp hr hz
  have h2 := spatialLaplacian_add_on hU hu hw hz
  have hwd : DifferentiableAt ℝ w z :=
    (hw.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hud : DifferentiableAt ℝ u z :=
    (hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  -- the operators through the derivative on space-time
  have h3 : temporalDerivative w z.1 z.2 = timeJet (fderiv ℝ w z) :=
    temporalDerivative_eq_full hwd
  have h4 := spatialLaplacian_eq_full hU hw hz
  have h5 := pressureGradient_eq_full hU hr hz
  have h6 : spatialDerivative u z.1 z.2 = spaceRestriction Space (fderiv ℝ u z) :=
    space_fderiv_eq_full hud
  have h7 : spatialDerivative w z.1 z.2 = spaceRestriction Space (fderiv ℝ w z) :=
    space_fderiv_eq_full hwd
  -- pass to viscosity one on both sides and collect the terms
  rw [residual_eq_one_add, residual_eq_one_add, h2, eq_add_of_sub_eq h1, h3, h4, h5, h6, h7]
  unfold linearJet
  module

/-! ## Fields on a time slab -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A field that is smooth on `[0, 1) × ℝ³` and vanishes outside a compact set `K` of space at
every time of `[0, 1)`. The velocity and the pressure of a flow of Theorem 1.1 are such
fields. -/
structure SlabField (g : SpaceTime → F) (K : Set Space) : Prop where
  /-- The field is smooth on `[0, 1) × ℝ³`. -/
  smooth : ContDiffOn ℝ ∞ g (Ico (0 : ℝ) 1 ×ˢ (univ : Set Space))
  /-- The set `K` is compact. -/
  compact : IsCompact K
  /-- At every time of `[0, 1)` the field vanishes outside `K`. -/
  support : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∉ K, g (t, x) = 0

variable {g : SpaceTime → F} {K : Set Space}

/-- A slab field is smooth at every point with `0 < t < 1`. -/
theorem SlabField.contDiffAt (hg : SlabField g K) {z : SpaceTime} (hz : z.1 ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ g z :=
  NavierStokes.ProblemStatement.smooth_at_interior hg.smooth hz z.2

/-- A slab field multiplied by a smooth function of time that vanishes outside a compact
interval `[a, b]` of `(0, 1)` is smooth on space-time. -/
theorem SlabField.contDiff_cut (hg : SlabField g K) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hcz : ∀ t, t ∉ Icc a b → c t = 0) :
    ContDiff ℝ ∞ (cut c g) :=
  NavierStokesR3.TimeCut.cut_contDiff hc (half_pos ha) (by linarith : (b + 1) / 2 < 1)
    (fun t ht ↦ hcz t fun h ↦ by linarith [h.1, half_lt_self ha])
    (fun t ht ↦ hcz t fun h ↦ by linarith [h.2])
    (hg.smooth.mono (prod_mono Ioo_subset_Ico_self subset_rfl))

/-- A slab field multiplied by a function of time that vanishes outside a compact interval
`[a, b]` of `(0, 1)` has compact support. -/
theorem SlabField.hasCompactSupport_cut (hg : SlabField g K) {c : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) (hcz : ∀ t, t ∉ Icc a b → c t = 0) :
    HasCompactSupport (cut c g) := by
  refine HasCompactSupport.intro (isCompact_Icc.prod hg.compact) (K := Icc a b ×ˢ K)
    fun z hz ↦ ?_
  simp only [cut]
  by_cases h1 : z.1 ∈ Icc a b
  · have h2 : z.2 ∉ K := fun h2 ↦ hz ⟨h1, h2⟩
    have h3 : g (z.1, z.2) = 0 :=
      hg.support z.1 ⟨(ha.trans_le h1.1).le, h1.2.trans_lt hb⟩ z.2 h2
    rw [show g z = g (z.1, z.2) from rfl, h3, smul_zero]
  · rw [hcz _ h1, zero_smul]

/-- The field `wide n(t) g` is smooth on space-time. -/
theorem SlabField.contDiff_cut_wide (hg : SlabField g K) (n : ℤ) :
    ContDiff ℝ ∞ (cut (wide n) g) := by
  obtain ⟨a, b, ha, -, hb, hz⟩ := exists_Icc_wide n
  exact hg.contDiff_cut (contDiff_wide n) ha hb hz

/-- The field `wide n(t) g` has compact support. -/
theorem SlabField.hasCompactSupport_cut_wide (hg : SlabField g K) (n : ℤ) :
    HasCompactSupport (cut (wide n) g) := by
  obtain ⟨a, b, ha, -, hb, hz⟩ := exists_Icc_wide n
  exact hg.hasCompactSupport_cut ha hb hz

/-- The field `wide n(t) g` is smooth with bounded derivatives. -/
theorem SlabField.boundedSmooth_cut_wide (hg : SlabField g K) (n : ℤ) :
    BoundedSmooth (cut (wide n) g) :=
  .of_hasCompactSupport (hg.contDiff_cut_wide n) (hg.hasCompactSupport_cut_wide n)

/-! ## The corrections of one time slab -/

/-- The correction number `n` of the field `g` with the width `ρ`:
`bump n(t) (mollify ρ (wide n(t) g) - wide n(t) g)`. -/
def piece (g : SpaceTime → F) (n : ℤ) (ρ : ℝ) : SpaceTime → F := fun z ↦
  bump n z.1 • (mollify ρ (cut (wide n) g) z - cut (wide n) g z)

/-- The corrections of a slab field are small in the width. -/
theorem SlabField.small_piece [CompleteSpace F] (hg : SlabField g K) (n : ℤ) :
    Small widths abs (piece g n) :=
  (Small.mollify_sub (hg.contDiff_cut_wide n) (hg.hasCompactSupport_cut_wide n)).time_smul
    (.of_hasCompactSupport (contDiff_bump n) (hasCompactSupport_bump n))

/-- A correction vanishes at the times at which its bump vanishes. -/
theorem piece_eq_zero (g : SpaceTime → F) {n : ℤ} (ρ : ℝ) {z : SpaceTime}
    (h : bump n z.1 = 0) : piece g n ρ z = 0 := by
  simp only [piece]
  rw [h, zero_smul]

/-- The cross terms `(D · ∇)W + (W · ∇)D` of the correction `D = piece u n ρ` with
`W = wide n(t) u`. -/
def crossPiece (u : VelocityField) (n : ℤ) (ρ : ℝ) : VelocityField := fun z ↦
  spaceRestriction Space (fderiv ℝ (cut (wide n) u) z) (piece u n ρ z) +
    spaceRestriction Space (fderiv ℝ (piece u n ρ) z) (cut (wide n) u z)

variable {u : VelocityField} {p : PressureField}

/-- The cross terms of the corrections are small in the width. -/
theorem SlabField.small_crossPiece (hu : SlabField u K) (n : ℤ) :
    Small widths abs (crossPiece u n) :=
  ((hu.small_piece n).bilin_right (spaceRestriction Space) (hu.boundedSmooth_cut_wide n).fderiv).add
    ((hu.small_piece n).fderiv.bilin_left (spaceRestriction Space) (hu.boundedSmooth_cut_wide n))

/-- The spatial derivative of a correction vanishes at the times at which its bump vanishes. -/
private theorem spaceRestriction_fderiv_piece_eq_zero (hu : SlabField u K) {n : ℤ} (ρ : ℝ)
    {z : SpaceTime} (h : bump n z.1 = 0) :
    spaceRestriction Space (fderiv ℝ (piece u n ρ) z) = 0 := by
  have hd : DifferentiableAt ℝ (piece u n ρ) z :=
    ((hu.small_piece n).contDiff ρ).differentiable (by simp) z
  rw [← space_fderiv_eq_full hd]
  have hzero : (fun y : Space ↦ piece u n ρ (z.1, y)) = fun _ ↦ 0 :=
    funext fun y ↦ piece_eq_zero u ρ (z := (z.1, y)) h
  rw [hzero]
  simp

/-- **The cross terms of a correction are those with the flow itself.** At a time
`0 < t < 1`, where `wide n(t) = 1` as soon as `bump n(t) ≠ 0`:
`crossPiece u n ρ = (D · ∇)u + (u · ∇)D` for `D = piece u n ρ`. -/
theorem SlabField.crossPiece_eq (hu : SlabField u K) (n : ℤ) (ρ : ℝ) {z : SpaceTime}
    (hz : z.1 ∈ Ioo (0 : ℝ) 1) :
    crossPiece u n ρ z = spaceRestriction Space (fderiv ℝ u z) (piece u n ρ z) +
      spaceRestriction Space (fderiv ℝ (piece u n ρ) z) (u z) := by
  unfold crossPiece
  by_cases hb : bump n z.1 = 0
  -- where the bump vanishes, the correction and its spatial derivative vanish
  · rw [piece_eq_zero u ρ hb, spaceRestriction_fderiv_piece_eq_zero hu ρ hb]
    simp
  -- where the bump is not zero, `wide n = 1` at this time: `wide n(t) u` is `u` on the slice
  · have hw : wide n z.1 = 1 := wide_eq_one hb
    have hud : DifferentiableAt ℝ u z := (hu.contDiffAt hz).differentiableAt (by simp)
    have hWd : DifferentiableAt ℝ (cut (wide n) u) z :=
      (hu.contDiff_cut_wide n).differentiable (by simp) z
    have h1 : spaceRestriction Space (fderiv ℝ (cut (wide n) u) z) =
        spaceRestriction Space (fderiv ℝ u z) := by
      rw [← space_fderiv_eq_full hWd, ← space_fderiv_eq_full hud]
      congr 1
      funext y
      simp only [cut]
      rw [hw, one_smul]
    have h2 : cut (wide n) u z = u z := by
      simp only [cut]
      rw [hw, one_smul]
    rw [h1, h2]

/-! ## The widths -/

/-- Widths `ρ n > 0` for which the corrections of the velocity, of the pressure and the cross
terms have summable jets. -/
structure Admissible (u : VelocityField) (p : PressureField) (ρ : ℤ → ℝ) : Prop where
  /-- The widths are positive. -/
  pos : ∀ n, 0 < ρ n
  /-- The corrections of the velocity have summable jets. -/
  vel : SummableJets fun n ↦ piece u n (ρ n)
  /-- The corrections of the pressure have summable jets. -/
  pre : SummableJets fun n ↦ piece p n (ρ n)
  /-- The cross terms have summable jets. -/
  cross : SummableJets fun n ↦ crossPiece u n (ρ n)

/-- **All small widths are admissible, with prescribed bounds for the corrections of velocity
and pressure.** For a
velocity and a pressure that are slab fields and positive numbers `ε n` there are thresholds
`δ n > 0` such that all widths `ρ` with `0 < ρ n ≤ δ n` for every `n` are admissible, and for them
the weighted jets of order `k ≤ |n|` with weight exponent `N ≤ |n|` of the corrections of the
time slab `n` are at most `ε n`; for `k = N = 0` these are the corrections themselves. The bounds
`ε n` are for the corrections of the velocity and of the pressure; the cross terms are summable
and have no prescribed bound.

Why it matters: admissible widths exist, and the corrections of velocity and pressure can be
made as small as prescribed on each time slab; `exists_analyticCompanion` of
`NavierStokes.AnalyticForce.Theorem` uses both.

Proof idea: on each slab the corrections and the cross terms are small in the width
(`SlabField.small_piece`, `SlabField.small_crossPiece`), so `Small.exists_width` gives a
threshold below which the jets of order and weight exponent at most `|n|` are at most
`min (2^(-|n|)) (ε n)`, and at most `2^(-|n|)` for the cross terms. `SummableJets.of_small` then
gives the summable jets. -/
@[answers analytic : lemma]
theorem exists_admissible {K' : Set Space} (hu : SlabField u K) (hp : SlabField p K')
    {ε : ℤ → ℝ} (hε : ∀ n, 0 < ε n) : ∃ δ : ℤ → ℝ, (∀ n, 0 < δ n) ∧ ∀ ρ : ℤ → ℝ,
      (∀ n, 0 < ρ n ∧ ρ n ≤ δ n) → Admissible u p ρ ∧
        ∀ n : ℤ, ∀ k ≤ n.natAbs, ∀ N ≤ n.natAbs, ∀ z : SpaceTime,
          (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (piece u n (ρ n)) z‖ ≤ ε n ∧
          (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (piece p n (ρ n)) z‖ ≤ ε n := by
  -- for each slab: one threshold for the corrections of velocity, pressure and the cross terms
  have key : ∀ n : ℤ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ r : ℝ, |r| ≤ δ →
      (∀ k ≤ n.natAbs, ∀ N ≤ n.natAbs, ∀ z : SpaceTime,
        (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (piece u n r) z‖ ≤
          min ((1 / 2 : ℝ) ^ n.natAbs) (ε n)) ∧
      (∀ k ≤ n.natAbs, ∀ N ≤ n.natAbs, ∀ z : SpaceTime,
        (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (piece p n r) z‖ ≤
          min ((1 / 2 : ℝ) ^ n.natAbs) (ε n)) ∧
      (∀ k ≤ n.natAbs, ∀ N ≤ n.natAbs, ∀ z : SpaceTime,
        (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (crossPiece u n r) z‖ ≤
          (1 / 2 : ℝ) ^ n.natAbs) := by
    intro n
    have hh : (0 : ℝ) < (1 / 2 : ℝ) ^ n.natAbs := by positivity
    have hmin : (0 : ℝ) < min ((1 / 2 : ℝ) ^ n.natAbs) (ε n) := lt_min hh (hε n)
    obtain ⟨δ₁, h1, h1', H1⟩ := (hu.small_piece n).exists_width n.natAbs hmin
    obtain ⟨δ₂, h2, -, H2⟩ := (hp.small_piece n).exists_width n.natAbs hmin
    obtain ⟨δ₃, h3, -, H3⟩ := (hu.small_crossPiece n).exists_width n.natAbs hh
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min h1 (lt_min h2 h3), (min_le_left _ _).trans h1',
      fun r hr ↦ ⟨?_, ?_, ?_⟩⟩
    · exact H1 r (hr.trans (min_le_left _ _))
    · exact H2 r (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact H3 r (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- widths below the thresholds: summable jets, and the prescribed bounds
  choose δ hpos hle hall using key
  refine ⟨δ, hpos, fun ρ hρ ↦ ?_⟩
  have hr : ∀ n, |ρ n| ≤ δ n := fun n ↦ by
    rw [abs_of_pos (hρ n).1]
    exact (hρ n).2
  have habs : ∀ n, |ρ n| ≤ 1 := fun n ↦ (hr n).trans (hle n)
  have hv := fun n ↦ (hall n (ρ n) (hr n)).1
  have hpr := fun n ↦ (hall n (ρ n) (hr n)).2.1
  have hc := fun n ↦ (hall n (ρ n) (hr n)).2.2
  refine ⟨⟨fun n ↦ (hρ n).1,
    .of_small (fun n ↦ hu.small_piece n) habs fun n k hk N hN z ↦
      (hv n k hk N hN z).trans (min_le_left _ _),
    .of_small (fun n ↦ hp.small_piece n) habs fun n k hk N hN z ↦
      (hpr n k hk N hN z).trans (min_le_left _ _),
    .of_small (fun n ↦ hu.small_crossPiece n) habs hc⟩, fun n k hk N hN z ↦
      ⟨(hv n k hk N hN z).trans (min_le_right _ _),
        (hpr n k hk N hN z).trans (min_le_right _ _)⟩⟩

/-- Near a point at whose time `bump n₀` is not zero, the sum of the corrections is the sum of
the corrections of the time slabs `n₀ - 1`, `n₀` and `n₀ + 1`. -/
theorem eventually_tsum_piece (g : SpaceTime → F) (ρ : ℤ → ℝ) {n₀ : ℤ} {z : SpaceTime}
    (h : bump n₀ z.1 ≠ 0) : (fun w ↦ ∑' n, piece g n (ρ n) w) =ᶠ[𝓝 z]
      fun w ↦ ∑ n ∈ Finset.Icc (n₀ - 1) (n₀ + 1), piece g n (ρ n) w := by
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_bump_eq_zero h)] with w hw
  exact tsum_eq_sum fun n hn ↦ piece_eq_zero g (ρ n) (hw n hn)

/-- **Weighted jets of the sum of the corrections.** At a point at whose time `bump n₀` is not
zero, a bound `c` for one weighted jet of the corrections of the time slabs `n₀ - 1`, `n₀` and
`n₀ + 1` gives the bound `3 c` for that weighted jet of the sum of all corrections. -/
theorem weighted_iteratedFDeriv_tsum_piece_le {g : SpaceTime → F} {ρ : ℤ → ℝ}
    (hg : ∀ n, ContDiff ℝ ∞ (piece g n (ρ n))) {n₀ : ℤ} {z : SpaceTime} (h : bump n₀ z.1 ≠ 0)
    {k N : ℕ} {c : ℝ} (hb : ∀ n ∈ Finset.Icc (n₀ - 1) (n₀ + 1),
      (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (piece g n (ρ n)) z‖ ≤ c) :
    (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (fun w ↦ ∑' n, piece g n (ρ n) w) z‖ ≤ 3 * c := by
  -- near the point the sum has three terms; the jet of a finite sum is the sum of the jets
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (eventually_tsum_piece g ρ h) k).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply fun n _ ↦ ((hg n).of_le (mod_cast le_top)).contDiffAt]
  have hpos : 0 ≤ (1 + ‖z.2‖) ^ N := by positivity
  have hcard : (Finset.Icc (n₀ - 1) (n₀ + 1)).card = 3 := by
    rw [Int.card_Icc]
    omega
  calc (1 + ‖z.2‖) ^ N *
        ‖∑ n ∈ Finset.Icc (n₀ - 1) (n₀ + 1), iteratedFDeriv ℝ k (piece g n (ρ n)) z‖
      ≤ (1 + ‖z.2‖) ^ N *
          ∑ n ∈ Finset.Icc (n₀ - 1) (n₀ + 1), ‖iteratedFDeriv ℝ k (piece g n (ρ n)) z‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hpos
    _ = ∑ n ∈ Finset.Icc (n₀ - 1) (n₀ + 1),
          (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (piece g n (ρ n)) z‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _n ∈ Finset.Icc (n₀ - 1) (n₀ + 1), c := Finset.sum_le_sum hb
    _ = 3 * c := by rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]

/-- **The sum of the corrections is small toward the ends.** Let the corrections
`piece g n (ρ n)` be smooth, let their weighted jets of order `k ≤ |n|` with weight exponent
`N ≤ |n|` be at most `ε n`, and let `ε n ≤ η t / 3` at the times `t` at which `wide n` is not
zero. Then the sum of the corrections is at most `η t` at every time `0 < t < 1`, and for every
`j` its weighted derivatives of order at most `j` are at most `η t` at the times outside a
compact interval inside `(0, 1)` that depends on `j` (`SmallAtEnds`).

Why it matters: it turns the bounds `ε n` on the slabs into closeness of the companion to the
flow below a function `η` of time (`exists_analyticCompanion` of
`NavierStokes.AnalyticForce.Theorem`).

Proof idea: near a time at which `bump n₀` is not zero all corrections other than `n₀ - 1`,
`n₀`, `n₀ + 1` vanish, so a weighted jet of the sum is at most three times a bound for these
three (`weighted_iteratedFDeriv_tsum_piece_le`). For the derivatives up to the order `j`, at
the times outside the interval of `exists_Icc_natAbs_le` for `j + 1` these three indices have
`j ≤ |n|`. -/
@[answers analytic : lemma]
theorem smallAtEnds_tsum_piece {g : SpaceTime → F} {ρ : ℤ → ℝ}
    (hg : ∀ n, ContDiff ℝ ∞ (piece g n (ρ n))) {ε : ℤ → ℝ}
    (hε : ∀ n : ℤ, ∀ k ≤ n.natAbs, ∀ N ≤ n.natAbs, ∀ z : SpaceTime,
      (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (piece g n (ρ n)) z‖ ≤ ε n)
    {η : ℝ → ℝ} (hη : ∀ n t, wide n t ≠ 0 → ε n ≤ η t / 3) :
    SmallAtEnds η fun z ↦ ∑' n, piece g n (ρ n) z := by
  refine ⟨fun t ht x ↦ ?_, fun j ↦ ?_⟩
  -- the values: the case `k = N = 0` of the bound for the three slabs near the time
  · obtain ⟨n₀, hn₀⟩ := exists_bump_ne_zero ht
    have h := weighted_iteratedFDeriv_tsum_piece_le hg (z := (t, x)) hn₀ (k := 0) (N := 0)
      fun n hn ↦ (hε n 0 (Nat.zero_le _) 0 (Nat.zero_le _) (t, x)).trans
        (hη n t (wide_pos hn₀ hn).ne')
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    linarith
  -- the derivatives up to the order `j`: outside `[a, b]` the three slabs have `j ≤ |n|`
  · obtain ⟨a, b, ha, -, hb, hab⟩ := exists_Icc_natAbs_le (j + 1)
    refine ⟨a, b, ha, hb, fun t ht hnot x k hk ↦ ?_⟩
    obtain ⟨n₀, hn₀⟩ := exists_bump_ne_zero ht
    have hj := hab t hnot n₀ hn₀
    have h := weighted_iteratedFDeriv_tsum_piece_le hg (z := (t, x)) hn₀ (k := k) (N := j)
      fun n hn ↦ by
        have hnj : j ≤ n.natAbs := by
          rw [Finset.mem_Icc] at hn
          omega
        exact (hε n k (hk.trans hnj) j hnj (t, x)).trans (hη n t (wide_pos hn₀ hn).ne')
    linarith

/-! ## The companion fields -/

/-- The correction of the velocity: the sum of the corrections of the time slabs. -/
def velCorr (u : VelocityField) (ρ : ℤ → ℝ) : VelocityField := fun z ↦ ∑' n, piece u n (ρ n) z

/-- The correction of the pressure. -/
def preCorr (p : PressureField) (ρ : ℤ → ℝ) : PressureField := fun z ↦ ∑' n, piece p n (ρ n) z

/-- The sum of the cross terms of the time slabs. -/
def crossSum (u : VelocityField) (ρ : ℤ → ℝ) : VelocityField := fun z ↦
  ∑' n, crossPiece u n (ρ n) z

/-- The correction of the force: `∂ₜd - ν Δd + ∇q + (d · ∇)u + (u · ∇)d + (d · ∇)d` for the
corrections `d` of the velocity and `q` of the pressure, with the two terms that contain `u`
written as `crossSum`. -/
def forceCorr (ν : ℝ) (u : VelocityField) (p : PressureField) (ρ : ℤ → ℝ) : VelocityField :=
  fun z ↦ linearJet ν (velCorr u ρ) (preCorr p ρ) z + crossSum u ρ z +
    spaceRestriction Space (fderiv ℝ (velCorr u ρ) z) (velCorr u ρ z)

/-- The velocity of the companion flow. -/
def velocity (u : VelocityField) (ρ : ℤ → ℝ) : VelocityField := fun z ↦ u z + velCorr u ρ z

/-- The pressure of the companion flow. -/
def pressure (p : PressureField) (ρ : ℤ → ℝ) : PressureField := fun z ↦ p z + preCorr p ρ z

/-- The force of the companion flow. -/
def force (ν : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField) (ρ : ℤ → ℝ) :
    VelocityField := fun z ↦ f z + forceCorr ν u p ρ z

variable {ρ : ℤ → ℝ} {ν : ℝ}

/-- For admissible widths the correction of the velocity is a decaying field.

Why it matters: the companion velocity differs from the velocity of the flow by a smooth field
that is bounded and decays in space; the energy and the speed in `smoothBlowup_companion` are
controlled with this.

Proof idea: the corrections of the time slabs have summable jets by admissibility, and the sum
of such a sequence is decaying (`SummableJets.decaying_tsum`). -/
theorem decaying_velCorr (hρ : Admissible u p ρ) : Decaying (velCorr u ρ) := hρ.vel.decaying_tsum

/-- For admissible widths the correction of the pressure is a decaying field.

Why it matters: the companion pressure is smooth where the pressure of the flow is smooth, and
the gradient of the correction enters the correction of the force.

Proof idea: as for the velocity, by `SummableJets.decaying_tsum`. -/
theorem decaying_preCorr (hρ : Admissible u p ρ) : Decaying (preCorr p ρ) := hρ.pre.decaying_tsum

/-- For admissible widths and every real viscosity `ν`, the correction of the force is a decaying
field: it is smooth on space-time, and each of its derivatives in `(t, x)`, times every power
of `1 + ‖x‖`, is bounded.

Why it matters: the companion force differs from the force of the flow by a smooth field that
decays in space with all derivatives; `NavierStokes.AnalyticForce.ClayForce` derives its decay
condition for the companion force from this (`forceConditionDecay_companion`).

Proof idea: `forceCorr` is a sum of five terms: three continuous linear maps of derivatives of
the decaying corrections, the sum of the cross terms, which has summable jets by admissibility,
and the bilinear term `(d · ∇)d`. The class `Decaying` is closed under these operations. -/
@[answers analytic : lemma]
theorem decaying_forceCorr (hρ : Admissible u p ρ) (ν : ℝ) : Decaying (forceCorr ν u p ρ) := by
  have hd := decaying_velCorr hρ
  have hq := decaying_preCorr hρ
  -- the five terms of `forceCorr` are decaying
  have h1 : Decaying fun z ↦ timeJet (fderiv ℝ (velCorr u ρ) z) := hd.fderiv.clm_comp timeJet
  have h2 : Decaying fun z ↦ (-ν • laplaceJet) (fderiv ℝ (fderiv ℝ (velCorr u ρ)) z) :=
    hd.fderiv.fderiv.clm_comp (-ν • laplaceJet)
  have h3 : Decaying fun z ↦ pressureJet (fderiv ℝ (preCorr p ρ) z) :=
    hq.fderiv.clm_comp pressureJet
  have h4 : Decaying (crossSum u ρ) := hρ.cross.decaying_tsum
  have h5 : Decaying fun z ↦
      spaceRestriction Space (fderiv ℝ (velCorr u ρ) z) (velCorr u ρ z) :=
    hd.fderiv.bilin_left (spaceRestriction Space) hd.boundedSmooth
  have h := (((h1.add h2).add h3).add h4).add h5
  -- `forceCorr` is their sum
  have heq : forceCorr ν u p ρ = fun z ↦ timeJet (fderiv ℝ (velCorr u ρ) z) +
      (-ν • laplaceJet) (fderiv ℝ (fderiv ℝ (velCorr u ρ)) z) +
      pressureJet (fderiv ℝ (preCorr p ρ) z) + crossSum u ρ z +
      spaceRestriction Space (fderiv ℝ (velCorr u ρ) z) (velCorr u ρ z) := by
    funext z
    simp only [forceCorr, linearJet, smul_apply, neg_smul]
    abel
  rw [heq]
  exact h

/-- The correction of the velocity vanishes at the times outside `(0, 1)`.

Why it matters: the companion velocity is the velocity of the flow at these times, for example
at time zero (used in `analyticCompanion` of `NavierStokes.AnalyticForce.Theorem`).

Proof idea: every `bump n` vanishes at these times, so every term of the sum is zero. -/
theorem velCorr_eq_zero (u : VelocityField) (ρ : ℤ → ℝ) {z : SpaceTime}
    (hz : z.1 ∉ Ioo (0 : ℝ) 1) : velCorr u ρ z = 0 := by
  simp only [velCorr]
  rw [tsum_congr fun n ↦ piece_eq_zero u (ρ n) (bump_eq_zero hz), tsum_zero]

/-- The correction of the pressure vanishes at the times outside `(0, 1)`.

Why it matters: the companion pressure is the pressure of the flow at these times.

Proof idea: every `bump n` vanishes at these times, so every term of the sum is zero. -/
theorem preCorr_eq_zero (p : PressureField) (ρ : ℤ → ℝ) {z : SpaceTime}
    (hz : z.1 ∉ Ioo (0 : ℝ) 1) : preCorr p ρ z = 0 := by
  simp only [preCorr]
  rw [tsum_congr fun n ↦ piece_eq_zero p (ρ n) (bump_eq_zero hz), tsum_zero]

/-- The set of the times outside `[0, 1]`, in space-time. -/
private def outside : Set SpaceTime := {z | z.1 < 0 ∨ 1 < z.1}

/-- The set of the times outside `[0, 1]` is open. -/
private theorem isOpen_outside : IsOpen outside :=
  (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_const continuous_fst)

/-- Every point with a time outside `(0, 1)` is in the closure of the times outside `[0, 1]`. -/
private theorem mem_closure_outside {z : SpaceTime} (hz : z.1 ∉ Ioo (0 : ℝ) 1) :
    z ∈ closure outside := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  by_cases h0 : z.1 ≤ 0
  -- a time `t ≤ 0`: the point with the time `t - ε / 2` is outside, at distance `ε / 2`
  · refine ⟨(z.1 - ε / 2, z.2), Or.inl (by simp only; linarith), ?_⟩
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq]
    rw [max_eq_left (abs_nonneg _), show z.1 - (z.1 - ε / 2) = ε / 2 by ring,
      abs_of_pos (half_pos hε)]
    linarith
  -- otherwise `t ≥ 1`: take the time `t + ε / 2`
  · have h1 : 1 ≤ z.1 := by
      by_contra h1
      exact hz ⟨not_le.1 h0, not_le.1 h1⟩
    refine ⟨(z.1 + ε / 2, z.2), Or.inr (by simp only; linarith), ?_⟩
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq]
    rw [max_eq_left (abs_nonneg _), show z.1 - (z.1 + ε / 2) = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    linarith

/-- A field that vanishes near a point has derivative zero there. -/
private theorem fderiv_eq_zero_of_eventuallyEq {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {w : SpaceTime → G} {z : SpaceTime} (h : w =ᶠ[𝓝 z] fun _ ↦ 0) :
    fderiv ℝ w z = 0 := by
  rw [h.fderiv_eq]
  simp

/-- For a velocity that is a slab field and admissible widths, the correction of the force
vanishes at the times outside `(0, 1)`.

Why it matters: the companion force is the force of the flow at these times; the decay
condition in `NavierStokes.AnalyticForce.ClayForce` uses it for the times `t ≥ 1`.

Proof idea: at the times outside `[0, 1]` the corrections of velocity and pressure vanish on an
open set, so their derivatives vanish, and the cross terms vanish term by term. The times `0`
and `1` follow because `forceCorr` is continuous. -/
theorem forceCorr_eq_zero (hu : SlabField u K) (hρ : Admissible u p ρ) (ν : ℝ) {z : SpaceTime}
    (hz : z.1 ∉ Ioo (0 : ℝ) 1) : forceCorr ν u p ρ z = 0 := by
  have hcont : Continuous (forceCorr ν u p ρ) :=
    (decaying_forceCorr hρ ν).boundedSmooth.contDiff.continuous
  -- by continuity it is enough to prove it at the times outside `[0, 1]`
  refine (isClosed_eq hcont continuous_const).closure_subset_iff.2 (fun w hw ↦ ?_)
    (mem_closure_outside hz)
  have hw1 : w.1 ∉ Ioo (0 : ℝ) 1 := fun h ↦ by
    rcases hw with h0 | h1
    · exact absurd h.1 (not_lt.2 h0.le)
    · exact absurd h.2 (not_lt.2 h1.le)
  have hnhds : outside ∈ 𝓝 w := isOpen_outside.mem_nhds hw
  have hout : ∀ w' ∈ outside, w'.1 ∉ Ioo (0 : ℝ) 1 := fun w' hw' h ↦ by
    rcases hw' with h0 | h1
    · exact absurd h.1 (not_lt.2 h0.le)
    · exact absurd h.2 (not_lt.2 h1.le)
  -- near such a point the corrections of velocity and pressure vanish, with their derivatives
  have hd : velCorr u ρ =ᶠ[𝓝 w] fun _ ↦ 0 :=
    Filter.eventually_of_mem hnhds fun w' hw' ↦ velCorr_eq_zero u ρ (hout w' hw')
  have hq : preCorr p ρ =ᶠ[𝓝 w] fun _ ↦ 0 :=
    Filter.eventually_of_mem hnhds fun w' hw' ↦ preCorr_eq_zero p ρ (hout w' hw')
  have hdd : fderiv ℝ (velCorr u ρ) =ᶠ[𝓝 w] fun _ ↦ 0 := by
    filter_upwards [hd.eventually_nhds] with w' hw'
    exact fderiv_eq_zero_of_eventuallyEq hw'
  -- the cross terms vanish term by term
  have hc : crossSum u ρ w = 0 := by
    simp only [crossSum]
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    have hb : bump n w.1 = 0 := bump_eq_zero hw1
    simp only [crossPiece]
    rw [piece_eq_zero u (ρ n) hb, spaceRestriction_fderiv_piece_eq_zero hu (ρ n) hb]
    simp
  change forceCorr ν u p ρ w = 0
  simp only [forceCorr, linearJet]
  rw [fderiv_eq_zero_of_eventuallyEq hd, fderiv_eq_zero_of_eventuallyEq hdd,
    fderiv_eq_zero_of_eventuallyEq hq, hc]
  simp

/-- The velocity of a flow of Theorem 1.1 is a slab field.

Why it matters: the statements of this file for slab fields apply to the flows of Theorem 1.1.

Proof idea: the smoothness and the compact set are among the properties of Theorem 1.1, and a
point outside `K` is outside the closed support of the time slice. -/
theorem slabField_velocity {f : VelocityField} (h : CandidateProperties ν u p f K) :
    SlabField u K :=
  ⟨h.velocity_smooth, h.support_compact, fun t ht _ hx ↦
    image_eq_zero_of_notMem_tsupport (f := fun y ↦ u (t, y)) fun hmem ↦
      hx (h.velocity_support t ht hmem)⟩

/-- The pressure of a flow of Theorem 1.1 is a slab field.

Why it matters: as for the velocity; the compact set is the same `K`.

Proof idea: as for the velocity. -/
theorem slabField_pressure {f : VelocityField} (h : CandidateProperties ν u p f K) :
    SlabField p K :=
  ⟨h.pressure_smooth, h.support_compact, fun t ht _ hx ↦
    image_eq_zero_of_notMem_tsupport (f := fun y ↦ p (t, y)) fun hmem ↦
      hx (h.pressure_support t ht hmem)⟩

/-- **The residual of the companion fields.** For a velocity and a pressure that are slab
fields and admissible widths, the residual at viscosity `ν` of the companion velocity and
pressure at a time `0 < t < 1` is the residual of `(u, p)` plus the correction `forceCorr`.

Why it matters: it shows which force the companion fields need, the old residual plus
`forceCorr`; this is the reason for the definition of `force`.

Proof idea: `residual_add` on the open set `(0, 1) × ℝ³` with the corrections `velCorr u ρ` and
`preCorr p ρ`. The two terms with `u` are sums over the slabs, taken term by term, and each
term is the cross term of one slab (`SlabField.crossPiece_eq`). -/
@[answers analytic : lemma]
theorem residual_velocity_pressure {K' : Set Space} (hu : SlabField u K) (hp : SlabField p K')
    (hρ : Admissible u p ρ) (ν : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : Space) :
    navierStokesResidual ν (velocity u ρ) (pressure p ρ) t x =
      navierStokesResidual ν u p t x + forceCorr ν u p ρ (t, x) := by
  have hU : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space) ⊆ Ico (0 : ℝ) 1 ×ˢ (univ : Set Space) :=
    prod_mono Ioo_subset_Ico_self subset_rfl
  have hz : ((t, x) : SpaceTime) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space) := ⟨ht, mem_univ _⟩
  have hdS := (decaying_velCorr hρ).boundedSmooth.contDiff
  have hqS := (decaying_preCorr hρ).boundedSmooth.contDiff
  -- the residual of the sum on the open set `(0, 1) × ℝ³`
  have hres := residual_add hU (hu.smooth.mono hsub) hdS.contDiffOn
    (hp.smooth.mono hsub) hqS.contDiffOn ν hz
  -- the two terms with `u` are the sum of the cross terms
  have hcross : crossSum u ρ (t, x) =
      spaceRestriction Space (fderiv ℝ u (t, x)) (velCorr u ρ (t, x)) +
        spaceRestriction Space (fderiv ℝ (velCorr u ρ) (t, x)) (u (t, x)) := by
    have hs1 : Summable fun n ↦ piece u n (ρ n) (t, x) := hρ.vel.summable _
    have hs2 : Summable fun n ↦ fderiv ℝ (piece u n (ρ n)) (t, x) := hρ.vel.summable_fderiv _
    set A : Space →L[ℝ] Space := spaceRestriction Space (fderiv ℝ u (t, x)) with hA
    set E : (SpaceTime →L[ℝ] Space) →L[ℝ] Space :=
      (ContinuousLinearMap.apply ℝ Space (u (t, x))).comp (spaceRestriction Space) with hE
    -- each cross term through two continuous linear maps, which commute with the sums
    have hterm : ∀ n, crossPiece u n (ρ n) (t, x) =
        A (piece u n (ρ n) (t, x)) + E (fderiv ℝ (piece u n (ρ n)) (t, x)) :=
      fun n ↦ hu.crossPiece_eq n (ρ n) (z := (t, x)) ht
    simp only [crossSum]
    rw [tsum_congr hterm, (A.summable hs1).tsum_add (E.summable hs2), ← A.map_tsum hs1,
      ← E.map_tsum hs2, ← hρ.vel.fderiv_tsum (t, x)]
    rfl
  dsimp only at hres
  change navierStokesResidual ν (fun y ↦ u y + velCorr u ρ y) (fun y ↦ p y + preCorr p ρ y) t x =
    navierStokesResidual ν u p t x + forceCorr ν u p ρ (t, x)
  rw [hres]
  simp only [forceCorr]
  rw [hcross]
  abel

/-- **The momentum equation of the companion fields.** For a flow `(u, p, f, K)` with the
properties of Theorem 1.1 at viscosity `ν` and admissible widths, the residual of the companion
velocity and pressure at a time `0 < t < 1` is the companion force.

Why it matters: this is the momentum equation of the companion; the analyticity of the
companion force in `NavierStokes.AnalyticForce.Analytic` starts from it (`analyticOnNhd_force`).

Proof idea: `residual_velocity_pressure` and the momentum equation of the flow. -/
theorem residual_companion {f : VelocityField} (h : CandidateProperties ν u p f K)
    (hρ : Admissible u p ρ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : Space) :
    navierStokesResidual ν (velocity u ρ) (pressure p ρ) t x = force ν u p f ρ (t, x) := by
  rw [residual_velocity_pressure (slabField_velocity h) (slabField_pressure h) hρ ν ht x,
    h.navier_stokes t ht x]
  rfl

/-! ## The companion is a blowup in the class without support conditions -/

/-- The divergence, read off the derivative on space-time. -/
def divJet : (SpaceTime →L[ℝ] Space) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ Space ((0 : ℝ), coordinateVector i))

/-- The divergence of a field that is differentiable at a point is `divJet` of its
derivative. -/
theorem spatialDivergence_eq_divJet {w : VelocityField} {z : SpaceTime}
    (hw : DifferentiableAt ℝ w z) : spatialDivergence w z.1 z.2 = divJet (fderiv ℝ w z) := by
  unfold spatialDivergence spatialDerivative
  rw [space_fderiv_eq_full hw]
  simp [divJet, spaceRestriction]

/-- `divJet` vanishes on a derivative whose restriction to space vanishes. -/
private theorem divJet_eq_zero {L : SpaceTime →L[ℝ] Space}
    (h : spaceRestriction Space L = 0) : divJet L = 0 := by
  have h1 : ∀ v : Space, L ((0 : ℝ), v) = 0 := fun v ↦ by
    have h2 : spaceRestriction Space L v = 0 := by rw [h]; rfl
    exact h2
  simp [divJet, h1]

/-- The divergence of a field multiplied by a function of time, read off the derivative on
space-time. -/
private theorem divJet_fderiv_cut {c : ℝ → ℝ} {w : VelocityField} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z.1) (hw : DifferentiableAt ℝ w z) :
    divJet (fderiv ℝ (cut c w) z) = c z.1 * divJet (fderiv ℝ w z) := by
  have hcw : DifferentiableAt ℝ (cut c w) z := (hc.comp z differentiableAt_fst).smul hw
  rw [← spatialDivergence_eq_divJet hcw, NavierStokesR3.TimeCut.spatialDivergence_cut,
    spatialDivergence_eq_divJet hw]

/-- The corrections of a divergence-free slab field are divergence free. -/
theorem SlabField.divJet_piece (hu : SlabField u K)
    (hdiv : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, spatialDivergence u t x = 0) (n : ℤ) (ρ : ℝ)
    (z : SpaceTime) : divJet (fderiv ℝ (piece u n ρ) z) = 0 := by
  have hW := hu.boundedSmooth_cut_wide n
  have hWd : Differentiable ℝ (cut (wide n) u) := hW.contDiff.differentiable (by simp)
  have hwide : Differentiable ℝ (wide n) := (contDiff_wide n).differentiable (by simp)
  have hbump : Differentiable ℝ (bump n) := (contDiff_bump n).differentiable (by simp)
  -- the field `wide n(t) u` is divergence free
  have hWdiv : ∀ w : SpaceTime, divJet (fderiv ℝ (cut (wide n) u) w) = 0 := by
    intro w
    by_cases hw : w.1 ∈ Ioo (0 : ℝ) 1
    · have hud : DifferentiableAt ℝ u w := (hu.contDiffAt hw).differentiableAt (by simp)
      rw [divJet_fderiv_cut (hwide w.1) hud, ← spatialDivergence_eq_divJet hud,
        hdiv w.1 (Ioo_subset_Ico_self hw) w.2, mul_zero]
    · refine divJet_eq_zero ?_
      rw [← space_fderiv_eq_full (hWd w)]
      have hzero : (fun y : Space ↦ cut (wide n) u (w.1, y)) = fun _ ↦ 0 := by
        funext y
        simp only [cut]
        rw [wide_eq_zero hw, zero_smul]
      rw [hzero]
      simp
  -- so is its Gaussian average
  have hMdiv : ∀ w : SpaceTime, divJet (fderiv ℝ (mollify ρ (cut (wide n) u)) w) = 0 := by
    intro w
    obtain ⟨C, hC⟩ := hW.fderiv.exists_norm_le
    rw [fderiv_mollify hW ρ, ← mollify_clm_comp hW.fderiv.contDiff.continuous hC divJet ρ w]
    simp only [hWdiv]
    exact mollify_zero ρ w
  -- the correction is a function of time times the difference
  have hMd : Differentiable ℝ (mollify ρ (cut (wide n) u)) :=
    (hW.mollify ρ).contDiff.differentiable (by simp)
  have h1 : piece u n ρ =
      cut (bump n) fun y ↦ mollify ρ (cut (wide n) u) y - cut (wide n) u y := rfl
  rw [h1, divJet_fderiv_cut (hbump z.1) ((hMd z).fun_sub (hWd z)),
    fderiv_fun_sub (hMd z) (hWd z), map_sub, hMdiv z, hWdiv z, sub_zero, mul_zero]

/-- **The companion is a blowup of bounded energy.** For a flow `(u, p, f, K)` with the
properties of Theorem 1.1 at viscosity `ν` and admissible widths `ρ`, the companion fields
`velocity u ρ`, `pressure p ρ` with the force `force ν u p f ρ` are a smooth flow of bounded
energy on `[0, 1)` whose speed is bounded on `[0, T'] × ℝ³` for every `T' < 1` and unbounded near
time one in a ball: a flow of the class `NavierStokesR3.SmoothBlowup ν 1`.

Why it matters: the change to Gaussian averages keeps the blowup; the statements of
`NavierStokes.AnalyticForce.Theorem` on the companion start from here (`analyticCompanion`).

Proof idea: the momentum equation is `residual_companion`, and each correction of the velocity
is divergence free, because the Gaussian average commutes with the divergence
(`SlabField.divJet_piece`). The correction of the velocity is bounded and at most a constant
times `(1 + ‖x‖) ^ (-2)`, so the energy stays bounded, the speed stays bounded before time one,
and the speed stays unbounded near time one. -/
@[answers analytic : construction]
theorem smoothBlowup_companion {f : VelocityField} (h : CandidateProperties ν u p f K)
    (hρ : Admissible u p ρ) :
    NavierStokesR3.SmoothBlowup ν 1 (velocity u ρ) (pressure p ρ) (force ν u p f ρ) := by
  have hu := slabField_velocity h
  have hd := decaying_velCorr hρ
  have hq := decaying_preCorr hρ
  have hdS := hd.boundedSmooth.contDiff
  have hsb := (NavierStokesR3.blowupAt_one_iff.2 h).smoothBlowup
  obtain ⟨C₀, hC₀⟩ := hd.boundedSmooth.exists_norm_le
  refine ⟨h.velocity_smooth.add hdS.contDiffOn,
    h.pressure_smooth.add hq.boundedSmooth.contDiff.contDiffOn, fun t ht x ↦ ?_,
    fun t ht x ↦ residual_companion h hρ ht x, ?_, fun T' hT' ↦ ?_, ?_⟩
  · -- divergence free
    have hslice : DifferentiableAt ℝ (fun y : Space ↦ u (t, y)) x :=
      ((h.velocity_smooth.contDiff_prodMk_right ht).differentiable (by simp)) x
    have hdd : DifferentiableAt ℝ (velCorr u ρ) (t, x) := hdS.differentiable (by simp) _
    have hdslice : DifferentiableAt ℝ (fun y : Space ↦ velCorr u ρ (t, y)) x :=
      hdd.comp x (hasFDerivAt_prodMk_right t x).differentiableAt
    have hadd : spatialDivergence (velocity u ρ) t x =
        spatialDivergence u t x + spatialDivergence (velCorr u ρ) t x :=
      NavierStokes.MixedPeriodicAssembly.spatialDivergence_add hslice hdslice
    -- the divergence of the correction is the sum of the divergences of the pieces, all zero
    have hzero : spatialDivergence (velCorr u ρ) t x = 0 := by
      have h1 := spatialDivergence_eq_divJet hdd
      simp only at h1
      rw [h1]
      have h2 : fderiv ℝ (velCorr u ρ) (t, x) = ∑' n, fderiv ℝ (piece u n (ρ n)) (t, x) :=
        hρ.vel.fderiv_tsum (t, x)
      rw [h2, divJet.map_tsum (hρ.vel.summable_fderiv _)]
      exact (tsum_congr fun n ↦ hu.divJet_piece h.divergence_free n (ρ n) (t, x)).trans tsum_zero
    rw [hadd, h.divergence_free t ht x, hzero, add_zero]
  · -- bounded energy
    obtain ⟨E, hE, hen⟩ := h.energy_bounded
    obtain ⟨C, hC⟩ := (decaying_iff.1 hd).2 0 2
    have hC0 : 0 ≤ C := by
      have := hC (0, 0)
      exact (mul_nonneg (by positivity) (norm_nonneg _)).trans this
    have hwI : Integrable fun x : Space ↦ (1 + ‖x‖) ^ (-(4 : ℝ)) :=
      integrable_one_add_norm (by simp; norm_num)
    -- the square of the correction is at most `C² (1 + ‖x‖) ^ (-4)`, integrable on `ℝ³`
    have hdbound : ∀ t x, ‖velCorr u ρ (t, x)‖ ^ 2 ≤ C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
      intro t x
      have h1 := hC (t, x)
      rw [norm_iteratedFDeriv_zero] at h1
      have hpos : (0 : ℝ) < 1 + ‖x‖ := by linarith [norm_nonneg x]
      have h2 : ‖velCorr u ρ (t, x)‖ ≤ C / (1 + ‖x‖) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith [mul_comm ((1 + ‖x‖) ^ 2) ‖velCorr u ρ (t, x)‖]
      have h3 : (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ 4)⁻¹ := by
        rw [Real.rpow_neg hpos.le]
        norm_cast
      calc ‖velCorr u ρ (t, x)‖ ^ 2 ≤ (C / (1 + ‖x‖) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
            rw [h3]
            field_simp
    refine ⟨2 * E + C ^ 2 * ∫ x : Space, (1 + ‖x‖) ^ (-(4 : ℝ)), ?_, fun t ht ↦ ?_⟩
    · have : 0 ≤ ∫ x : Space, (1 + ‖x‖) ^ (-(4 : ℝ)) :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (by linarith [norm_nonneg x]) _
      positivity
    obtain ⟨hint, hle⟩ := hen t ht
    have hdom : Integrable fun x : Space ↦
        2 * ‖u (t, x)‖ ^ 2 + 2 * (C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ))) :=
      (hint.const_mul 2).add ((hwI.const_mul (C ^ 2)).const_mul 2)
    -- pointwise: `‖u + d‖² ≤ 2 ‖u‖² + 2 ‖d‖²`
    have hpt : ∀ x : Space, ‖velocity u ρ (t, x)‖ ^ 2 ≤
        2 * ‖u (t, x)‖ ^ 2 + 2 * (C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ))) := by
      intro x
      have h1 : ‖velocity u ρ (t, x)‖ ≤ ‖u (t, x)‖ + ‖velCorr u ρ (t, x)‖ := norm_add_le _ _
      have h2 := hdbound t x
      nlinarith [norm_nonneg (velocity u ρ (t, x)), norm_nonneg (u (t, x)),
        norm_nonneg (velCorr u ρ (t, x)), sq_nonneg (‖u (t, x)‖ - ‖velCorr u ρ (t, x)‖)]
    have hcont : Continuous fun x : Space ↦ velocity u ρ (t, x) :=
      ((h.velocity_smooth.contDiff_prodMk_right ht).continuous).add
        (hdS.continuous.comp (Continuous.prodMk_right t))
    have hsq : Integrable fun x : Space ↦ ‖velocity u ρ (t, x)‖ ^ 2 :=
      hdom.mono' (hcont.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact hpt x)
    refine ⟨hsq, ?_⟩
    -- integrate: the energy is at most `2 E` plus the integral of the bound
    have hmono : ∫ x : Space, ‖velocity u ρ (t, x)‖ ^ 2 ≤
        ∫ x : Space, (2 * ‖u (t, x)‖ ^ 2 + 2 * (C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ)))) :=
      integral_mono hsq hdom hpt
    have hsplit : ∫ x : Space, (2 * ‖u (t, x)‖ ^ 2 + 2 * (C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ)))) =
        2 * (∫ x : Space, ‖u (t, x)‖ ^ 2) +
          2 * (C ^ 2 * ∫ x : Space, (1 + ‖x‖) ^ (-(4 : ℝ))) := by
      rw [integral_add (hint.const_mul 2) ((hwI.const_mul (C ^ 2)).const_mul 2),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hle' : (1 / 2 : ℝ) * (∫ x : Space, ‖u (t, x)‖ ^ 2) ≤ E := hle
    change (1 / 2 : ℝ) * (∫ x : Space, ‖velocity u ρ (t, x)‖ ^ 2) ≤ _
    rw [hsplit] at hmono
    linarith
  · -- bounded speed before time one
    obtain ⟨M, hM⟩ := hsb.speed_bounded T' hT'
    exact ⟨M + C₀, fun t ht x ↦ (norm_add_le _ _).trans (add_le_add (hM t ht x) (hC₀ _))⟩
  · -- unbounded speed near time one
    obtain ⟨R, hR⟩ := hsb.speed_unbounded
    refine ⟨R, fun M δ hδ ↦ ?_⟩
    obtain ⟨t, ht, x, hnear, hx, hlarge⟩ := hR (M + C₀) δ hδ
    refine ⟨t, ht, x, hnear, hx, ?_⟩
    have h1 : ‖u (t, x)‖ ≤ ‖velocity u ρ (t, x)‖ + ‖velCorr u ρ (t, x)‖ := by
      have : u (t, x) = velocity u ρ (t, x) - velCorr u ρ (t, x) := by simp [velocity]
      rw [this]
      exact norm_sub_le _ _
    linarith [hC₀ (t, x)]

end NavierStokes.AnalyticForce
