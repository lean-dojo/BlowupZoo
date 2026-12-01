/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalTransverseCoefficients.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.LinearRelayBounds
public import Euler.Torus.Hierarchy.PhysicalSolvers

/-!
# The transverse equation written with four coefficients

The oscillatory corrections solve `Vₜ + M V + κ ∂ₛ𝗽 = f` with `κ·V = 0`, and eliminating the
pressure gives `Vₜ = -(Id - 2P_κ) M V + (Id - P_κ) f`, with coefficients that depend on the parent
only. `TorusEuler.HierarchyTwistedProfile.TransverseResult.velocity_projectedEquation` proves this
equation for every solution of the transverse solve, at every time, label and phase.
`TorusEuler.HierarchyTwistedProfile.TransverseResult.pressure_normalized_slope` is the formula for
the phase derivative of the pressure, and
`TorusEuler.HierarchyTwistedProfile.TransverseTimeCoefficients` holds the four coefficients as
profiles. `Euler.Torus.Terminal.TransverseTime` uses both equations for the time bound of a
transverse solve.

## Motivation

The oscillatory corrections solve `Vₜ + M V + κ ∂ₛ𝗽 = f` with `κ·V = 0`, equation (5.15) of the
paper. To bound the time derivatives of `V`, the auxiliary note on terminal smoothness uses the
form (5.17), `Vₜ = -(Id - 2P_κ) M V + (Id - P_κ) f`, in which the pressure is eliminated, and the
formula (5.16) for the pressure (Section 2, the paragraph on the two inverses). In this form the
time derivative of `V` is a linear expression in `V` and `f` with coefficients that depend on the
parent only. Does the solution that the library selects satisfy these two equations, with
coefficients that are profiles of the expansion? This module defines the four coefficients and
proves the two equations. The module serves the auxiliary theorem on terminal smoothness, not
Theorem 1.1.

## The idea

The condition `κ·V = 0`, differentiated in time with `κₜ = -Mᵀκ`, determines the phase derivative
of the pressure: `|κ|² ∂ₛ𝗽 = κ·f - 2 κ·M V`. Put this into the momentum equation. The terms with
`V` give `-M V + 2 (κ·M V) κ / |κ|²`, which is the amplitude operator of the Craik and Criminale
wave equations applied to `V`. The terms with `f` give `f - (κ·f) κ / |κ|²`, the projection of `f`
on the plane perpendicular to `κ`. For the pressure, write `κ = λ θ` with the frequency `λ` of the
wave: then `λ ∂ₛ𝗽 = (θ·f - 2 θ·M V) / |θ|²`, with coefficients that do not grow with `λ`. The four
coefficients are functions of the time and the label only. They are smooth on the closed slab
because the wave vector does not vanish, and periodic in the label because `M` and `κ` are, so
each defines a profile that does not depend on the phase.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.TransverseTimeCoefficients`: for the
  coefficients `M`, `κ` of a transverse equation and a number `freq`, four profiles that do not
  depend on the phase: the map `-(Id - 2P_κ) M`, the projection `Id - P_κ`, and the linear forms
  `v ↦ -2 (θ·M v)/|θ|²` and `f ↦ (θ·f)/|θ|²` with `θ = κ/freq`.
* **definition** `TorusEuler.HierarchyTwistedProfile.TransverseCoefficients.timeCoefficients`:
  the four profiles for given coefficients and `freq ≠ 0`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.contDiffOn_transverseTimeCoefficients`: the four
  coefficients are smooth functions of the time and the label on `[0, T] × ℝ³`, for `freq ≠ 0`.
* **family** `TorusEuler.HierarchyTwistedProfile.TransverseResult.velocity_projectedEquation`:
  for every solution of the transverse solve with source `F`, at every time of `[0, T]`, every
  label and every phase, the velocity `V` is differentiable in time within `[0, T]` with the
  derivative `A V + B F`, where `A`, `B` are the first two coefficients.
* **family** `TorusEuler.HierarchyTwistedProfile.TransverseResult.pressure_normalized_slope`:
  for `freq > 0`, `freq` times the pressure of the solution is differentiable in the phase with
  the derivative `P V + Q F`, where `P`, `Q` are the last two coefficients.

## Relations

The coefficients of a transverse equation and the solution of the transverse solve are
`TorusEuler.HierarchyTwistedProfile.TransverseCoefficients` and
`TorusEuler.HierarchyTwistedProfile.TransverseResult` (`Euler.Torus.Hierarchy.TwistedSolves`).
The amplitude operator is `TorusEuler.affineWaveAmplitudeOperator`
(`Euler.Torus.Affine.Propagation`), the projection and the phase derivative of the pressure are
`TorusEuler.oscillatoryTransverseProjection` and `TorusEuler.oscillatoryPressureSlope`
(`Euler.Torus.Hierarchy.OscillatoryHierarchySolve`), and the two linear forms are
`TorusEuler.hierarchyRelayPressureAmplitudeCoefficient` and
`TorusEuler.hierarchyRelayPressureSourceCoefficient` (`Euler.Torus.Hierarchy.LinearRelayBounds`).

The two equations are used in `Euler.Torus.Terminal.TransverseTime` for the time bound of a
transverse solve. The bounds for the four coefficient profiles are in
`Euler.Torus.Terminal.TransverseCoefficientBounds`, and
`contDiffOn_transverseTimeCoefficients` is used again by
`TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds` for the leading profile.

## What stays open

Nothing is estimated here. The module contains the definitions and the two identities; the
bounds for the coefficients and for the solution are in the two modules named above.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "LP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] ℝ)
local notation "I" => Icc (0 : ℝ) T
local notation "J" => Set.prod I (univ : Set Vec3)

/-- A phase-independent coefficient is bundled from its periodic label slices. For a function
`f` of the time and the label that is smooth on `[0, T] × ℝ³` and periodic in the label at every
time of `[0, T]`, this is the profile on the slab whose value at `(t, a, s)` is `f t a`, for every
phase `s`. The four coefficients of the transverse equation are made into profiles with it. -/
def ofSmoothPeriodicLabelSlices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Vec3 → E) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (f t)) : HierarchyTwistedProfile T k E := by
  let q : HierarchySmoothProfile T E := HierarchySmoothProfile.ofSmooth (fun x => f x.1 x.2.1)
    (hf.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
      (fun x hx => ⟨hx.1, mem_univ x.2.1⟩))
  have hq (t : ℝ) (ht : t ∈ I) (a : Vec3) (s : ℝ) : q.val (t,a,s) = f t a :=
    HierarchySmoothProfile.ofSmooth_apply _ ⟨ht, mem_univ _⟩
  let p := HierarchyPeriodicProfile.ofPeriodicSlices q (fun t ht a s => by
    change q.val (t,a,s + 1) = q.val (t,a,s)
    rw [hq t ht a (s + 1), hq t ht a s])
  exact ofTwistedSlices p (fun t ht a s m => by
    change q.val (t,a + latticeVector m,s + ⟪k, latticeVector m⟫_ℝ) = q.val (t,a,s)
    rw [hq t ht, hq t ht]
    exact hper t ht m a)

/-- At every time `t` of `[0, T]`, every label `a` and every phase `s`, the value of the profile
`ofSmoothPeriodicLabelSlices f hf hper` is `f t a`. -/
@[simp] theorem ofSmoothPeriodicLabelSlices_eval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Vec3 → E) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (f t)) (t : ℝ) (ht : t ∈ I) (a : Vec3) (s : ℝ) :
    (ofSmoothPeriodicLabelSlices (k := k) f hf hper).val.val.val (t, a, s) = f t a := by
  have hs : ContDiffOn ℝ ∞ (fun x : HierarchyProfilePoint => f x.1 x.2.1) (hierarchyProfileSlab T) :=
    hf.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
      (fun x hx => ⟨hx.1, mem_univ x.2.1⟩)
  exact HierarchySmoothProfile.ofSmooth_apply hs ⟨ht, mem_univ _⟩

/-- The four label coefficients in the selected projected velocity and normalized
phase pressure equations. Only the latter two use carrier normalization.

For the coefficients `d` of a transverse equation, with gradient `M = d.strain` and wave vector
`κ = d.covector`, and a number `freq`, the structure holds four profiles and the statement that
each of them has, at every time of `[0, T]`, every label and every phase, its prescribed value:
`velocity` is the amplitude operator `-(Id - 2P_κ) M`, `source` is the projection `Id - P_κ` on the
plane perpendicular to `κ`, and with `θ = κ/freq` the profiles `pressureVelocity` and
`pressureSource` are the linear forms `v ↦ -2 (θ·M v)/|θ|²` and `f ↦ (θ·f)/|θ|²`. These are the
coefficients of the equations (5.17) and (5.16) of the paper, the second multiplied by `freq`.
The time bound for a transverse solve is stated with the norms of these four profiles. -/
structure TransverseTimeCoefficients {M : MP} {κ : VP}
    (d : TransverseCoefficients M κ) (freq : ℝ) where
  velocity : MP
  source : MP
  pressureVelocity : LP
  pressureSource : LP
  velocity_value : ∀ t ∈ I, ∀ a s, velocity.val.val.val (t,a,s) =
    affineWaveAmplitudeOperator (d.strain t a) (d.covector t a)
  source_value : ∀ t ∈ I, ∀ a s, source.val.val.val (t,a,s) =
    oscillatoryTransverseProjection (d.covector t a)
  pressureVelocity_value : ∀ t ∈ I, ∀ a s, pressureVelocity.val.val.val (t,a,s) =
    hierarchyRelayPressureAmplitudeCoefficient (d.strain t a) (freq⁻¹ • d.covector t a)
  pressureSource_value : ∀ t ∈ I, ∀ a s, pressureSource.val.val.val (t,a,s) =
    hierarchyRelayPressureSourceCoefficient (freq⁻¹ • d.covector t a)

/-- The exact affine generator, projection, and normalized pressure
coefficients are jointly smooth on the entire parent slab.

For the coefficients `d` of a transverse equation on `[0, T]` and `freq ≠ 0`, the four functions
of the time and the label, `-(Id - 2P_κ) M`, `Id - P_κ`, `v ↦ -2 (θ·M v)/|θ|²` and
`f ↦ (θ·f)/|θ|²` with `θ = κ/freq`, are smooth on `[0, T] × ℝ³`. This allows to make them into
profiles and to differentiate them in time. The proof uses that `M` and `κ` are smooth there and
that `κ` does not vanish, so `1/|κ|²` is smooth. -/
theorem contDiffOn_transverseTimeCoefficients {M : MP} {κ : VP}
    (d : TransverseCoefficients M κ) (freq : ℝ) (hfreq : freq ≠ 0) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 => affineWaveAmplitudeOperator (d.strain q.1 q.2)
      (d.covector q.1 q.2)) J ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 => oscillatoryTransverseProjection (d.covector q.1 q.2)) J ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 => hierarchyRelayPressureAmplitudeCoefficient
      (d.strain q.1 q.2) (freq⁻¹ • d.covector q.1 q.2)) J ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 => hierarchyRelayPressureSourceCoefficient
      (freq⁻¹ • d.covector q.1 q.2)) J := by
  let v (q : ℝ × Vec3) := d.covector q.1 q.2
  let w (q : ℝ × Vec3) := freq⁻¹ • v q
  have hv : ContDiffOn ℝ ∞ v J := d.covector_smooth
  have hw : ContDiffOn ℝ ∞ w J := hv.const_smul _
  have hM := d.strain_smooth
  have hvne (q : ℝ × Vec3) (hq : q ∈ J) : v q ≠ 0 := by
    have hk := d.covector_ne_zero q.1 hq.1 q.2
    rwa [d.covector_value _ ⟨hq.1, mem_univ _⟩] at hk
  let L := (innerSL ℝ : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ)
  have hL : ContDiffOn ℝ ∞ (fun q => L (v q)) J := L.contDiff.comp_contDiffOn hv
  have hRank : ContDiffOn ℝ ∞ (fun q => InnerProductSpace.rankOne ℝ (v q) (v q)) J :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := Vec3) (F := Vec3)).contDiff.comp_contDiffOn
      (hL.prodMk hv)
  have hvnorm : ContDiffOn ℝ ∞ (fun q => ‖v q‖ ^ 2) J := hv.norm_sq ℝ
  have hwnorm : ContDiffOn ℝ ∞ (fun q => (‖w q‖ ^ 2)⁻¹) J :=
    (hw.norm_sq ℝ).inv fun q hq => pow_ne_zero _ (norm_ne_zero_iff.mpr
      (smul_ne_zero (inv_ne_zero hfreq) (hvne q hq)))
  have hvN (q : ℝ × Vec3) (hq : q ∈ J) : ‖v q‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (hvne q hq))
  have hwL : ContDiffOn ℝ ∞ (fun q => L (w q)) J := L.contDiff.comp_contDiffOn hw
  refine ⟨hM.neg.add (((contDiffOn_const (c := (2 : ℝ))).div hvnorm hvN).smul
    (hRank.clm_comp hM)), contDiffOn_const.sub ((hvnorm.inv hvN).smul hRank), ?_, ?_⟩
  · exact (((contDiffOn_const (c := (-2 : ℝ))).mul hwnorm).smul (hwL.clm_comp hM))
  · exact hwnorm.smul hwL

/-- The time estimate uses the coefficients of the actual selected solve. For the coefficients
`d` of a transverse equation and `freq ≠ 0`, this is the term of `TransverseTimeCoefficients d freq`
whose four profiles are built from the four smooth functions of the time and the label. They
are periodic in the label because the gradient and the wave vector of `d` are. -/
def TransverseCoefficients.timeCoefficients {M : MP} {κ : VP}
    (d : TransverseCoefficients M κ) (freq : ℝ) (hfreq : freq ≠ 0) :
    TransverseTimeCoefficients d freq := by
  obtain ⟨hA, hB, hC, hD⟩ := contDiffOn_transverseTimeCoefficients d freq hfreq
  let A (t : ℝ) (a : Vec3) := affineWaveAmplitudeOperator (d.strain t a) (d.covector t a)
  let B (t : ℝ) (a : Vec3) := oscillatoryTransverseProjection (d.covector t a)
  let C (t : ℝ) (a : Vec3) := hierarchyRelayPressureAmplitudeCoefficient
    (d.strain t a) (freq⁻¹ • d.covector t a)
  let D (t : ℝ) (a : Vec3) := hierarchyRelayPressureSourceCoefficient (freq⁻¹ • d.covector t a)
  have hAp : ∀ t ∈ I, SpatiallyPeriodic (A t) := fun t ht n a => by
    simp only [A, d.strain_periodic t ht n a, d.covector_periodic t ht n a]
  have hBp : ∀ t ∈ I, SpatiallyPeriodic (B t) := fun t ht n a => by
    simp only [B, d.covector_periodic t ht n a]
  have hCp : ∀ t ∈ I, SpatiallyPeriodic (C t) := fun t ht n a => by
    simp only [C, d.strain_periodic t ht n a, d.covector_periodic t ht n a]
  have hDp : ∀ t ∈ I, SpatiallyPeriodic (D t) := fun t ht n a => by
    simp only [D, d.covector_periodic t ht n a]
  exact ⟨ofSmoothPeriodicLabelSlices A hA hAp, ofSmoothPeriodicLabelSlices B hB hBp,
    ofSmoothPeriodicLabelSlices C hC hCp, ofSmoothPeriodicLabelSlices D hD hDp,
    ofSmoothPeriodicLabelSlices_eval A hA hAp, ofSmoothPeriodicLabelSlices_eval B hB hBp,
    ofSmoothPeriodicLabelSlices_eval C hC hCp, ofSmoothPeriodicLabelSlices_eval D hD hDp⟩

private theorem oscillatoryPressureSlope_at_normalized_covector {freq : ℝ} (hf : 0 < freq)
    (M : Vec3 →L[ℝ] Vec3) (κ f v : Vec3) :
    oscillatoryPressureSlope M (freq⁻¹ • κ) f v = freq * oscillatoryPressureSlope M κ f v := by
  simp only [oscillatoryPressureSlope, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hf)]
  by_cases hκ : ‖κ‖ = 0
  · simp [hκ]
  · field_simp [hf.ne', hκ]

/-- The pressure has been eliminated using the exact normalized slope of the
same selected transverse solution.

Let `r` be a solution of the transverse solve with source `F`, for coefficients `d`, and let `c` be
the four coefficient profiles. Then at every time `t` of `[0, T]`, every label `a` and every phase
`s`, the velocity `V` of the solution, as a function of the time, is differentiable within
`[0, T]` at `t`, and its derivative is `c.velocity` applied to `V` plus `c.source` applied to `F`,
all at `(t, a, s)`. This is equation (5.17) of the paper, `Vₜ = -(Id - 2P_κ) M V + (Id - P_κ) F`.

The time bound for a transverse solve differentiates this equation in time. The proof inserts
the phase derivative of the pressure of the solution into its momentum equation. -/
theorem TransverseResult.velocity_projectedEquation {hT : 0 < T} {G M : MP} {κ F : VP}
    (r : TransverseResult hT G M κ F) {d : TransverseCoefficients M κ} {freq : ℝ}
    (c : TransverseTimeCoefficients d freq) (t : ℝ) (ht : t ∈ I) (a : Vec3) (s : ℝ) :
    HasDerivWithinAt (fun u => r.output.V.val.val.val (u,a,s))
      (c.velocity.val.val.val (t,a,s) (r.output.V.val.val.val (t,a,s)) +
        c.source.val.val.val (t,a,s) (F.val.val.val (t,a,s))) I t := by
  have h := r.velocity_equation t ht a s
  rw [(r.pressure_slope t ht a s).deriv, d.strain_value (t,a,0) ⟨ht, mem_univ _⟩,
    d.covector_value (t,a,0) ⟨ht, mem_univ _⟩] at h
  rw [c.velocity_value t ht a s, c.source_value t ht a s,
    affineWaveAmplitudeOperator_add_transverseProjection]
  exact h

/-- Normalizing by the central carrier leaves phase-independent coefficient maps
of the existing strain and normalized covector.

Let `r` be a solution of the transverse solve with source `F`, for coefficients `d`, let
`freq > 0`, and let `c` be the four coefficient profiles for `freq`. Then at every time `t` of
`[0, T]`, every label `a` and every phase `s`, the function `z ↦ freq · 𝗽(t, a, z)` of the phase is
differentiable at `s`, with derivative `c.pressureVelocity` applied to `V` plus `c.pressureSource`
applied to `F`, all at `(t, a, s)`. This is equation (5.16) of the paper multiplied by `freq`, with
the wave vector divided by `freq`.

The time bound for the pressure of a transverse solve uses it: the pressure has zero phase mean,
so it is controlled by its phase derivative. The proof rescales the formula for the phase
derivative of the pressure of the solution. -/
theorem TransverseResult.pressure_normalized_slope {hT : 0 < T} {G M : MP} {κ F : VP}
    (r : TransverseResult hT G M κ F) {d : TransverseCoefficients M κ} {freq : ℝ}
    (hf : 0 < freq) (c : TransverseTimeCoefficients d freq)
    (t : ℝ) (ht : t ∈ I) (a : Vec3) (s : ℝ) :
    HasDerivAt (fun z => freq • r.output.p.val.val.val (t,a,z))
      (c.pressureVelocity.val.val.val (t,a,s) (r.output.V.val.val.val (t,a,s)) +
        c.pressureSource.val.val.val (t,a,s) (F.val.val.val (t,a,s))) s := by
  have hs := (r.pressure_slope t ht a s).const_smul freq
  rw [d.strain_value (t,a,0) ⟨ht, mem_univ _⟩, d.covector_value (t,a,0) ⟨ht, mem_univ _⟩] at hs
  rw [c.pressureVelocity_value t ht a s, c.pressureSource_value t ht a s,
    ← oscillatoryPressureSlope_eq_coefficients, oscillatoryPressureSlope_at_normalized_covector hf]
  exact hs

end

end TorusEuler.HierarchyTwistedProfile
