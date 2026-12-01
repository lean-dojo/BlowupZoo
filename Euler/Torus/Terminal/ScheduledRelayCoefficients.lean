/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalScheduledRelayCoefficients.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.RelayCoefficientProfiles
public import Euler.Torus.Terminal.ScheduledParentCoefficients

/-!
# The coefficients of the relay term of a scheduled step in the time norms

The seven coefficients of the relay term of a scheduled step are bounded, with their time
derivatives, by a power of `D = μ⁹`, for the parent frequency `μ`.
`TorusEuler.ScheduledEulerConstruction.exists_scheduledWaveRelayTimeCoefficients`: if
`ScheduledParentCoefficientTimeBounds n q E C` holds and the radius exponent `a` is at least `16`,
each is at most `K m * D^(max (6E) (a + 2E))`. It gives them as profiles, with unweighted norms up
to the time order `q+1`, and `K` depends on `q`, `E`, `C` only.
`TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds` uses it for the divergence
correction and the relay.

## Motivation

Lemma 5.5 of the paper bounds the divergence correction `C[V]` of a transverse profile `V` and the
relay term `(∂ₜ + M) C[V] + d𝗽`, which passes the profile of one level of the expansion to the
source of the next. Both are obtained from `V` and its source by a phase primitive, by products
with coefficients and by one label derivative. Which bounds do these coefficients satisfy when
they are differentiated in time? The auxiliary note on terminal smoothness needs this in Section
2, in the paragraph on the sources and the expansion, where the relay term is differentiated in
time. This module proves, for every step of a scheduled construction, that the coefficients of
the relay exist as profiles and are bounded in the norms `J_q` of the note by a constant times a
power of the parent frequency. The module serves the auxiliary theorem on terminal smoothness,
not Theorem 1.1.

## The idea

There are seven coefficients. Four are algebraic in the gradient of the parent along the flow
`M`, the normalized wave vector `κ/λ` and the reciprocal `λ²/|κ|²`: the coefficient of the
potential `Q[V]`, the coefficient of its time derivative in (5.33), and the two coefficients of
the phase derivative of the pressure in (5.16). Three are rows built from the inverse Jacobian
`G` of the flow, from `M` and from the label length `ℓ`: the rows of the curl in the position
`x`, of its commutator with `∂ₜ + M`, and of the gradient of the pressure. The bounds for
`G`, `M`, `κ/λ` and `λ²/|κ|²` at the time order `q + 1` are the hypothesis, each with the amplitude
`D^E`, `D = μ⁹`. A product of two fields with such bounds has such a bound with the product of
the amplitudes. The first four coefficients have degree at most six in the inputs, which gives
`D^(6E)`. The rows have degree at most two and one factor `ℓ⁻¹ = D^a`, with `a` the radius
exponent, which gives `D^(a + 2E)`. The passage from the pointwise bounds to the norms of profiles
uses `ℓ D^16 ≤ 1`: a label derivative costs `D^16` and is measured with the length `ℓ`. This is
where `a ≥ 16` enters.

## Main results

* **family** `TorusEuler.ScheduledEulerConstruction.exists_scheduledWaveRelayTimeCoefficients`:
  for all `q`, `E` and nonnegative constants `C` there are nonnegative constants `K m` such that,
  for every scheduled construction with radius exponent `a ≥ 16` and every step `n` that satisfies
  `ScheduledParentCoefficientTimeBounds n q E C`, the seven coefficient profiles of the relay of
  the step exist (a term of `WaveRelayTimeCoefficients`), and for every `m` each of them is at
  most `K m · D^(max (6E) (a + 2E))` in the unweighted norm `J_{q+1}`, the first four at the order
  `m + 1` and the rows at the order `m` (`WaveRelayTimeCoefficientBudget`). Here `D = λ_{n+1}⁹`.

## Relations

The theorem is a corollary of
`TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficients.exists_of_parentMixedJetBounds`
(`Euler.Torus.Terminal.RelayCoefficientProfiles`), which proves the same for any coefficients
with the bounds `TorusEuler.TerminalMixedJetBound`, with the amplitude `A⁶` for the first four
coefficients and `ℓ⁻¹ A²` for the rows. That theorem rests on
`TorusEuler.exists_terminalWaveRelayPotentialJetBounds` and
`TorusEuler.exists_terminalWaveRelayGeometricJetBounds`. The hypothesis is
`TorusEuler.ScheduledEulerConstruction.ScheduledParentCoefficientTimeBounds`, with the field
`TorusEuler.ScheduledEulerConstruction.scheduledParentCovector`. The result is used once, in
`TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds`, where
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedLinearTimeEstimates` turns
it into the bounds for the divergence correction and for the relay term.

## What stays open

The bounds for the coefficients of the parent, `ScheduledParentCoefficientTimeBounds n q E C`,
are a hypothesis. They are proved in `Euler.Torus.Terminal.ScheduledParentCoefficients` from the
time bounds of the parent. The module bounds the coefficients only. The estimates for `C[V]` and
for the relay term themselves are in `Euler.Torus.Terminal.SelectedRelayTime`. The constants
`K m` are not computed.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.ScheduledEulerConstruction

open HierarchyTwistedProfile

noncomputable section

set_option maxHeartbeats 900000 in
/-- The exact selected parent coframe and normalized covector supply all
seven relay coefficient bounds. The exponent depends only on the parent
jet power and the fixed envelope radius.

For all `q`, `E` and nonnegative constants `C` there are nonnegative constants `K m`, chosen
before the schedule, such that for every scheduled construction with radius exponent `a ≥ 16` and
every step `n`: if `ScheduledParentCoefficientTimeBounds n q E C` holds, then the seven
coefficients of the relay of the step, built from the inverse Jacobian of the flow of the parent,
its gradient along the flow and the wave vector divided by the new frequency, exist as profiles,
and for every `m` each is at most `K m · D^(max (6E) (a + 2E))` in the unweighted norm `J_{q+1}`
of the auxiliary note, with `D = λ_{n+1}⁹`. The four coefficients of the potential and of the
pressure are measured at the order `m + 1`, the three families of rows at the order `m`.

The bounds for the time derivatives of the divergence correction and of the relay term of the
step use this (`exists_scheduledProfileBounds`). The proof rewrites the hypothesis for the
coefficient profiles of the step, applies the general theorem
`WaveRelayTimeCoefficients.exists_of_parentMixedJetBounds` with the amplitude `D^E` and the label
length `D^(-a)`, and bounds the two resulting powers of `D` by the larger one. -/
theorem exists_scheduledWaveRelayTimeCoefficients (q E : ℕ) (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P) (n : ℕ), 16 ≤ c.radiusExponent →
        c.ScheduledParentCoefficientTimeBounds n q E C →
        let d := (c.selectedStep n).selected
        let geom := d.parent.geometry
        let D := P.frequency (n + 1) ^ (9 : ℕ)
        let exponent := max (6 * E) (c.radiusExponent + 2 * E)
        ∃ R : WaveRelayTimeCoefficients geom.inverse geom.strain geom.covector d.radius (P.frequency (n + 2)),
          ∀ m, WaveRelayTimeCoefficientBudget R d.time_pos d.width (q + 1) m (K m * D ^ exponent) := by
  obtain ⟨Ki, Ko, hKi, hKo, hRelay⟩ := WaveRelayTimeCoefficients.exists_of_parentMixedJetBounds C hC (q + 1)
  refine ⟨fun m => Ki m + Ko m, fun m => add_nonneg (hKi m) (hKo m), ?_⟩
  intro P c n hRadius hb d geom D exponent
  let freq := P.frequency (n + 2)
  have hf : 0 < freq := zero_lt_one.trans_le d.child_frequency_ge_one
  have hD : 1 ≤ D := one_le_two.trans d.parent_scale_ge_two
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have ht : 0 < c.construction.slab (n + 2) := d.time_pos
  -- the hypothesis, rewritten for the coefficient profiles of the step read at phase zero
  have hG := hb.inverse.congr (fun t htime a => (geom.inverse_value (t,a,0) ⟨htime, mem_univ _⟩).symm)
  have hM := hb.gradient.congr (fun t htime a => (geom.strain_value (t,a,0) ⟨htime, mem_univ _⟩).symm)
  have hκeq (t : ℝ) (htime : t ∈ Icc 0 (c.construction.slab (n + 2))) (a : Vec3) :
      c.scheduledParentCovector n t a = freq⁻¹ • geom.covector.val.val.val (t,a,0) :=
    congrArg (fun v : Vec3 => freq⁻¹ • v) (geom.covector_value (t,a,0) ⟨htime, mem_univ _⟩).symm
  have hκ := hb.covector.congr hκeq
  have hι := hb.reciprocal.congr fun t htime a =>
    congrArg (fun v : Vec3 => (‖v‖ ^ 2)⁻¹) (hκeq t htime a)
  have hGPhase := geom.mean.inverse_independent
  have hMPhase : HierarchyPeriodicProfile.PhaseIndependent geom.strain.val.val := by
    intro x hx s
    exact (geom.strain_value (x.1,x.2.1,s) ⟨hx.1, mem_univ _⟩).trans (geom.strain_value x hx).symm
  have hκPhase := geom.oscillation.covector_independent
  have hκne (t : ℝ) (htime : t ∈ Icc 0 (c.construction.slab (n + 2))) (a : Vec3) :
      freq⁻¹ • geom.covector.val.val.val (t,a,0) ≠ 0 :=
    smul_ne_zero (inv_ne_zero hf.ne') (geom.oscillation.covector_ne_zero t htime a)
  -- the seven coefficient profiles, with the amplitude `D ^ E` and the label length `d.radius`
  obtain ⟨R, hbudget⟩ := hRelay (G := geom.inverse) (M := geom.strain) (κ := geom.covector)
    (ell := d.radius) (h := d.width) (freq := freq) ht d.time_le_one hD (one_le_pow₀ hD : 1 ≤ D ^ E)
    d.regularity.envelope_pos.le (d.radius_mul_parent_power hRadius)
    hGPhase hMPhase hκPhase hκne hG hM hκ hι
  refine ⟨R, fun m => ?_⟩
  -- the power of `D` of the rows and that of the four inner coefficients are below `D ^ exponent`
  have hOuter : ‖d.radius⁻¹‖ * (D ^ E) ^ 2 ≤ D ^ exponent := by
    rw [d.radius_inv, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hD₀ _)]
    change D ^ c.radiusExponent * (D ^ E) ^ 2 ≤ D ^ exponent
    rw [← pow_mul D E 2, ← pow_add D]
    apply pow_le_pow_right₀ hD
    dsimp only [exponent]
    rw [Nat.mul_comm E 2]
    exact le_max_right _ _
  have hInner : (D ^ E) ^ 6 ≤ D ^ exponent := by
    rw [← pow_mul, Nat.mul_comm E 6]
    exact pow_le_pow_right₀ hD (le_max_left _ _)
  have hK : Ki m * (D ^ E) ^ 6 + Ko m * (‖d.radius⁻¹‖ * (D ^ E) ^ 2) ≤
      (Ki m + Ko m) * D ^ exponent := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hInner (hKi m))
      (mul_le_mul_of_nonneg_left hOuter (hKo m))
  let bound := hbudget m
  exact ⟨bound.potential.trans hK, bound.potentialTime.trans hK, bound.pressureAmplitude.trans hK,
    bound.pressureSource.trans hK, fun i => (bound.curl i).trans hK,
    fun i => (bound.material i).trans hK, fun i => (bound.gradient i).trans hK⟩

end

end TorusEuler.ScheduledEulerConstruction
