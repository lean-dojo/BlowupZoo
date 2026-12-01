/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalScheduledTransverseTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.InductiveTransverseTime
public import Euler.Torus.Terminal.ScheduledParentCoefficients
public import Euler.Torus.Terminal.TransverseCoefficientBounds

/-!
# The transverse solve of a scheduled step in the time norms

Each transverse solve of a scheduled step is bounded by its source, in norms with time derivatives.
`TorusEuler.ScheduledEulerConstruction.exists_scheduledTransverseTimeBudget`: under
`ScheduledParentCoefficientTimeBounds j q E C`, the weighted norm of `V_i` plus the new frequency
times that of its pressure is at most a constant times `D^(20 + 4E(q+2))` times that of the source.
Here `V_i` is the oscillatory correction of level `i ≥ 2`, the time order is `q+1`, `D = μ⁹` for the
parent frequency `μ`, and the radius exponent is at least some `A ≥ 30`.
`TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds` uses it.

## Motivation

At each level `p ≥ 2` of the expansion the oscillatory correction `V_p` and its pressure `𝗽_p`
solve the transverse equation (5.15) of the paper with the source of that level, and the bound
(5.21) controls them by the source: `‖V‖_[n],γ + λ‖𝗽‖_[n],γ ≤ C_n 𝖣^C ‖f‖_[n],γ`. Does this hold
for the time derivatives? The auxiliary note on terminal smoothness says so in Section 2, in the
paragraph on the two inverses: the time derivatives of a transverse solution are bounded in `J_q`
by a constant times a power of the parent frequency times `J_q` of the source, and (5.16) bounds
the pressure. This module proves that bound for every correction level of every step of a
scheduled construction. It is the estimate for the transverse solve in the list of estimates
from which the bounds of the expansion follow. The module serves the auxiliary theorem on
terminal smoothness, not Theorem 1.1.

## The idea

At a fixed label and a fixed phase the transverse equation is the linear ordinary differential
equation (5.17), `∂ₜV = -(Id - 2P_κ) M V + (Id - P_κ) f`, and the phase derivative of the pressure
is given by (5.16) as a linear function of `V` and `f`. So a time derivative of `V` is expressed
by `V`, `f` and the coefficients without any derivative in the label or the phase: the time
order `q + 1` costs the time orders up to `q`, and the order zero is the bound (5.21) itself. The
four coefficients are the two maps of (5.17) and the two linear forms of (5.16), written with the
wave vector divided by the new frequency. They are products of `M = (∇U)∘X`, of `κ/λ` and of
`λ²/|κ|²`, of degree at most four, so their time derivatives are bounded with the amplitude
`D^(4E)` when those of the three inputs are bounded with the amplitude `D^E`, `D = μ⁹`. Each time
order multiplies the cost by a factor of this size, which gives the power
`D^(20 + 4E (q + 2))` at the time order `q + 1`. The exponent `20` is that of the bound at the
order zero.

## Main results

* **family**
  `TorusEuler.ScheduledEulerConstruction.exists_scheduledTransverseTimeCoefficientBounds`: for
  all `q`, `E` and nonnegative constants `C` there are nonnegative constants `K m` such that, for
  every scheduled construction with radius exponent at least `16` and every step `j` that
  satisfies `ScheduledParentCoefficientTimeBounds j q E C`: the map `-(Id - 2P_κ) M` and the
  coefficient of `V` in the pressure have label derivatives of order `m` of their time
  derivatives of order at most `q + 1` bounded by `K m · D^(4E) · D^(16 m)`, and the four
  coefficient profiles of the transverse equation are at most `K m · D^(4E)` in the unweighted
  `J_{q+1}` at every order `m`.
* **family** `TorusEuler.ScheduledEulerConstruction.exists_scheduledTransverseTimeBudget`: there
  are a floor `A ≥ 30` for the radius exponent and nonnegative constants `Krec m` such that, for
  all `q`, `E` and nonnegative `C`, there are nonnegative `K m` with the following property. For
  every scheduled construction with radius exponent at least `A`, every step `j` that satisfies
  `ScheduledParentCoefficientTimeBounds j q E C`, every order `m` and every level `i` with
  `2 ≤ i ≤ P`: the weighted `J_{q+1}` norm of `V_i` plus `λ` times that of `𝗽_i` is at most
  `transverseTimeCost 1 m (q + 1) (Krec m) (K m) · D^(20 + 4E (q + 2))` times the weighted
  `J_{q+1}` norm of the source of level `i`.

## Relations

The coefficient bounds are
`TorusEuler.HierarchyTwistedProfile.exists_transverseTimeCoefficientBounds`
(`Euler.Torus.Terminal.TransverseCoefficientBounds`) applied to the coefficients of the step,
which `TorusEuler.ScheduledEulerConstruction.ScheduledParentCoefficientTimeBounds` bounds. The
budget is
`TorusEuler.InductiveEulerStage.OnSlab.exists_normalizedPhysicalTransverseTimeBudget_of_stage`
(`Euler.Torus.Terminal.InductiveTransverseTime`), which combines the bound at the order zero with
`TorusEuler.HierarchyTwistedProfile.TransverseResult.timeJet_bound`
(`Euler.Torus.Terminal.TransverseTime`). Both theorems are used in
`TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds`: the budget for the
transverse solve at the levels `2` to `P`, and the pointwise bounds for the coefficients of the
leading profile, through
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_leadingTimeJetBudget`.

## What stays open

The bounds for the coefficients of the parent, `ScheduledParentCoefficientTimeBounds j q E C`,
are a hypothesis, proved in `Euler.Torus.Terminal.ScheduledParentCoefficients`. The sources of
the levels are not bounded here. The transverse solve gains no time order: the source is needed
at the same time order as the solution, unlike the source of the mean. The constants `K m` and
`Krec m` are not computed.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.ScheduledEulerConstruction

open HierarchyTwistedProfile InductiveEulerStage.OnSlab

noncomputable section

set_option maxHeartbeats 1500000 in
/-- The raw parent coefficient bounds of the selected stage supply the
exact projected and normalized pressure coefficients.

For all `q`, `E` and nonnegative constants `C` there are nonnegative constants `K m`, chosen
before the schedule, such that for every scheduled construction with radius exponent at least
`16` and every step `j` with `ScheduledParentCoefficientTimeBounds j q E C` the following holds,
with `D = λ_{j+1}⁹`, on the time slab of the child. The amplitude operator `-(Id - 2P_κ) M` of the
transverse equation (5.17) and the linear form `v ↦ -2 (κ̂·M v)/|κ̂|²` of (5.16), with `κ̂ = κ/λ`,
satisfy `TerminalMixedJetBound` at the time orders up to `q + 1` with the amplitude `D^(4E)`, the
slope `16` and the constants `K`. The four coefficient profiles of the transverse equation of
the step (`timeCoefficients`) are at most `K m · D^(4E)` in the unweighted norm `J_{q+1}` of order
`m`, for every `m`.

The profile bounds are the hypothesis of the time bound for the transverse solve, and the
pointwise bounds serve the leading profile. The proof applies
`exists_transverseTimeCoefficientBounds` to the gradient of the parent along the flow, the
normalized wave vector and the reciprocal of its squared norm, each with the exponent `E`. -/
theorem exists_scheduledTransverseTimeCoefficientBounds (q E : ℕ) (C : ℕ → ℝ)
    (hC : ∀ m, 0 ≤ C m) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P) (j : ℕ),
        16 ≤ c.radiusExponent → c.ScheduledParentCoefficientTimeBounds j q E C →
        let d := (c.selectedStep j).selected
        let osc := d.parent.geometry.oscillation
        let D := P.frequency (j + 1) ^ (9 : ℕ)
        let freq := P.frequency (j + 2)
        let hfreq : 0 < freq := zero_lt_one.trans_le d.child_frequency_ge_one
        let coeff := osc.timeCoefficients freq hfreq.ne'
        TerminalMixedJetBound 0 (c.construction.slab (j + 2)) (q + 1) 16 D (D ^ (4 * E)) K
          (fun t x => affineWaveAmplitudeOperator (osc.strain t x) (osc.covector t x)) ∧
        TerminalMixedJetBound 0 (c.construction.slab (j + 2)) (q + 1) 16 D (D ^ (4 * E)) K
          (fun t x => hierarchyRelayPressureAmplitudeCoefficient (osc.strain t x)
            (freq⁻¹ • osc.covector t x)) ∧
        ∀ m : ℕ,
          let NM := unweightedSeminorm (k := d.carrier) (E := Vec3 →L[ℝ] Vec3)
            False d.radius d.width m d.time_pos
          let NP := unweightedSeminorm (k := d.carrier) (E := Vec3 →L[ℝ] ℝ)
            False d.radius d.width m d.time_pos
          let B := K m * D ^ (4 * E)
          timeJetSeminorm d.time_pos (q + 1) NM coeff.velocity ≤ B ∧
          timeJetSeminorm d.time_pos (q + 1) NM coeff.source ≤ B ∧
          timeJetSeminorm d.time_pos (q + 1) NP coeff.pressureVelocity ≤ B ∧
          timeJetSeminorm d.time_pos (q + 1) NP coeff.pressureSource ≤ B := by
  obtain ⟨K, hK, hDerive⟩ := exists_transverseTimeCoefficientBounds (q + 1) C C C hC hC hC
  refine ⟨K, hK, ?_⟩
  intro P c j hRadius hRaw d osc D freq hf coeff
  let T := c.construction.slab (j + 2)
  have hM := hRaw.gradient.congr
    (g := osc.strain) (fun _ ht x => (d.parent.geometry.transverse_values ht x).2.1.symm)
  have hKeq (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :
      c.scheduledParentCovector j t x = freq⁻¹ • osc.covector t x :=
    congrArg (fun y : Vec3 => freq⁻¹ • y) (d.parent.geometry.transverse_values ht x).2.2.symm
  have hKappa := hRaw.covector.congr hKeq
  have hQ := hRaw.reciprocal.congr (fun t ht x =>
    congrArg (fun y : Vec3 => (‖y‖ ^ 2)⁻¹) (hKeq t ht x))
  have hD : 1 ≤ D := one_le_two.trans d.parent_scale_ge_two
  have h := hDerive (h := d.width) osc d.time_pos d.time_le_one hf.ne' hD
    d.regularity.envelope_pos.le (d.radius_mul_parent_power hRadius) hM hKappa hQ
  simp only [show E + 2 * E + E = 4 * E by omega] at h
  exact h

set_option maxHeartbeats 1800000 in
/-- At the actual selected later step, the four coefficient caps and the
original normalized spatial inverse supply the mixed transverse row.

There are a floor `A ≥ 30` for the radius exponent and nonnegative constants `Krec m` such that,
for all `q`, `E` and nonnegative constants `C`, there are nonnegative constants `K m` with the
following property. Let `c` be a scheduled construction with radius exponent at least `A` and
let step `j` satisfy `ScheduledParentCoefficientTimeBounds j q E C`. Then for every order `m` and
every level `i` from `2` to the depth of the expansion, the weighted norm `J_{q+1}` of order `m`
of the oscillatory correction `V_i` plus `λ_{j+2}` times that of its pressure is at most
`transverseTimeCost 1 m (q + 1) (Krec m) (K m) · D^(20 + 4E (q + 2))` times the weighted norm
`J_{q+1}` of order `m` of the source of the transverse equation of level `i`, with `D = λ_{j+1}⁹`.
The statement is written with the table of norms of the expansion in which the sources of the
means are measured at the time order `q`.

This is the bound (5.21) of the paper for the time derivatives, as the auxiliary note uses it.
The induction over the levels takes it as the hypothesis on the transverse solve. The proof
combines the bound at the time order zero, the bounds for the four coefficients and the time
bound for a transverse solve on one stage. -/
theorem exists_scheduledTransverseTimeBudget :
    ∃ (A : ℕ) (Krec : ℕ → ℝ), 30 ≤ A ∧ (∀ m, 0 ≤ Krec m) ∧
      ∀ (q E : ℕ) (C : ℕ → ℝ), (∀ m, 0 ≤ C m) →
      ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P) (j : ℕ),
        A ≤ c.radiusExponent → c.ScheduledParentCoefficientTimeBounds j q E C →
        let d := (c.selectedStep j).selected
        let cfg := d.approximation
        let D := P.frequency (j + 1) ^ (9 : ℕ)
        let freq := P.frequency (j + 2)
        let hfreq : 0 < freq := zero_lt_one.trans_le d.child_frequency_ge_one
        let h₀ := (c.construction.tip j).next_activation_nonnegative
        let hT := d.regularity.start_lt_end.le
        let U n := timeJetSeminorm d.time_pos (q + 1)
          (unweightedSeminorm (k := d.carrier) (E := Vec3) False d.radius d.width n d.time_pos)
        let Uforce n := timeJetSeminorm d.time_pos q
          (unweightedSeminorm (k := d.carrier) (E := Vec3) False d.radius d.width n d.time_pos)
        let W n := timeJetSeminorm d.time_pos (q + 1)
          (amplitudeSeminorm (k := d.carrier) (E := Vec3) False d.radius d.width n d.time_pos
            h₀ hT d.centerWeight d.centerWeight_continuous d.centerWeight_pos)
        let Q n := timeJetSeminorm d.time_pos (q + 1)
          (amplitudeSeminorm (k := d.carrier) (E := ℝ) False d.radius d.width n d.time_pos
            h₀ hT d.centerWeight d.centerWeight_continuous d.centerWeight_pos)
        let levels := HierarchyMeasuredLevels.ofProfilesWithMeanForce cfg.operators cfg.profiles d.depth
          cfg.leading.completionSwitch cfg.parentResidual freq hfreq.le U Uforce W Q
        ∀ m i : ℕ, i ∈ Finset.Icc 2 d.depth →
          levels.osc m i ≤
            (transverseTimeCost 1 m (q + 1) (Krec m) (K m) * D ^ (20 + (4 * E) * (q + 2))) *
              levels.oscSource m i := by
  obtain ⟨A, Krec, hA, hKrec, hBudget⟩ := exists_normalizedPhysicalTransverseTimeBudget_of_stage
  refine ⟨A, Krec, hA, hKrec, ?_⟩
  intro q E C hC
  obtain ⟨K, hK, hCoeff⟩ := exists_scheduledTransverseTimeCoefficientBounds q E C hC
  refine ⟨K, hK, ?_⟩
  intro P c j hRad hRaw d cfg D freq hf h₀ hT U Uforce W Q levels
  have hRad₁ : 16 ≤ c.radiusExponent := ((by decide : 16 ≤ 30).trans hA).trans hRad
  have hCap := (hCoeff c j hRad₁ hRaw).2.2
  exact hBudget (h := d.width) d.parent d.parent_frequency_ge_two h₀ d.regularity.start_lt_end
    d.regularity.envelope_pos (d.radius_le_inverse_power hRad) hf
    d.launch_covector_norm d.carrier_eq_launch_pullback d.centerWaveOn cfg
    (by have hDepth := d.depth_ge_two; omega) d.leading_inactive
    d.centerWeight_continuous d.centerWeight_pos (q + 1) (4 * E) K hK hCap

end

end TorusEuler.ScheduledEulerConstruction
