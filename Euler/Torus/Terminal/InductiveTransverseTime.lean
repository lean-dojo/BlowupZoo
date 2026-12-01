/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalInductiveTransverseTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.NormalizedTransverseBudget
public import Euler.Torus.Terminal.HierarchyTime
public import Euler.Torus.Terminal.SelectedTransverseTime

/-!
# The transverse solve at every level of every stage, in the time norms

At each level `i ≥ 2` of the expansion over a stage, the source of the transverse equation bounds
`V_i` and its pressure in the time norms. By
`TorusEuler.InductiveEulerStage.OnSlab.exists_normalizedPhysicalTransverseTimeBudget_of_stage`, if
the four coefficients have time norm at most `C m * D^e`, the constant of this bound is
`transverseTimeCost 1 m q (Krec m) (C m) * D^(20 + e (q + 1))`. Here `D = μ⁹` for the frequency
`μ ≥ 2` of the stage, and the time order `q` is the same on both sides.
`Euler.Torus.Terminal.ScheduledTransverseTime` uses it.

## Motivation

At each level `p ≥ 2` of the expansion the oscillatory profile `V_p` and its pressure solve the
transverse equation `∂ₜV + M V + κ ∂ₛ𝗉 = f` with zero data, and Lemma 5.3 of the paper bounds
them by the source in the norms weighted by the size of the seed, (5.21). Section 2 of the
auxiliary note states that the time derivatives of a transverse solution are bounded in the
norms `J_q` by a power of the frequency of the parent times `J_q` of the source, with the same
time order on both sides. Does this hold at every level of the expansion over every stage of
the induction, with a power that depends only on `q`? This module proves it. It is the row of
the transverse solve in the recurrence between the levels in the time norms, for the auxiliary
theorem on terminal smoothness.

## The idea

The transverse equation is an ordinary differential equation in time at each label and phase,
`∂ₜV = -(Id - 2P_κ) M V + (Id - P_κ) f`, and the pressure is given by `V` and `f` through (5.16).
So the time derivative of order `i + 1` of `V` is expressed by the time derivatives up to the
order `i` of `V`, of `f` and of the coefficients, and an induction on the time order bounds
`J_q` of `V` and of the pressure by `J_q` of `f`. The induction starts from the bound without
time derivatives, which is (5.21) for the stage, with the constant `Krec m * D²⁰`, `D = μ⁹`. Each
time order costs one factor of the bound `C m * D^e` for the four coefficients of the equation.
The resulting constant is a polynomial in these two numbers, and separating the powers of `D`
gives `D^(20 + e (q + 1))` times a constant that depends on the orders only.

## Main results

* **family**
  `InductiveEulerStage.OnSlab.exists_normalizedPhysicalTransverseTimeBudget_of_stage`: there
  are a floor `A ≥ 30` for the radius exponent and constants `Krec m ≥ 0` such that for every
  stage of the induction on a slab, with frequency `μ ≥ 2` and `D = μ⁹`, every label length
  `0 < ℓ ≤ D^(-A)`, every seed at the origin with the two conditions (5.5) of the paper, and
  every expansion of depth `N ≥ 1` over the stage whose leading profiles vanish before `t₀` and
  outside the envelope, the following holds for all `q`, `e` and constants `C m ≥ 0`. If the
  four coefficients of the transverse equation have unweighted time norm of order `q` at most
  `C m * D^e` at every spatial order `m`, then at every order `m` and every level `2 ≤ i ≤ N`
  the weighted time norm of order `q` of `V_i` plus `λ` times that of its pressure is at most
  `transverseTimeCost 1 m q (Krec m) (C m) * D^(20 + e (q + 1))` times the weighted time norm of
  the source of level `i`.

## Relations

The bound without time derivatives is
`InductiveEulerStage.OnSlab.exists_normalizedPhysicalTransverseSolveBudget_of_stage`
(`Euler.Torus.Hierarchy.NormalizedTransverseBudget`). The induction on the time order is
`HierarchyTwistedProfile.PhysicalApproximationData.selectedTransverse_timeJet_le_of_spatialRow`
and the separation of the powers of `D` is
`HierarchyTwistedProfile.transverseTimeCost_le_parentPower`, both from
`Euler.Torus.Terminal.SelectedTransverseTime`. The conclusion is stated for the table
`HierarchyMeasuredLevels.ofProfilesWithMeanForce` of `Euler.Torus.Terminal.HierarchyTime`. It is
used in `Euler.Torus.Terminal.ScheduledTransverseTime`, where the hypothesis on the coefficients
is proved for the selected steps.

## What stays open

The bound for the four coefficients in the time norms is a hypothesis. The floor `A` and the
constants are not computed. The time order of the source on the right is `q`, the same as on
the left: no time order is gained, unlike for the mean correction.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.InductiveEulerStage.OnSlab

open HierarchyTwistedProfile

noncomputable section

set_option maxHeartbeats 1800000 in
/-- The ordinary normalized spatial estimate supplies the initial time-order
bound on the exact selected stage. A common old-parent cap for its four
differentiated coefficients then gives the transverse row of the factorial
time-norm recurrence at every retained correction level. Precisely: there are `A ≥ 30` and
constants `Krec m ≥ 0` with the following property. Let a stage of the induction be given on a
slab `[0, T]`, with frequency `μ = P.frequency j ≥ 2` and `D = μ ^ 9`; an activation time
`0 ≤ t₀ < T`; a label length `0 < ℓ ≤ (D ^ A)⁻¹`; a wave vector `κ` at the origin of length
`freq > 0` at `t₀` and a seed `b` at the origin that satisfy `CenterWaveOn`; and an expansion
`cfg` of depth `N ≥ 1` over the stage whose leading profiles vanish before `t₀` and outside the
support of the envelope. Let `q`, `e` and constants `C m ≥ 0` be given, and suppose that the
four coefficients of the transverse equation and of its pressure have unweighted time norm of
order `q` at most `C m * D ^ e` at every spatial order `m`. Then for every `m` and every level
`2 ≤ i ≤ N`, the time norm of order `q` of `V_i` plus `freq` times that of its pressure, weighted
by the reciprocal of `γ(t) = freq ^ (3 / 4) * ‖b t‖` at the order `m`, is at most
`transverseTimeCost 1 m q (Krec m) (C m) * D ^ (20 + e * (q + 1))` times the same norm of the
source of the transverse equation of level `i`. This is the bound (5.21) of the paper with time
derivatives, and the row of the transverse solve in the recurrence between the levels.

The proof takes the bound without time derivatives from
`exists_normalizedPhysicalTransverseSolveBudget_of_stage`, applies the induction on the time
order for the transverse equation, and separates the powers of `D` in the constant. -/
theorem exists_normalizedPhysicalTransverseTimeBudget_of_stage :
    ∃ (A : ℕ) (Krec : ℕ → ℝ), 30 ≤ A ∧ (∀ m, 0 ≤ Krec m) ∧
      ∀ {P : InductiveEulerParameters} {j : ℕ} {activation T t₀ ℓ h freq : ℝ}
        {stage : InductiveEulerStage P j activation} {hT : 0 < T} {k : Vec3} {κ b : ℝ → Vec3},
        (d : stage.OnSlab hT k) → 2 ≤ P.frequency j →
        (ht₀ : 0 ≤ t₀) → (htT : t₀ < T) → 0 < ℓ → ℓ ≤ ((P.frequency j ^ 9) ^ A)⁻¹ →
        (hfreq : 0 < freq) → ‖κ t₀‖ = freq →
        k = (fderiv ℝ (stage.flow 0 t₀) (0 : Vec3)).adjoint (κ t₀) →
        LocalizedAmplitude.CenterWaveOn (fun t => fderiv ℝ (stage.velocity t) 0) κ b t₀ T
          (P.frequency j ^ 9) →
        ∀ {p : Pressure} {N : ℕ}, (cfg : PhysicalApproximationData d.geometry p N) → 1 ≤ N →
          cfg.leading.Inactive t₀ (tsupport (periodizeCentered (radialEnvelope ℓ))) →
          ∀ (hγ : ContinuousOn (fun t => freq ^ (3 / 4 : ℝ) * ‖b t‖) (Icc t₀ T))
            (hγ₀ : ∀ t ∈ Icc t₀ T, 0 < freq ^ (3 / 4 : ℝ) * ‖b t‖)
            (q e : ℕ) (C : ℕ → ℝ), (∀ m, 0 ≤ C m) →
          let D := P.frequency j ^ 9
          let coeff := d.geometry.oscillation.timeCoefficients freq hfreq.ne'
          let U n := timeJetSeminorm hT q (unweightedSeminorm (k := k) (E := Vec3) False ℓ h n hT)
          let Uforce n := timeJetSeminorm hT (q - 1) (unweightedSeminorm (k := k) (E := Vec3) False ℓ h n hT)
          let W n := timeJetSeminorm hT q (amplitudeSeminorm (k := k) (E := Vec3)
            False ℓ h n hT ht₀ htT.le _ hγ hγ₀)
          let Q n := timeJetSeminorm hT q (amplitudeSeminorm (k := k) (E := ℝ)
            False ℓ h n hT ht₀ htT.le _ hγ hγ₀)
          let levels := HierarchyMeasuredLevels.ofProfilesWithMeanForce cfg.operators cfg.profiles N
            cfg.leading.completionSwitch cfg.parentResidual freq hfreq.le U Uforce W Q
          (∀ m, let NM := unweightedSeminorm (k := k) (E := Vec3 →L[ℝ] Vec3) False ℓ h m hT
                let NP := unweightedSeminorm (k := k) (E := Vec3 →L[ℝ] ℝ) False ℓ h m hT
                let B := C m * D ^ e
                timeJetSeminorm hT q NM coeff.velocity ≤ B ∧
                timeJetSeminorm hT q NM coeff.source ≤ B ∧
                timeJetSeminorm hT q NP coeff.pressureVelocity ≤ B ∧
                timeJetSeminorm hT q NP coeff.pressureSource ≤ B) →
          ∀ m i : ℕ, i ∈ Finset.Icc 2 N →
            levels.osc m i ≤
              (transverseTimeCost 1 m q (Krec m) (C m) * D ^ (20 + e * (q + 1))) *
                levels.oscSource m i := by
  obtain ⟨A, Krec, hA, hKrec, hold⟩ := exists_normalizedPhysicalTransverseSolveBudget_of_stage
  refine ⟨A, Krec, hA, hKrec, ?_⟩
  intro P j activation T t₀ ℓ h freq stage hT k κ b d hParent ht₀ htT hℓ hRad
    hfreq hFreq hLaunch hCenter p N cfg hN hInactive hγ hγ₀ q e C hC D coeff U Uforce W Q levels
    hCoeff m i hi
  have hSpatial := hold (h := h) d hParent ht₀ htT hℓ hRad hfreq hFreq hLaunch hCenter cfg hN hInactive
    hγ hγ₀ m i hi
  have hD : 1 ≤ D := one_le_pow₀ (one_le_two.trans hParent)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hC₀ : 0 ≤ Krec m * D ^ (20 : ℕ) := mul_nonneg (hKrec m) (pow_nonneg hD₀ _)
  have hC₁ : 0 ≤ C m * D ^ e := mul_nonneg (hC m) (pow_nonneg hD₀ _)
  obtain ⟨hV, hF, hP, hQ⟩ := hCoeff m
  have hBound := cfg.selectedTransverse_timeJet_le_of_spatialRow hi ht₀ htT.le hfreq hγ hγ₀ ℓ h m q
    hC₀ hC₁ hSpatial hV hF hP hQ
  have hCost : transverseTimeCost T m q (Krec m * D ^ (20 : ℕ)) (C m * D ^ e) ≤
      transverseTimeCost 1 m q (Krec m) (C m) * D ^ (20 + e * (q + 1)) :=
    transverseTimeCost_le_parentPower (a := 20) (b := e) hT.le cfg.time_le_one hD hC₀ hC₁
      le_rfl le_rfl
  have hi₁ : i ≠ 1 := by have := (Finset.mem_Icc.mp hi).1; omega
  change W m (cfg.profiles.V i) + freq * Q m (cfg.profiles.p i) ≤
      (transverseTimeCost 1 m q (Krec m) (C m) * D ^ (20 + e * (q + 1))) *
        (if i = 1 then 0 else W m (cfg.selectedTransverseForce i))
  rw [ite_eq_right hi₁]
  exact hBound.trans (mul_le_mul_of_nonneg_right hCost (apply_nonneg (W m) _))

end

end TorusEuler.InductiveEulerStage.OnSlab
