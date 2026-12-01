/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveLaterActivationJetBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.InductiveTransverseBudget
public import Euler.Torus.Induction.LaterWaveSelection
public import Euler.Torus.Launch.ActivationPrimaryJetBounds

/-!
# The term of the residual that the switch of a later wave leaves

For a later wave of the induction, of frequency `freq` and weight `γ`, we bound `A_1 + C[A_1]`, the
leading wave without its switch plus its divergence correction.
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_activationPrimary_phaseJetBound` bounds its
scaled derivatives up to order two by a constant times `γ D^(a+27) freq^(-5/4)`, with `D` the ninth
power of the parent frequency. Here the radius exponent `a` is above a threshold, neither the
constant nor the threshold depends on the step, and `γ` is `freq^(3/4)` times the length of the seed
at the origin. `Euler.Torus.FiniteTimeSingularity` uses the bound.

## Motivation

A wave after the first is multiplied by a switch `χ̃(t)` that rises from zero to one. In the
approximate equation (5.46) of the paper the derivative `χ̃'(t)` multiplies the field
`A_1 + C[A_1]`, the leading wave without its switch plus its divergence correction, and this
product is the part `R_χ̃` of the residual `R_V`. How large is `A_1 + C[A_1]` for the wave that
the induction selects, with a constant that does not depend on the step? This module proves the
bound `‖A_1 + C[A_1]‖_[2],γ ≤ C D^{a+27} λ^{-5/4}` from the proof of Lemma 5.8, for every later
wave of the induction. It is needed for the last bound of (5.48), and so for the residual bound
of (T2) in Theorem 7.1.

## The idea

The bound holds for any wave over a parent whose spatial derivatives of order `j` are at most
a constant times `D^j` and whose flow has Jacobians at most `D`, when the pair at the origin
satisfies (5.5) and the radius `ℓ` of the envelope is a large negative power of `D`. This
module only checks that a later wave selected by the induction is such a wave. The parent is
the stage `U_{j-1}`; its derivatives are bounded through its Fourier support, with
`D = λ_{j-1}^9`; the Jacobians of its flow are at most `λ_{j-1} ≤ D`; the wave vector at the
activation time has length `λ = λ_j`; and the radius is `ℓ = D^{-a}`. The weight is
`γ(t) = λ^{3/4} |a(t, 0)|`, so the bound is relative to the size of the seed at the same time.

## Main results

* **family**
  `TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_activationPrimary_phaseJetBound`:
  there are `A ≥ 30` and `C ≥ 0` such that, for every later wave selected over a tip of the
  induction with a radius exponent `a ≥ A`, and every time `t` of the active interval, the
  derivatives up to order two of `A_1 + C[A_1]` in the scaled label and phase variables are at
  most `γ(t) · C · D^{a+27} · λ^{-5/4}`, with `D = λ_{j-1}^9` and `λ = λ_j`.

## Relations

The statement is `exists_parent_activationPrimary_phaseJetBound`, of the namespace
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData` and the module
`Euler.Torus.Launch.ActivationPrimaryJetBounds`, applied to a
`TorusEuler.InductiveEulerTip.SelectedLaterInput` (`Euler.Torus.Induction.LaterWaveSelection`).
The bounds for the derivatives of the parent are
`TorusEuler.InductiveEulerStage.exists_velocity_jet_bounds`
(`Euler.Torus.Induction.StageVelocityJetBounds`), and the conditions at the origin are carried
to label coordinates by `TorusEuler.InductiveEulerStage.OnSlab.centerWaveOn_labelWaveVector`
(`Euler.Torus.Hierarchy.InductiveTransverseBudget`).

`Euler.Torus.FiniteTimeSingularity` uses the statement: it is the field `activation` of
`TorusEuler.LaterPrimaryCosts` (`Euler.Torus.Induction.UniformStageEstimates`), one of the two
fixed costs of the later waves from which Theorem 1.1 is concluded.

## What stays open

The module gives no bound for `χ̃'` itself. The product `|χ̃'| γ ≤ μ λ_{j+1}^{-4}` of (7.10) is
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_centerWeight_switch_bound`
(`Euler.Torus.Induction.LaterStageAssembly`). The constants `A` and `C` are not computed. The
first wave has no switch, so it needs no such bound.
-/

@[expose] public section

open Set

namespace TorusEuler.InductiveEulerTip.SelectedLaterInput

open LocalizedAmplitude HierarchyTwistedProfile

noncomputable section

set_option maxHeartbeats 1100000 in
/-- The selected later wave supplies the scheduled residual's primary
two-jet bound with a uniform radius threshold and coefficient. The statement: there are `A ≥ 30`
and `C ≥ 0` such that, for every later wave `d` selected over a tip of the induction with a
radius exponent `a ≥ A`, and every time `t` between the activation time and the final time of
the step, the field `A_1 + C[A_1]` (the leading wave without its switch plus its divergence
correction, as a profile of label and phase) has all derivatives up to order two in the scaled
variables at most `γ * (C * D ^ (a + 27) * freq ^ (-5/4))`. Here `D` is the ninth power of the
parent frequency, `freq` is the frequency of the wave and `γ = freq ^ (3/4) * ‖a(t, 0)‖` is the
normalized size of the seed at the origin. This is the bound for `‖A_1 + C[A_1]‖_[2],γ` in the
proof of Lemma 5.8, which controls the part of the residual that the switch leaves; the main
theorem takes it as one of the two fixed costs of the later waves. The proof applies
`exists_parent_activationPrimary_phaseJetBound` to the parent of the tip, whose derivatives are
bounded by `exists_velocity_jet_bounds` and whose flow has Jacobians at most `D`. -/
theorem exists_activationPrimary_phaseJetBound :
    ∃ (A : ℕ) (C : ℝ), 30 ≤ A ∧ 0 ≤ C ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {p : InductiveEulerTip P n}
        {Cenv : ℝ} {a : ℕ} (d : p.SelectedLaterInput Cenv a), A ≤ a →
      ∀ t ∈ Icc p.nextActivation (P.slab (n + 2) p.nextActivation),
        let D := P.frequency (n + 1) ^ 9
        let freq := P.frequency (n + 2)
        let γ := freq ^ (3 / 4 : ℝ) * ‖d.selection.crossing.amplitude t‖
        PhaseJetBound 2 (γ * (C * D ^ (a + 27) * freq ^ (-5 / 4 : ℝ)))
          (scaledPhaseProfile d.radius d.width
            (PhysicalApproximationData.activationPrimary (h := d.width) d.seed d.parent.geometry.inverse t)) := by
  obtain ⟨W, hW, hJet⟩ := InductiveEulerStage.exists_velocity_jet_bounds
  obtain ⟨A, C, hA, hC, hPrimary⟩ :=
    PhysicalApproximationData.exists_parent_activationPrimary_phaseJetBound W hW
  refine ⟨A, C, hA, hC, ?_⟩
  intro P n p Cenv a d ha t ht D freq γ
  let T := P.slab (n + 2) p.nextActivation
  have hParentTwo : 2 ≤ P.frequency (n + 1) :=
    (by norm_num : (2 : ℝ) ≤ 4).trans d.parent_frequency_ge_four
  have hParentOne : 1 ≤ P.frequency (n + 1) := one_le_two.trans hParentTwo
  have hFreq : 1 ≤ freq := by
    change 1 ≤ P.frequency (n + 1 + 1)
    rw [P.frequency_step (n + 1)]
    exact one_le_pow₀ hParentOne
  have hFreqPos : 0 < freq := zero_lt_one.trans_le hFreq
  have hD : 2 ≤ D := hParentTwo.trans (by
    dsimp only [D]
    simpa only [pow_one] using pow_le_pow_right₀ hParentOne (show 1 ≤ (9 : ℕ) by decide))
  have hD₁ : 1 ≤ D := one_le_two.trans hD
  have hD₀ : 0 < D := zero_lt_one.trans_le hD₁
  have hRadius : d.radius ≤ (D ^ A)⁻¹ :=
    inv_anti₀ (pow_pos hD₀ _) (pow_le_pow_right₀ hD₁ ha)
  have hRadiusInv : d.radius⁻¹ ≤ D ^ a := by
    change ((D ^ a)⁻¹)⁻¹ ≤ D ^ a
    rw [inv_inv]
  have hStart : p.nextActivation ∈ Icc 0 T :=
    ⟨d.regularity.nonneg_start, d.regularity.start_lt_end.le⟩
  have hStart' : p.nextActivation ∈ Icc p.nextActivation T :=
    ⟨le_rfl, d.regularity.start_lt_end.le⟩
  have hLaunch : ‖labelWaveVector p.parent.flow 0 0 d.carrier p.nextActivation‖ = freq := by
    rw [d.carrier_transport hStart']
    exact (d.selection.crossing.launch_geometry hFreqPos).2.1
  have hc := d.parent.centerWaveOn_labelWaveVector hStart (show d.carrier = _ from rfl)
    d.selection.center
  exact hPrimary (g := d.parent.geometry) d.time_le_one hD hRadius hRadiusInv hFreq hLaunch
    d.parent.deformationOn.flow d.parent.smooth_velocity (fun u _ => p.parent.periodic_velocity u)
    (fun _ hu x => (d.parent.raw_coframe_norm_le_frequency_nine hParentTwo hu x).1)
    (fun _ hu x => (d.parent.raw_coframe_norm_le_frequency_nine hParentTwo hu x).2)
    (fun i j hj hji u hu x => hJet p.parent hParentOne i j hj hji u (d.parent.subset hu) x)
    hc d.seed d.regularity t ht

end
end TorusEuler.InductiveEulerTip.SelectedLaterInput
