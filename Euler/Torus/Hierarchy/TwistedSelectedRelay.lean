/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyTwistedSelectedRelay.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.TwistedRelayBounds

/-!
# The linear term of the source of a level, bounded by the level before

At level `p` the source begins with a linear term left by the divergence correction of level
`p - 1`. `TorusEuler.HierarchyTwistedProfile.construct_amplitudeSeminorm_relayAtLevel_le` bounds its
weighted norm of order `n`, for `2 ≤ p ≤ P`, by a constant times `K² freq⁻¹` times the norms of
order `n + 1` of the oscillation of level `p - 1`, with its pressure, and of its source. Here `K` is
a budget for the coefficients, and at `p = 2`, for the leading wave, no source enters.
`Euler.Torus.Hierarchy.SelectedLinearEstimates` applies the bound.

## Motivation

The source `H_p` of level `p` of the expansion begins with the linear term
`(∂ₜ + M) C_{p-1} + d𝗽_{p-1}` that the divergence correction of level `p - 1` leaves (equations
(5.25) and (5.26), Section 5.5 of the paper). How large is it in terms of the profiles of the
level before? The proof of Theorem 5.6 answers with Lemma 5.5: by (5.32) and the bound (5.34)
for `V_{p-1}` the linear term is at most `D^C λ⁻¹` times the size of `V_{p-1}` and of its source,
and at `p = 2` this is the bound for the leading wave with source zero. This module proves that
step for the expansion built by the recursion, in the weighted norms. It is one of the terms in
the recurrence between the levels from which Theorem 5.6 follows, and Theorem 5.6 controls the
correctors of each step of the proof of Theorem 1.1.

## The idea

For `p ≥ 3` the oscillation `V_{p-1}` is the selected solution of the transverse equation with
its source. So the linear term is the expression with four terms that the time derivative of
the potential and the commutator with the curl give, and the bound (5.32) applies with that
source. For `p = 2` the oscillation is the leading wave, which solves the transverse equation
with the switching term `χ̃' A_1` as source. The definition of the linear term at level two
subtracts the second switching term `χ̃' C[A_1]`, which is the divergence correction of the
first. What is left is the expression with source zero, so the bound holds with no source at
all. In both cases the norm of `V_{p-1}` is one summand of the entry `osc` of the table of
norms, and the norm of the source is the entry `oscSource`, which is zero at level one.

## Main results

* **family**
  `TorusEuler.HierarchyTwistedProfile.construct_amplitudeSeminorm_relayAtLevel_le`: let `G`, `M`,
  `κ` have no phase, `κ` vanish nowhere, `∂ₜG = -G M` and `∂ₜκ = -Mᵀκ` on `[0, T]`. Let the
  solvers have the twisted divergence correction as completion and transverse pressures of zero
  phase average. Let the leading pair solve the transverse equation with a source that is
  perpendicular to `κ` and has zero phase average, let its pressure have zero phase average, and
  let the switching term of the completion be the divergence correction of that source. If the
  coefficients satisfy `WaveRelayCoefficientBudget ℓ h n K` on `[t₀, T]`, `ℓ ≠ 0`, `freq > 0`,
  then for every level `2 ≤ p ≤ P` the norm `‖·‖_[n],γ` of the linear term of level `p` is at
  most `waveRelayOrderConstant n * K ^ 2 * freq⁻¹` times the sum of the entries `osc` and
  `oscSource` of order `n + 1` and level `p - 1`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.complete_zero_of_phaseIndependent`: the
  divergence correction of the zero profile is zero.

## Relations

The linear term of level `p` is `TorusEuler.HierarchyOperators.relayAtLevel`
(`Euler.Torus.Hierarchy.SourceAssembly`). The identity for it is
`TorusEuler.HierarchyTwistedProfile.material_complete_add_labelGrad_apply_relay_of_momentum` for
`p ≥ 3` and
`TorusEuler.HierarchyTwistedProfile.material_complete_add_labelGrad_sub_switch_apply_relay` for
`p = 2`, and the bound is
`TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_waveRelay_le_of_eval`, all in
`Euler.Torus.Hierarchy.TwistedRelayBounds`. The facts about the recursion come from
`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`, and the table of norms is
`TorusEuler.HierarchyTwistedProfile.actualMeasuredLevels` (`Euler.Torus.Hierarchy.ActualNorms`).

`Euler.Torus.Hierarchy.SelectedLinearEstimates` applies the theorem to the expansion over a
parent; the result is the clause `relay_bound` of `TorusEuler.HierarchySourceTermBounds`
(`Euler.Torus.Hierarchy.ConcreteRecurrence`). `complete_zero_of_phaseIndependent` is used for the
first wave, which has no switch, in `Euler.Torus.Induction.FirstWaveSelection`.

## What stays open

The budget `K` of the coefficients and the equations of `G` and `κ` are hypotheses; for a parent
they are proved in `Euler.Torus.Hierarchy.TwistedRelayCoefficientBudget`. The hypotheses on the
leading pair are those of the record
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.LeadingRelayData` and are checked
for the first and the later waves in the folder `Induction`. The bound is for the linear term
only; the products in `H_p` are estimated in the modules on the source terms.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

/-- The physical completion of the zero activation force is zero: for a coframe `G` and a wave
vector `κ` without phase, `κ` nowhere zero, the divergence correction of the zero profile is the
zero profile. The first wave has no switch, so its switching terms are zero, and this lemma
shows that the second one is the correction of the first. The potential of the zero profile is
zero, hence so is its curl. -/
theorem complete_zero_of_phaseIndependent (hT : 0 < T) (G : MP) (κ : VP)
    (hGPhase : HierarchyPeriodicProfile.PhaseIndependent G.val.val)
    (hκPhase : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0) :
    complete hT G κ hκPhase hκ 0 = 0 := by
  apply ext
  intro x hx
  have h := complete_apply_relayPotential hT G κ (0 : VP) hGPhase hκPhase hκ (map_zero _) hx.1 x.2
  have hzero : relayPotentialProfile (fun a => κ.val.val.val (x.1, a, 0))
      (fun _ => (0 : Vec3)) = fun _ => 0 := by
    simpa only [zero_smul] using relayPotentialProfile_const_smul 0
      (fun a => κ.val.val.val (x.1, a, 0)) (fun _ => (0 : Vec3))
  change (complete hT G κ hκPhase hκ 0).val.val.val (x.1, x.2) = 0
  rw [h]
  change curlOfDerivative ((hierarchyRelayLabelJet
    (relayPotentialProfile (fun a => κ.val.val.val (x.1, a, 0))
      (fun _ => (0 : Vec3))) x.2).comp (G.val.val.val (x.1, x.2.1, 0))) = 0
  simp only [hzero, hierarchyRelayLabelJet, fderiv_fun_const, Pi.zero_apply, zero_comp]
  exact map_zero curlOfDerivativeCLM

set_option maxHeartbeats 2400000 in
/-- The actual level-`p` relay is controlled by the measured oscillation
and selected source at level `p - 1`. At level two the transverse activation
force is exactly removed by its curl completion. In detail: let `G`, `M`, `κ` have no phase, let
`κ` vanish nowhere, and let `∂ₜG = -G M` and `∂ₜκ = -Mᵀκ` on `[0, T]`. Let `S` be solvers whose
completion is the twisted divergence correction and whose transverse pressures have zero phase
average. Let the leading pair satisfy `(∂ₜ + M) V_1 + κ ∂ₛ𝗽_1 = activationForce` with a pressure
of zero phase average, where `activationForce` has zero phase average and is perpendicular to
`κ`, and let `completionSwitch` be the divergence correction of `activationForce`. Let `ℓ ≠ 0`,
`freq > 0`, `0 ≤ t₀ ≤ T`, `γ` continuous and positive on `[t₀, T]`, and let the coefficients built
from `G`, `M` and `κ/freq` satisfy `WaveRelayCoefficientBudget ℓ h n K` on `[t₀, T]`. Then for
the profiles of the recursion of depth `P` and every level `2 ≤ p ≤ P`, the norm `‖·‖_[n],γ` of
`(∂ₜ + M) C_{p-1} + d𝗽_{p-1}`, with `completionSwitch` subtracted at `p = 2`, is at most
`waveRelayOrderConstant n * K ^ 2 * freq⁻¹` times `osc (n + 1) (p - 1) + oscSource (n + 1) (p - 1)`,
the entries of the table of norms for the oscillation of level `p - 1`, with its pressure, and
for its source. This is the bound for the linear term of `H_p` in the proof of Theorem 5.6 of
the paper. The proof identifies the linear term with the expression with four terms, for the
leading wave at `p = 2` and for the selected transverse solution at `p ≥ 3`, and applies
`boundedWeightSeminorm_waveRelay_le_of_eval` with the weight `1/γ`. -/
theorem construct_amplitudeSeminorm_relayAtLevel_le (hT : 0 < T)
    (G M : MP) (κ : VP)
    (hGPhase : HierarchyPeriodicProfile.PhaseIndependent G.val.val)
    (hMPhase : HierarchyPeriodicProfile.PhaseIndependent M.val.val)
    (hκPhase : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0)
    (hGdot : ∀ t ∈ Icc 0 T, ∀ a,
      HasDerivWithinAt (fun r => G.val.val.val (r, a, 0))
        (-((G.val.val.val (t, a, 0)).comp (M.val.val.val (t, a, 0)))) (Icc 0 T) t)
    (hκdot : ∀ t ∈ Icc 0 T, ∀ a, HasDerivWithinAt
      (fun r => κ.val.val.val (r, a, 0))
      (-((M.val.val.val (t, a, 0)).adjoint (κ.val.val.val (t, a, 0)))) (Icc 0 T) t)
    (S : FiniteHierarchySolvers (twistedHierarchyOperators hT G M κ))
    (hcomplete : ∀ v, S.complete v = complete hT G κ hκPhase hκ v)
    {P p : ℕ} (hp : p ∈ Finset.Icc 2 P) (completionSwitch residual activationForce : VP)
    (hR : (twistedHierarchyOperators hT G M κ).average residual = residual)
    (leading : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ))
    (hLeading : let ops := twistedHierarchyOperators hT G M κ
      ops.material leading.V + ops.phaseGrad leading.p = activationForce)
    (hSwitch : completionSwitch = complete hT G κ hκPhase hκ activationForce)
    (hActivationMean : (twistedHierarchyOperators hT G M κ).average activationForce = 0)
    (hActivationTransverse : ∀ t ∈ Icc 0 T, ∀ a s,
      ⟪κ.val.val.val (t, a, 0), activationForce.val.val.val (t, a, s)⟫_ℝ = 0)
    (hLeadingP : ∀ t ∈ Icc 0 T, ∀ a, phaseMean (fun r => leading.p.val.val.val (t, a, r)) = 0)
    (hSelectedP : ∀ f hf, ∀ t ∈ Icc 0 T, ∀ a,
      phaseMean (fun r => (S.solveTransverse f hf).val.p.val.val.val (t, a, r)) = 0)
    (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) {freq K : ℝ} (hfreq : 0 < freq)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hCoeff : WaveRelayCoefficientBudget ℓ h n K
      (fun (t : Icc t₀ T) a => G.val.val.val (t, a, 0))
      (fun (t : Icc t₀ T) a => M.val.val.val (t, a, 0))
      (fun (t : Icc t₀ T) a => freq⁻¹ • κ.val.val.val (t, a, 0))) :
    let ops := twistedHierarchyOperators hT G M κ
    let u := S.construct P completionSwitch residual hR leading
    let s := actualMeasuredLevels ops u P completionSwitch residual freq hfreq.le
      ℓ h hT ht₀ htT γ hγ hpos
    amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos (ops.relayAtLevel u completionSwitch p) ≤
      waveRelayOrderConstant n * K ^ 2 * freq⁻¹ *
        (s.osc (n + 1) (p - 1) + s.oscSource (n + 1) (p - 1)) := by
  intro ops u s
  let i := p - 1
  let W (m : ℕ) : Seminorm ℝ VP := amplitudeSeminorm False ℓ h m hT ht₀ htT γ hγ hpos
  let Wp (m : ℕ) : Seminorm ℝ SP := amplitudeSeminorm False ℓ h m hT ht₀ htT γ hγ hpos
  let H := ops.sourceBeforeMean u P completionSwitch i
  let F := -(H - ops.average H) - hierarchyAdvectionAtLevel P 1 i (ops.meanPhaseProduct u)
  let F' := if p = 2 then 0 else F
  let R := ops.relayAtLevel u completionSwitch p
  obtain ⟨h₂, hP⟩ := Finset.mem_Icc.mp hp
  have hiRetained : i ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
  -- the correction of level `p - 1` is the twisted divergence correction of its oscillation
  have hC : u.C i = complete hT G κ hκPhase hκ (u.V i) :=
    (S.construct_completion hiRetained completionSwitch residual hR leading).trans (hcomplete _)
  have transverseAt (o : HierarchyTransverseOutput ops) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
      ⟪κ.val.val.val (t, x.1, 0), o.V.val.val.val (t, x)⟫_ℝ = 0 := by
    have h := transverse_of_phaseAdv_eq_zero hT G M κ o.V o.phaseAdv_V
      (t, x) ⟨ht, mem_univ _⟩
    rwa [hκPhase (t, x.1, 0) ⟨ht, mem_univ _⟩ x.2] at h
  -- the linear term is the expression with four terms, with the source `F'` (zero at `p = 2`)
  have hData : ops.average (u.V i) = 0 ∧ ops.average F' = 0 ∧
      ∀ t ∈ Icc 0 T, ∀ x, R.val.val.val (t, x) = waveRelayAt G M κ (u.V i) F' t x := by
    by_cases hp₂ : p = 2
    -- level two: the leading wave; subtracting the switching term leaves the source zero
    · have hi : i = 1 := by dsimp [i]; omega
      obtain ⟨hv, hpr, _, _⟩ := S.construct_leading P completionSwitch residual hR leading
      have hV : u.V i = leading.V := by rw [hi]; exact hv
      have hpV : u.p i = leading.p := by rw [hi]; exact hpr
      have hf : F' = 0 := ite_eq_left hp₂
      refine ⟨hV.symm ▸ leading.average_V, hf.symm ▸ map_zero _, ?_⟩
      intro t ht x
      have hEval := material_complete_add_labelGrad_sub_switch_apply_relay hT G M κ
        leading.V activationForce leading.p hGPhase hMPhase hκPhase hκ
        leading.average_V hActivationMean hGdot hκdot
        (fun r hr a s => transverseAt leading r hr (a, s)) hActivationTransverse hLeadingP hLeading ht x
      change (ops.material (u.C i) + ops.labelGrad (u.p i) -
        (if p = 2 then completionSwitch else 0)).val.val.val (t, x) = _
      rw [hC, hV, hpV, ite_eq_left hp₂, hSwitch, hf]
      exact hEval
    -- higher levels: the selected solution of the transverse equation with its source
    · have hiCorrection : i ∈ Finset.Icc 2 P :=
        Finset.mem_Icc.mpr ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
      obtain ⟨hf, hV, hpV⟩ := S.construct_transverse_selected hiCorrection
        completionSwitch residual hR leading
      let o := (S.solveTransverse F hf).val
      change u.V i = o.V at hV
      change u.p i = o.p at hpV
      have hf' : F' = F := ite_eq_right hp₂
      refine ⟨hV.symm ▸ o.average_V, hf'.symm ▸ hf, ?_⟩
      intro t ht x
      have hEval := material_complete_add_labelGrad_apply_relay_of_momentum hT G M κ
        o.V F o.p hGPhase hMPhase hκPhase hκ o.average_V hGdot hκdot
        (fun r hr a s => transverseAt o r hr (a, s)) (hSelectedP F hf)
        (S.solveTransverse F hf).property ht x
      change (ops.material (u.C i) + ops.labelGrad (u.p i) -
        (if p = 2 then completionSwitch else 0)).val.val.val (t, x) = _
      rw [hC, hV, hpV, ite_eq_right hp₂, sub_zero, hf']
      exact hEval
  -- the bound (5.32) with the weight `1/γ` on `[t₀, T]`
  have hbase := boundedWeightSeminorm_waveRelay_le_of_eval hT G M κ (u.V i) F' R
    ℓ h hℓ n hfreq (Icc_subset_Icc_left ht₀) (fun t => (γ t)⁻¹)
    (inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos).choose_spec
    hData.1 hData.2.1 (fun t ht x => hData.2.2 t (Icc_subset_Icc_left ht₀ ht) x) hCoeff
  -- the two norms on the right are at most the entries `osc` and `oscSource` of the table
  have hv : W (n + 1) (u.V i) ≤ s.osc (n + 1) i := by
    change _ ≤ W (n + 1) (u.V i) + freq * Wp (n + 1) (u.p i)
    exact le_add_of_nonneg_right (mul_nonneg hfreq.le (apply_nonneg _ _))
  have hf : W (n + 1) F' ≤ s.oscSource (n + 1) i := by
    change W (n + 1) (if p = 2 then 0 else F) ≤ if i = 1 then 0 else W (n + 1) F
    have hi : i = 1 ↔ p = 2 := by dsimp [i]; omega
    by_cases hp₂ : p = 2
    · rw [ite_eq_left hp₂, ite_eq_left (hi.mpr hp₂), map_zero]
    · rw [ite_eq_right hp₂, ite_eq_right (fun h => hp₂ (hi.mp h))]
  exact hbase.trans (mul_le_mul_of_nonneg_left (add_le_add hv hf) (by
    unfold waveRelayOrderConstant
    positivity))

end

end TorusEuler.HierarchyTwistedProfile
