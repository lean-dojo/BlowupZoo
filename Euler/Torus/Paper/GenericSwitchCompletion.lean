/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperGenericSwitchCompletion.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.LocalizedSeedRegularity
public import Euler.Torus.Hierarchy.TwistedCompletion

/-!
# The divergence correction commutes with a factor that depends on time only

## Motivation

In Subsection 3.1 of the paper a later wave is multiplied by a cutoff `χ(t)` in time, and (3.7)
uses without comment that the divergence correction follows: `C₁ = χ C[A₁] = C[χ A₁]`. The
same fact gives the second term of the activation residual (3.8), `χ' C[A₁]`, as the
correction of `χ' A₁`. These identities enter Lemma 5.5 for the unswitched wave and the
residual formula of Lemma 5.8. Does the correction operator of the library have this
property? This module proves it at one time, for a profile that is at that time a multiple
of a wave extended from the label cell. Neither main theorem uses this module.

## The idea

The divergence correction of a transverse profile `V` of zero phase average is
`C[V] = 𝐝 × Q[V]`, where the potential `Q[V] = -∂ₛ⁻¹(κ × V)/|κ|²` is a primitive in the phase
at fixed time and label, and the curl `𝐝 ×` differentiates in the label only. Neither
operation acts on the time. So if `V(t, ·, ·) = c(t) W(t, ·, ·)` at a time `t`, then
`Q[V] = c(t) Q[W]` and `C[V] = c(t) C[W]` at that time. No smoothness of `W` in time is
needed, only the identity at the time `t`.

## Main results

* **lemma** `TorusEuler.HierarchyTwistedProfile.complete_smul_wrapped_eval`: let `V` be a
  profile of zero phase average over a coframe `G` and a wave vector `κ` that does not depend
  on the phase and does not vanish. If at a time `t` of `[0, T]` the profile equals `c(t)`
  times the extension of a function `raw` from the label cell, at all labels and phases, then
  the completion of `V` at `(t, a, s)` is `c(t)` times the curl in the coframe `G` of the
  potential of that extension.

## Relations

The completion is `TorusEuler.HierarchyTwistedProfile.complete`
(`Euler.Torus.Hierarchy.TwistedCompletion`), which on profiles of zero average is the curl
`TorusEuler.HierarchySmoothProfile.profileSlowCurl` of the potential
`TorusEuler.HierarchySmoothProfile.profileWavePotential`
(`Euler.Torus.Hierarchy.ConcreteCompletion`); the potential at fixed label is
`TorusEuler.wavePotential` (`Euler.Torus.Phase.WaveCompletion`). The extension from the cell
is `TorusEuler.phaseTwistedPeriodizeCentered`. `Euler.Torus.Paper.GenericWaveSwitchIdentities`
applies the lemma with `c = χ` and `c = χ'` to the leading wave, and
`Euler.Torus.Paper.HierarchyUnswitchedRelay` uses it for the unswitched wave of Lemma 5.5.

## What stays open

The statement is pointwise in time and gives a formula, not an estimate. It asks that the
profile has zero phase average, which the modules that use it prove for the leading wave.
-/

@[expose] public section

open ContinuousLinearMap Filter Set
open scoped ContDiff Topology

namespace TorusEuler.HierarchyTwistedProfile

set_option maxHeartbeats 900000 in
/-- The wrapped curl completion preserves a time-only scalar factor on
the whole label space. It uses only the profile identity at the given time. Let `G` be a
coframe profile and `κ₀` a wave-vector profile that does not depend on the phase, does not
vanish on `[0, T]` and has the values `κ(t, a)`. Let `V` be a profile with zero phase average,
and suppose that at a time `t` of `[0, T]` one has `V(t, b, q) = c(t) W(t, b, q)` for all labels
`b` and phases `q`, where `W` is the extension `phaseTwistedPeriodizeCentered k raw` of a
function `raw` from the label cell. Then the divergence correction of `V` at `(t, a, s)` is
`c(t)` times the curl, in the coframe `G(t, a, s)`, of the potential
`b ↦ wavePotential (κ(t, b)) (W(t, b, ·)) s`. In the notation of the paper,
`C[c W] = c C[W]` at the time `t`. With `c = χ` and `c = χ'` this gives `C₁ = χ C[A₁]` of (3.7)
and the term `χ' C[A₁]` of (3.8). The proof unfolds the completion into the curl of the
potential and takes the scalar `c(t)` out of the primitive in the phase and out of the
derivative in the label. -/
theorem complete_smul_wrapped_eval {T : ℝ} {k : Vec3} (hT : 0 < T)
    (G : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3))
    (κ₀ V : HierarchyTwistedProfile T k Vec3)
    (hPhase : HierarchyPeriodicProfile.PhaseIndependent κ₀.val.val)
    (hκ₀ : ∀ t ∈ Icc 0 T, ∀ a, κ₀.val.val.val (t, a, 0) ≠ 0)
    {κ : ℝ → Vec3 → Vec3} {c : ℝ → ℝ} {raw : ℝ → Vec3 → ℝ → Vec3}
    (hκ : ∀ x ∈ hierarchyProfileSlab T, κ₀.val.val.val x = κ x.1 x.2.1)
    (hMean : profilePhaseAverage hT V = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hWrapped : ∀ b q, V.val.val.val (t, b, q) = c t • phaseTwistedPeriodizeCentered k raw t b q)
    (a : Vec3) (s : ℝ) :
    (complete hT G κ₀ hPhase hκ₀ V).val.val.val (t, a, s) =
      c t • curlOfDerivative ((fderiv ℝ (fun b =>
        wavePotential (κ t b) (phaseTwistedPeriodizeCentered k raw t b) s) a).comp
          (G.val.val.val (t, a, s))) := by
  let Q := HierarchySmoothProfile.profileWavePotential hT κ₀.val.val hκ₀ V.val.val
  let P (b : Vec3) := wavePotential (κ t b) (phaseTwistedPeriodizeCentered k raw t b) s
  have hQ : (fun b => Q.val (t, b, s)) = c t • P := by
    funext b
    rw [HierarchySmoothProfile.profileWavePotential_apply hT κ₀.val.val hκ₀ V.val.val ht,
      hκ _ (show (t, b, (0 : ℝ)) ∈ hierarchyProfileSlab T from ⟨ht, mem_univ _⟩),
      funext (hWrapped b)]
    exact wavePotential_const_smul _ _ _ _
  rw [complete_val_val_of_phaseMean_zero hT G κ₀ hPhase hκ₀ V hMean]
  change (HierarchySmoothProfile.profileSlowCurl hT G.val.val Q).val (t, a, s) = _
  rw [HierarchySmoothProfile.profileSlowCurl_apply hT G.val.val Q ht, hQ,
    fderiv_const_smul_field, Pi.smul_apply, smul_comp, curlOfDerivative_smul]

end TorusEuler.HierarchyTwistedProfile
