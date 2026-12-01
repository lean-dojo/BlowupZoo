/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/LaterWaveDerivativeBudgets.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Launch.FirstWaveDerivativeBudgets
public import Euler.Torus.Launch.LaterWaveHierarchyInput

/-!
# The leading wave of a later step in the weighted norms

Bounds at each time for the rescaled leading wave of a later step give bounds in the weighted norm
`‖·‖_{[n],γ}`. The main result,
`TorusEuler.LocalizedAmplitude.SeedOn.twistedLeading_pressure_amplitudeSeminorm_le_of_scaledJetBounds`,
says: if at each `t ∈ [t₀, T]` the rescaled switched leading wave has all derivatives up to order
`n` at most `γ(t) BV`, then `‖V₁‖_{[n],γ} ≤ N BV`. The same holds for `freq` times the pressure with
a bound `BP`, and `N` is the number of terms of the norm.
`Euler.Torus.Hierarchy.ParentSeedJetBudgets` uses it.

## Motivation

In which norm is the leading wave of a step measured, and how does one reach it from bounds at
each time? Part (iii) of Lemma 5.3 of the paper, the bound (5.22), is stated in the norm
`‖·‖_{[n],γ}` of (D.1): a finite sum of suprema, over time, label and phase, of weighted
derivatives divided by the size `γ(t)` of the seed. For a wave after the first, the bounds for
the leading wave over a parent are proved first at each time, for all derivatives up to order
`n` of the profile on the label cell in rescaled variables. This module passes from those
bounds to the norms of the leading velocity and of the leading pressure as profiles on all
labels. It is the last step of (5.22) for a wave after the first, and the bounds of Theorem 5.6
for the expansion of such a wave start from it.

## The idea

The profiles on all labels agree on the closed label cell with the switched leading wave and
its pressure, which are smooth there, and they are invariant under the lattice translations
with the shift of the phase. So a bound for the rescaled derivatives on the cell holds at all
labels. Each term of the norm is the supremum over `[t₀, T]` of one mixed derivative of the
profile divided by `γ(t)`. So if the derivatives at the time `t` are at most `γ(t) B`, the norm
is at most `B` times the number of its terms.

## Main results

* **family**
  `TorusEuler.LocalizedAmplitude.SeedOn.twistedLeading_pressure_amplitudeSeminorm_le_of_scaledJetBounds`:
  let `w` be a seed on the envelope with its regularity record, and let `γ` be continuous and
  positive on `[t₀, T]`. If at each `t ∈ [t₀, T]` the rescaled switched leading wave has all
  derivatives up to order `n` at most `γ(t) BV`, and `freq` times the rescaled switched pressure
  has all derivatives up to order `n` at most `γ(t) BP`, with `freq`, `BV`, `BP ≥ 0`, then
  `‖V₁‖_{[n],γ} ≤ N BV` and `freq ‖p₁‖_{[n],γ} ≤ N BP`, where `N` is the number of terms of the
  norm.

## Relations

The two steps are `HierarchyTwistedProfile.phaseJetBound_of_centeredCell` and
`HierarchyTwistedProfile.amplitudeSeminorm_le_of_scaledJetBound`
(`Euler.Torus.Launch.FirstWaveDerivativeBudgets`), where they are used for the first wave. The
profiles `SeedOn.twistedLeading` and `SeedOn.twistedPressure` and their values on the cell are
in `Euler.Torus.Launch.LaterWaveHierarchyInput`, and the smoothness of the switched wave and of
its pressure is `SeedOn.contDiffOn_switchedLeading` and `SeedOn.contDiffOn_switchedPressure`
(`Euler.Torus.Amplification.LocalizedSeedRegularity`). The norm is `amplitudeSeminorm`
(`Euler.Torus.Hierarchy.ActualNorms`).

The theorem is used by `LocalizedAmplitude.exists_parent_seed_twistedLeading_ampSeminorm_le`
(`Euler.Torus.Hierarchy.ParentSeedJetBudgets`), which is (5.22) for a wave after the first over
a parent with the bounds of Proposition 5.1.

## What stays open

The bounds at each time are hypotheses. They are proved, with a power of the parent bound `D`,
in `LocalizedAmplitude.exists_parent_seed_leadingAndSlowJetBounds`
(`Euler.Torus.Hierarchy.ParentSeedJetBudgets`). The number `N` of terms depends on the order `n`
only and is not evaluated.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff

namespace TorusEuler.LocalizedAmplitude.SeedOn

noncomputable section

variable {M : ℝ → Vec3 → Vec3 →L[ℝ] Vec3} {κ : ℝ → Vec3 → Vec3}
  {center : ℝ → Vec3} {t₀ T ell D C : ℝ} {w : SeedOn M κ center t₀ T ell D C}
  {r h : ℝ}

/-- The later-wave form of (5.22) for the actual wrapped profiles follows from
the raw scaled jet budgets, with only the count of admissible mixed words. Let `w` be a seed on
the envelope with its regularity record `d`, let `γ` be continuous and positive on `[t₀, T]`, and
let `freq`, `BV`, `BP ≥ 0`. Suppose that at each `t ∈ [t₀, T]` the switched leading wave,
rescaled by `(a, z) ↦ (ell a, h z)`, has all derivatives up to order `n` at most `γ t * BV`, and
that `freq` times the switched pressure has all derivatives up to order `n` at most `γ t * BP`.
Then the norms `‖·‖_{[n],γ}` (`amplitudeSeminorm`) of the leading velocity and pressure on all
labels satisfy `‖V₁‖ ≤ N * BV` and `freq * ‖p₁‖ ≤ N * BP`, where `N` is the number of sorted
derivative words of length at most `n`.

This is the passage from bounds at each time to the norm in which (5.22) and Theorem 5.6 of the
paper are stated. The proof carries the bounds from the label cell to all labels with
`HierarchyTwistedProfile.phaseJetBound_of_centeredCell` and sums over the terms of the norm with
`HierarchyTwistedProfile.amplitudeSeminorm_le_of_scaledJetBound`. -/
theorem twistedLeading_pressure_amplitudeSeminorm_le_of_scaledJetBounds
    (d : w.HierarchyRegularity r h) (k : Vec3) (n : ℕ) {freq BV BP : ℝ}
    (hfreq : 0 ≤ freq) (hBV : 0 ≤ BV) (hBP : 0 ≤ BP)
    {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hV : ∀ t ∈ Icc t₀ T, PhaseJetBound n (γ t * BV)
      (scaledPhaseProfile ell h (w.switchedLeading r h t)))
    (hP : ∀ t ∈ Icc t₀ T, PhaseJetBound n (γ t * BP)
      (scaledPhaseProfile ell h (fun a z => freq * w.switchedPressure r h t a z))) :
    let count : ℝ := (hierarchyAdmissibleWords (Fin 4) n).card
    HierarchyTwistedProfile.amplitudeSeminorm False ell h n d.end_pos d.nonneg_start
      d.start_lt_end.le γ hγ hpos (twistedLeading d k) ≤ count * BV ∧
    freq * HierarchyTwistedProfile.amplitudeSeminorm False ell h n d.end_pos d.nonneg_start
      d.start_lt_end.le γ hγ hpos (twistedPressure d k) ≤ count * BP := by
  let v := twistedLeading d k
  let p := twistedPressure d k
  let P : HierarchyTwistedProfile T k ℝ := freq • p
  -- the switched wave and its pressure are smooth at each time of `[t₀, T]`
  have hVwhole := w.contDiffOn_switchedLeading d.start_lt_end d.rate_nonneg d.envelope_pos
    d.phase_pos d.phase_le_one d.amplitude_smooth
  have hPwhole := w.contDiffOn_switchedPressure d.start_lt_end d.rate_nonneg d.envelope_pos
    d.phase_pos d.phase_le_one d.strain_smooth d.covector_smooth d.covector_nonzero d.amplitude_smooth
  have hVreg (t : ℝ) (ht : t ∈ Icc t₀ T) :
      ContDiff ℝ ∞ (Function.uncurry (w.switchedLeading r h t)) := by
    apply contDiffOn_univ.mp
    exact hVwhole.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht.2, mem_univ _⟩)
  have hPreg (t : ℝ) (ht : t ∈ Icc t₀ T) :
      ContDiff ℝ ∞ (Function.uncurry (fun a z => freq * w.switchedPressure r h t a z)) := by
    apply contDiff_const.mul
    apply contDiffOn_univ.mp
    exact hPwhole.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht.2, mem_univ _⟩)
  -- on the closed label cell the profiles on all labels are the switched wave and its pressure
  have hcellV (t : ℝ) (ht : t ∈ Icc t₀ T) (a : Vec3) (ha : a ∈ centeredCell) (z : ℝ) :
      v.val.val.val (t, a, z) = w.switchedLeading r h t a z :=
    twistedLeading_cell_eval d k ⟨d.nonneg_start.trans ht.1, ht.2⟩ ha z
  have hcellP (t : ℝ) (ht : t ∈ Icc t₀ T) (a : Vec3) (ha : a ∈ centeredCell) (z : ℝ) :
      P.val.val.val (t, a, z) = freq * w.switchedPressure r h t a z := by
    change freq * p.val.val.val (t, a, z) = _
    rw [show p.val.val.val (t, a, z) = _ from
      twistedPressure_cell_eval d k ⟨d.nonneg_start.trans ht.1, ht.2⟩ ha z]
  -- so the bounds on the cell hold at all labels
  have hWrapV (t : ℝ) (ht : t ∈ Icc t₀ T) : PhaseJetBound n (γ t * BV)
      (scaledPhaseProfile ell h (fun a z => v.val.val.val (t, a, z))) :=
    HierarchyTwistedProfile.phaseJetBound_of_centeredCell ⟨d.nonneg_start.trans ht.1, ht.2⟩
      d.envelope_pos.ne' d.phase_pos.ne' (hVreg t ht) (hcellV t ht) (hV t ht)
  have hWrapP (t : ℝ) (ht : t ∈ Icc t₀ T) : PhaseJetBound n (γ t * BP)
      (scaledPhaseProfile ell h (fun a z => P.val.val.val (t, a, z))) :=
    HierarchyTwistedProfile.phaseJetBound_of_centeredCell ⟨d.nonneg_start.trans ht.1, ht.2⟩
      d.envelope_pos.ne' d.phase_pos.ne' (hPreg t ht) (hcellP t ht) (hP t ht)
  -- sum over the terms of the norm
  refine ⟨HierarchyTwistedProfile.amplitudeSeminorm_le_of_scaledJetBound d.end_pos
    d.nonneg_start d.start_lt_end.le hγ hpos d.envelope_pos.ne' d.phase_pos.ne' hBV hWrapV, ?_⟩
  have hpBound := HierarchyTwistedProfile.amplitudeSeminorm_le_of_scaledJetBound (u := P)
    d.end_pos d.nonneg_start d.start_lt_end.le hγ hpos d.envelope_pos.ne' d.phase_pos.ne' hBP hWrapP
  change (HierarchyTwistedProfile.amplitudeSeminorm False ell h n d.end_pos d.nonneg_start
    d.start_lt_end.le γ hγ hpos) (freq • p) ≤ _ at hpBound
  rwa [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hfreq] at hpBound

end
end TorusEuler.LocalizedAmplitude.SeedOn
