/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StRealize
public import NavierStokes.Unforced.FreqTr.Realization
import PDE.Analysis.Complex.Definitions

/-!
# The weak form of the fractional equations, written in `Freq.X`

## Motivation

A weak solution is defined with integrals in physical space: pairings of the field with a
nice field `φ`, with `(-Δ)^α φ` and with the advection term. The space `Freq.X` carries the
inner product of gradients. This module rewrites the weak form as an integrated identity for
inner products in `X`. It serves the step "a weak solution is a mild solution" of the
analogue with fractional dissipation (question `unforced`).

## The idea

The inner product of two embeddings is `∫ ∇f : ∇g`. For a decay field `f` and a nice field
`φ` this is `∫ f · (-Δφ)`. So `⟨embedX (v t), embedX φ⟩` is the pairing of `v(t)` with the
nice field `-Δφ`. The weak equation tested with `-Δφ` gives its time derivative:
`-∫ v · (-Δ)^α(-Δφ) - ∫ (v·∇)v · (-Δφ)`. The operators `-Δ` and `(-Δ)^α` commute on nice
fields, so the first integral is `⟨embedX v, embedX ((-Δ)^α φ)⟩`; the second is the trilinear
form of `embedX v` against `-Δφ`. The derivative is continuous on `[a, b]`, and the
fundamental theorem of calculus gives the integrated identity.

## Main results

* **all** `Breakdown.Freq.fracWeakInX_of`: `NiceFieldProps α`, `NicePairingByParts` and
  `NiceAdvectionTrilinear` imply `FracWeakInX α`: for a weak solution `v` on `[a, b]`, a nice
  field `φ` and `t` in `[a, b]`, the function
  `s ↦ ⟨embedX (v s), embedX ((-Δ)^α φ)⟩ + trilinear (embedX (v s)) (embedX (v s)) (negSsp φ)`
  is interval integrable on `[a, t]`, and `⟨embedX (v t), embedX φ⟩` equals
  `⟨embedX (v a), embedX φ⟩` minus its integral. The hypotheses `1 < α < 3/2` of the theorem
  are not used in the proof.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StRealize`; the module uses the
embedding and the trilinear form of `NavierStokes.Unforced.FreqTr.Realization`. The theorem is
used in `NavierStokes.Unforced.Frac.SpaceExports` and
`NavierStokes.Unforced.Frac.TorusBlowupExports`, as a hypothesis of
`Breakdown.Freq.fracMildOfWeak_of`.

## What stays open

Nothing beyond the three hypotheses, which `Breakdown.Freq.niceFieldProps`,
`Breakdown.Freq.nicePairingByParts` and `Breakdown.Freq.niceAdvectionTrilinear` prove.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

theorem fracWeakInX_of (α : ℝ) (_hα : 1 < α) (_hα2 : α < 3 / 2) (h1 : NiceFieldProps α)
    (h2 : NicePairingByParts) (h3 : NiceAdvectionTrilinear) : FracWeakInX α := by
  have hE : PairingEmbed := pairingEmbed embedNormLinear_holds.1 embedNormLinear_holds.2
  intro v a b hab hw φ hφ t ht
  obtain ⟨hdec, hcont, -, -, hder, hpc⟩ := hw
  obtain ⟨-, hφd, hψn, hAn, hcomm⟩ := h1 φ hφ
  obtain ⟨⟨S, hS⟩, -, -, -, -⟩ := h1 _ hψn
  obtain ⟨-, hAd, -, -, -⟩ := h1 _ hAn
  have hm2 : MemLp (negSsp φ) 2 volume := by rw [← hS]; exact S.memLp 2 two_ne_zero volume
  have hm6 : MemLp (negSsp φ) 6 volume := by rw [← hS]; exact S.memLp 6 (by norm_num) volume
  have hGc : ContinuousOn (fun s => inner ℝ (embedX (v s)) (embedX (fractionalPowerAt α φ)) +
      trilinear (embedX (v s)) (embedX (v s)) (negSsp φ)) (Icc a b) := by
    have hq := Internal.WeakInX.continuous_trilinear_diag trilinear_holds (negSsp φ) hm2 hm6
    exact (hcont.inner continuousOn_const).add (hq.comp_continuousOn hcont)
  have hta : a ≤ t := ht.1
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hGi := (hGc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hta
  refine ⟨hGi, ?_⟩
  have hF : ∀ s ∈ Icc a b, fieldPairing (v s) (negSsp φ) = inner ℝ (embedX (v s)) (embedX φ) := by
    intro s hs
    rw [hE _ _ (hdec s hs) hφd, h2 _ _ (hdec s hs) hφ]
  have hd' : ∀ s ∈ Ioo a t, HasDerivAt (fun τ => fieldPairing (v τ) (negSsp φ))
      (-(inner ℝ (embedX (v s)) (embedX (fractionalPowerAt α φ)) +
        trilinear (embedX (v s)) (embedX (v s)) (negSsp φ))) s := by
    intro s hs
    have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hs'
    refine (hder _ hψn s hs').congr_deriv ?_
    rw [hcomm, ← h2 _ _ (hdec s hsI) hAn, ← hE _ _ (hdec s hsI) hAd, h3 _ _ (hdec s hsI) hψn]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hta ((hpc _ hψn).mono hsub)
    hd' hGi.neg
  rw [intervalIntegral.integral_neg, hF t ht, hF a ⟨le_rfl, hab.le⟩] at hftc
  linarith

end Breakdown.Freq
