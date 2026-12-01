/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.WeakRegular
public import NavierStokes.Unforced.FracCert.HeldWeakProfileParts
public import NavierStokes.Unforced.FracCert.GradientOrthogonal
public import NavierStokes.Unforced.Cert.Convection
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate
public import PDE.Analysis.Complex.Definitions

/-!
# The residual of a weak rotating profile is orthogonal to nice fields

## Motivation

A weak rotating profile satisfies its equation against nice fields, with the derivatives on
the test field. Once the profile is known to be smooth, the same identity must be written with
the residual of the profile, the left side of the equation at each point. This module does it.
It serves the step "a weak rotating profile is a profile" of the analogue with fractional
dissipation (question `unforced`).

## The idea

Let `V` be the smooth field of `U` and `P` its pressure. Pair the residual
`drift V + (-Δ)^α V + (V·∇)V + ∇P` with a nice field `φ`, term by term. The drift moves to `φ`
as the drift adjoint. The fractional power is symmetric for a smooth bounded field and a
Schwartz field. The advection term gives `trilinear U U φ`, because the gradient of `V` is
the gradient of `U` in `X`. The pressure gradient is a gradient field in `L²` and `φ` is
divergence free, so their pairing vanishes. The sum is the left side of the weak equation,
which is zero.

## Main results

* **all** `Breakdown.FracCert.residualNice_of`: assume `SymbolL1OfMomentsStatement`,
  `FieldSmoothOfMomentsStatement` and `PressureGradientSquareStatement`. Then for
  `1 < α < 5/4`, a weak rotating profile `U` with rate `a` and all moments, and a nice field
  `φ`, `∫ ⟨profileResidual α a U, φ⟩ = 0` (`ResidualNiceStatement`).
* **general lemma** `Breakdown.FracCert.ResidualNiceInternal.isGradientField_of`: the gradient of a
  smooth function is a gradient field in the sense of the certificate.

There is 1 further lemma.

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCert.WeakRegularParts`. The proof uses
`Breakdown.SteadyCert.driftNicePairing` and `Breakdown.SteadyCert.niceSolenoidal`
(`NavierStokes.Unforced.FracCert.HeldWeakProfileParts`),
`Breakdown.SteadyCert.gradientOrthogonal`
(`NavierStokes.Unforced.FracCert.GradientOrthogonal`), the lemmas of
`NavierStokes.Unforced.FracCert.WeakRegular` and `NavierStokes.Unforced.Cert.Convection`.
`NavierStokes.Unforced.FracCert.Main` passes the theorem to
`Breakdown.FracCert.weakProfileRegular_of`; `NavierStokes.Unforced.FracCert.FarFieldPairing`
uses `isWeakGradient_of`.

The module uses the shared lemmas `Breakdown.isWeakGradient_of` of
`NavierStokes.Unforced.Space.Calculus`, `Breakdown.SteadyCert.entrySq_le` of
`NavierStokes.Unforced.FracCert.DefsLemmas`, and `MeasureTheory.integrable_inner_of_memLp_two` of
`NavierStokes.Unforced.Space.Measure`.

## What stays open

Nothing beyond the three hypotheses, which other modules of the folder prove.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform SchwartzMap

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

namespace ResidualNiceInternal

theorem isGradientField_of {P : Space → ℝ} (hP : ContDiff ℝ ∞ P) :
    SteadyCert.IsGradientField (gradientAt P) := by
  have hc := continuous_gradientAt hP
  refine ⟨P, fun K hK => ?_, fun K hK => ?_, hc.aestronglyMeasurable, fun φ hφ j => ?_⟩
  · exact (hP.continuous.pow 2).continuousOn.integrableOn_compact hK
  · exact (hc.norm.pow 2).continuousOn.integrableOn_compact hK
  · have h := SteadyCert.HeldWeakProfilePartsInternal.test_ibp hφ (hP.of_le (by simp)) (unitVector j)
    simp only [smul_eq_mul] at h
    rw [h]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [real_inner_comm, SteadyCert.HeldWeakProfilePartsInternal.inner_gradient]
    simp [unitVector]

end ResidualNiceInternal

open WeakRegularInternal ResidualNiceInternal in
theorem residualNice_of (h1 : SymbolL1OfMomentsStatement) (h2 : FieldSmoothOfMomentsStatement)
    (t5 : PressureGradientSquareStatement) : ResidualNiceStatement := by
  intro α hα hα2 a U hW hM φ hφ
  have hφ' := hφ
  obtain ⟨m, hm, rfl⟩ := hφ
  have hwm := (h1 U hM).1
  have hvel := (h1 U hM).2
  obtain ⟨hV, hB⟩ := h2 _ (moments_clean U hwm) (cleanSymbol_conjSym _)
  rw [physField_clean U] at hV hB
  set V := physField (symbolX U) with hVdef
  set P := profilePressure U with hPdef
  have hP : ContDiff ℝ ∞ P := pressureSmooth_of h1 U hM
  have hV6 : MemLp V 6 volume := (Lp.memLp (velocity U)).ae_eq hvel
  have hVm : AEStronglyMeasurable V volume := hV.continuous.aestronglyMeasurable
  have hDc : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by simp)
  have t2 := velocityGradientSquare_of h1 U hM
  have hE : Integrable (fun y => SteadyCert.entrySq (fderiv ℝ V y)) := by
    have hs : Integrable (fun y => ‖fderiv ℝ V y‖ ^ 2) :=
      (memLp_two_iff_integrable_sq t2.aestronglyMeasurable).1 t2
    refine (hs.const_mul 3).mono' ?_ (ae_of_all _ fun y => ?_)
    · unfold SteadyCert.entrySq
      exact (continuous_finsetSum _ fun i _ =>
        ((hDc.clm_apply continuous_const).norm.pow 2)).aestronglyMeasurable
    · have h0 : 0 ≤ SteadyCert.entrySq (fderiv ℝ V y) := by
        unfold SteadyCert.entrySq; positivity
      rw [Real.norm_of_nonneg h0]
      exact SteadyCert.entrySq_le _
  obtain ⟨-, eD⟩ := SteadyCert.driftNicePairing α a (by linarith) V (fderiv ℝ V) hVm hV6
    hDc.aestronglyMeasurable hE (weakGradient_of_smooth hV) (niceField m) hφ'
  have hS := FracInternal.NiceField.fieldS_coe hm
  obtain ⟨iA1, -, eA⟩ := symmetryRapid α hα (by linarith) V hV (fun j _ => hB j)
    (FracInternal.NiceField.fieldS hm)
  rw [hS] at iA1 eA
  have hg : ∀ j : Fin 3, (fun y => fderiv ℝ V y (unitVector j)) =ᵐ[volume]
      (partialX j U : Space → Space) := fun j =>
    Cert.Internal.Convection.partialX_ae_of_weakGradient (isWeakGradient_of hV) U hvel.symm j
  have htri : trilinear U U (niceField m) = ∫ y, inner ℝ (advectionAt V y) (niceField m y) := by
    unfold trilinear
    apply integral_congr_ae
    have hg' : ∀ᵐ y ∂volume, ∀ j, fderiv ℝ V y (unitVector j) = (partialX j U : Space → Space) y :=
      ae_all_iff.2 hg
    filter_upwards [hvel, hg'] with y h1y h2y
    simp only [h1y, ← h2y]
    exact Breakdown.Freq.Internal.Advection.sum_coord_inner _ _ _
  have hsol := SteadyCert.niceSolenoidal _ hφ'
  have hφ2 := hsol.1
  have e0 : ∫ y, inner ℝ (gradientAt P y) (niceField m y) = 0 :=
    SteadyCert.gradientOrthogonal _ _ (isGradientField_of hP) (t5 U hM) hsol
  have iAd := MeasureTheory.integrable_inner_of_memLp_two
    (advectionSquare_of h1 h2 (velocityGradientSquare_of h1) U hM) hφ2
  have iG := MeasureTheory.integrable_inner_of_memLp_two (t5 U hM) hφ2
  have hWt := residualWeighted_of h1 h2 (velocityInverseWeight_of h1 h2) (velocityGradientSquare_of h1)
    (powerSquare_of h1) (advectionSquare_of h1 h2 (velocityGradientSquare_of h1)) t5 α hα hα2 a U hM
  have hc := residualContinuous_of h1 h2 α hα hα2 a U hM
  let Mm := hm.2.1.toSchwartzMap hm.1
  have enf : niceField m = fun y => realVec ((𝓕⁻ Mm) y) := physField_of_rapid Mm rfl
  have iT : Integrable (fun y => inner ℝ (profileResidual α a U y) (niceField m y)) := by
    rw [enf]; exact integrable_pairing hc hWt _
  have hsplit : ∀ y, inner ℝ (profileResidual α a U y) (niceField m y) =
      inner ℝ (SteadyCert.driftField α a V (fderiv ℝ V) y) (niceField m y) +
        (inner ℝ (fractionalPowerAt α V y) (niceField m y) +
          inner ℝ (advectionAt V y) (niceField m y) + inner ℝ (gradientAt P y) (niceField m y)) := by
    intro y
    simp only [← inner_add_left]
    congr 1
    simp only [profileResidual, rotatingProfileResidual, SteadyCert.driftField, one_smul, advectionAt]
    abel
  have iR1 : Integrable (fun y => inner ℝ (fractionalPowerAt α V y) (niceField m y) +
      inner ℝ (advectionAt V y) (niceField m y)) := iA1.add iAd
  have iR : Integrable (fun y => inner ℝ (fractionalPowerAt α V y) (niceField m y) +
      inner ℝ (advectionAt V y) (niceField m y) + inner ℝ (gradientAt P y) (niceField m y)) := iR1.add iG
  have iDr : Integrable (fun y => inner ℝ (SteadyCert.driftField α a V (fderiv ℝ V) y) (niceField m y)) :=
    (iT.sub iR).congr (ae_of_all _ fun y => by simp only [Pi.sub_apply, hsplit]; ring)
  have hmain : ∫ y, inner ℝ (profileResidual α a U y) (niceField m y) =
      (∫ y, inner ℝ (V y) (driftAdjoint α a (niceField m) y)) +
        (∫ y, inner ℝ (V y) (fractionalPowerAt α (niceField m) y)) + trilinear U U (niceField m) := by
    simp_rw [hsplit]
    rw [integral_add iDr iR, integral_add iR1 iG, integral_add iA1 iAd, eD, eA, htri, e0]
    ring
  have hw := hW.2 (niceField m) hφ'
  have c1 : ∫ y, inner ℝ ((velocity U : Space → Space) y) (driftAdjoint α a (niceField m) y) =
      ∫ y, inner ℝ (V y) (driftAdjoint α a (niceField m) y) :=
    integral_congr_ae (by filter_upwards [hvel] with y hy; rw [hy])
  have c2 : ∫ y, inner ℝ ((velocity U : Space → Space) y) (fractionalPowerAt α (niceField m) y) =
      ∫ y, inner ℝ (V y) (fractionalPowerAt α (niceField m) y) :=
    integral_congr_ae (by filter_upwards [hvel] with y hy; rw [hy])
  rw [c1, c2] at hw
  rw [hmain, hw]

end Breakdown.FracCert
