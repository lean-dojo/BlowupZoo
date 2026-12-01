/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
import PDE.Analysis.Complex.Definitions

/-!
# The inner product of `X` on embedded fields is the gradient pairing

The norm of `X` on an embedded field is `‖∇f‖_{L²}`, and by polarization the inner product of two
embedded fields is `∫ ∇f : ∇g`. The main result is `Breakdown.Freq.pairingEmbed`: if `EmbedNorm` and
`EmbedLinear` hold, then `⟨embedX f, embedX g⟩ = gradientPairing f g` for all decay fields `f`, `g`.
`NavierStokes.Unforced.FreqTr.Realization` passes it to `Breakdown.Freq.weakInX`, and seven other
modules use it, among them `NavierStokes.Unforced.Cert.SupBoundHalfSsp`.

## Motivation

The norm of `X` on an embedded field is `‖∇f‖_{L²}`. The weak form of the equations needs the
inner product, not only the norm: is `⟨embedX f, embedX g⟩ = ∫ ∇f : ∇g`? The module proves it.
It serves the realization of the equations on the Fourier side (step 1 of the chain;
question `unforced`). Every headline chain reaches it.

## The idea

This is polarization. Sums and differences of decay fields are decay fields, the embedding is
additive on them, and the norm identity holds for `f + g` and `f - g`. The parallelogram
identity in `X` and the pointwise identity `|a + b|² - |a - b|² = 4 a · b` for the partial
derivatives give the claim. The integrals exist because `|∇f|²` is integrable for a decay
field.

## Main results

* **all** `Breakdown.Freq.pairingEmbed`: if `EmbedNorm` and `EmbedLinear` hold, then for all
  decay fields `f`, `g`, `⟨embedX f, embedX g⟩ = gradientPairing f g` (`PairingEmbed`).
* **all** `Breakdown.Freq.Internal.PairingEmbed.integrable_sq_fderiv`,
  `Breakdown.Freq.Internal.PairingEmbed.integrable_sum_sq_fderiv`: for a decay field,
  `‖∂ᵢf‖²` and `∑ᵢ ‖∂ᵢf‖²` are integrable.

## Relations

`NavierStokes.Unforced.FreqTr.EmbedNorm` proves the two hypotheses.
`NavierStokes.Unforced.FreqTr.Realization` passes the theorem to `Breakdown.Freq.weakInX`. It
is used in eight modules, among them `NavierStokes.Unforced.Cert.SupBoundHalfSsp`,
`NavierStokes.Unforced.CertTorus.BilinTestKernel`, `NavierStokes.Unforced.Frac.RWeakInX` and
`NavierStokes.Unforced.FracCert.MildAnnihilator`.

The module uses the shared lemmas `Breakdown.decay_add` and `Breakdown.decay_sub` of
`NavierStokes.Unforced.Base.Realization`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.PairingEmbed

theorem integrable_sq_fderiv {f : Space → Space} (hf : IsDecayField f) (i : Fin 3) :
    Integrable (fun y => ‖fderiv ℝ f y (unitVector i)‖ ^ 2) := by
  obtain ⟨hfc, -, C, hC⟩ := hf
  have hcont : Continuous (fun y => ‖fderiv ℝ f y (unitVector i)‖ ^ 2) :=
    ((hfc.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
  have hint : Integrable (fun y : Space => (1 + ‖y‖) ^ (-(4 : ℝ))) := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  refine (hint.const_mul (C ^ 2)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hpos : 0 < 1 + ‖y‖ := by positivity
  have hu : ‖unitVector i‖ = 1 := by simp [unitVector]
  have h1 : ‖fderiv ℝ f y (unitVector i)‖ ≤ C / (1 + ‖y‖) ^ 2 := by
    calc ‖fderiv ℝ f y (unitVector i)‖ ≤ ‖fderiv ℝ f y‖ * ‖unitVector i‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f y‖ := by rw [hu, mul_one]
      _ ≤ C / (1 + ‖y‖) ^ 2 := (hC y).2
  have h0 : 0 ≤ ‖fderiv ℝ f y (unitVector i)‖ := norm_nonneg _
  have hrp : (1 + ‖y‖) ^ (-(4 : ℝ)) = (((1 + ‖y‖) ^ 2) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hpos.le, ← pow_mul]
    norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hrp]
  calc ‖fderiv ℝ f y (unitVector i)‖ ^ 2 ≤ (C / (1 + ‖y‖) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = C ^ 2 * (((1 + ‖y‖) ^ 2) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]

theorem integrable_sum_sq_fderiv {f : Space → Space} (hf : IsDecayField f) :
    Integrable (fun y => ∑ i : Fin 3, ‖fderiv ℝ f y (unitVector i)‖ ^ 2) :=
  integrable_finsetSum _ fun i _ => integrable_sq_fderiv hf i

end Internal.PairingEmbed

open Internal.PairingEmbed in
/-- If `EmbedNorm` and `EmbedLinear` hold, then for all decay fields `f`, `g`,
`⟨embedX f, embedX g⟩ = gradientPairing f g` (`PairingEmbed`). `EmbedNorm` says that
`‖embedX f‖² = ∫ |∇f|²` for a decay field `f`, and `EmbedLinear` that `embedX` respects sums,
differences and real multiples of decay fields. -/
theorem pairingEmbed (h1 : EmbedNorm) (h2 : EmbedLinear) :
    PairingEmbed := by
  intro f g hf hg
  have hfD : Differentiable ℝ f := hf.1.differentiable (by simp)
  have hgD : Differentiable ℝ g := hg.1.differentiable (by simp)
  have hadd := decay_add hf hg
  have hsub := decay_sub hf hg
  have hpol : inner ℝ (embedX f) (embedX g) =
      (‖embedX (f + g)‖ ^ 2 - ‖embedX (f - g)‖ ^ 2) / 4 := by
    rw [h2.1 f g hf hg, h2.2.1 f g hf hg, norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [hpol, h1 _ hadd, h1 _ hsub, ← integral_sub (integrable_sum_sq_fderiv hadd)
    (integrable_sum_sq_fderiv hsub), ← integral_div]
  unfold gradientPairing
  congr 1
  funext y
  rw [fderiv_add (hfD y) (hgD y), fderiv_sub (hfD y) (hgD y), ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_apply, sub_apply]
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

end Breakdown.Freq
