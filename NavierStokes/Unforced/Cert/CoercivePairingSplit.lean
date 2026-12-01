/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveTestDensity
public import NavierStokes.Unforced.Cert.CoerciveModeL2
import PDE.Analysis.Scalar.ElementaryBounds

/-!
# Tools for the pairing with the multiplier field: square fields, solenoidal parts, curls

The coercive estimate bounds from below the pairing `⟨F, M⟩ = ∫₀¹∫ F·M` of the right side with the
multiplier field, for fields that are square integrable over a period. Under `SolenoidalModeHolds`,
`Breakdown.Coercive.PairingSplitInternal.pairing_eq_solenoidal` replaces `F` by its divergence free
part `Q`: if `M` is its own solenoidal part, then `⟨F, M⟩ = ⟨Q, M⟩`.
`NavierStokes.Unforced.Cert.CoerciveSmoothPiecePairingSplit` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplit` use it, with the algebra and the
continuity of the pairing that are proved here.

## Motivation

The coercive estimate bounds from below the pairing `⟨F, M⟩` of the right side with the
multiplier field. To split this pairing into an energy part, an `eps` part and a `mu` part one
needs the algebra and the continuity of the pairing on square integrable fields, the
replacement of `F` by its divergence-free part, and a formula for the curl of a mode. This
module provides these tools. It serves the coercive estimate of a certificate
(question `unforced`); the coercive and cell chains reach it.

## The idea

The pairing is `⟨F, M⟩ = ∫₀¹∫ F·M` (`periodPairing`), an integral for Lebesgue measure on
`[0, 1] × ℝ³` (`periodMeasure`). For square fields, that is measurable fields of period one
with `∫₀¹∫ |F|² < ∞`, the integrand is integrable, the pairing is bilinear and symmetric, and
`‖X + Y‖² = ‖X‖² + 2⟨X, Y⟩ + ‖Y‖²`. If `ψ_n → Q` in `L²` over one period then
`⟨X, ψ_n⟩ → ⟨X, Q⟩`. A field `Q` is the solenoidal part of `F` if it is a square field, is
orthogonal to the gradients of periodic test potentials, and pairs with divergence-free
periodic test fields as `F` does. A multiplier field is its own solenoidal part. If `Q` is the
solenoidal part of `F` and `M` is its own solenoidal part, then `⟨F, M⟩ = ⟨Q, M⟩`: the
proposition `SolenoidalModeHolds` gives `‖2Q - F‖ = ‖F‖`, and the same for `F + M` with
solenoidal part `Q + M`; the difference of the two expanded squares is the claim. Finally the
curl commutes with rotations about the axis, so for a continuously differentiable field the
curl formed from the mode of the gradient is the mode of the curl.

## Main results

* **definition** `Breakdown.Coercive.PairingSplitInternal.periodMeasure`: Lebesgue measure on
  `[0, 1] × ℝ³`. For square fields the pairing and the squared norm are integrals for it
  (`Breakdown.Coercive.PairingSplitInternal.pairing_eq`,
  `Breakdown.Coercive.PairingSplitInternal.normSq_eq`).
* **general lemma** `Breakdown.Coercive.PairingSplitInternal.square_lin`,
  `Breakdown.Coercive.PairingSplitInternal.pairing_lin_left`,
  `Breakdown.Coercive.PairingSplitInternal.pairing_comm`,
  `Breakdown.Coercive.PairingSplitInternal.normSq_add`: linear combinations of square fields
  are square fields; the pairing is linear in the first field and symmetric; the square of the
  norm of a sum.
* **general lemma** `Breakdown.Coercive.PairingSplitInternal.pairing_tendsto`: for square fields, if
  `∫₀¹∫ |ψ_n - Q|² → 0` then `⟨X, ψ_n⟩ → ⟨X, Q⟩`.
* **all** `Breakdown.Coercive.PairingSplitInternal.pairing_eq_solenoidal`: under
  `SolenoidalModeHolds`, if `F` is a square field, `Q` is the solenoidal part of `F` and `M` is
  the solenoidal part of itself, then `⟨F, M⟩ = ⟨Q, M⟩`.
* **all** `Breakdown.Coercive.PairingSplitInternal.solenoidal_self_of_multiplier`,
  `Breakdown.Coercive.PairingSplitInternal.square_of_solenoidal`,
  `Breakdown.Coercive.PairingSplitInternal.solenoidal_add`: a multiplier field for mode weights
  is its own solenoidal part; a solenoidal part is a square field; solenoidal parts add.
* **general lemma** `Breakdown.Coercive.PairingSplitInternal.gradient_square`,
  `Breakdown.Coercive.PairingSplitInternal.testField_square`,
  `Breakdown.Coercive.PairingSplitInternal.curl_square`: the gradient of a periodic test
  potential, a periodic test field, and the curl of a continuously differentiable periodic
  field that vanishes for large `|y|` are square fields.
* **general lemma** `Breakdown.Coercive.PairingSplitInternal.curlOfGrad_modeGrad`: for a
  continuously differentiable `X`, `curlOfGrad (modeGrad ι ∇X)` is the mode `ι` of the field
  `curl X`.
* **definition** `Breakdown.Coercive.PairingSplitInternal.modeSum`,
  `Breakdown.Coercive.PairingSplitInternal.epsTerm`,
  `Breakdown.Coercive.PairingSplitInternal.muTerm`: the sum over the modes in the definition of
  a multiplier field, and its two terms for one mode.

There are about twenty further lemmas on derivatives of components, continuity and
integrability.

* **general lemma** `Breakdown.Coercive.PairingSplitInternal.period_ac`, in the last section of the
  file: basic facts that several modules use. Each has its own docstring.

## Relations

The module uses the square fields of `NavierStokes.Unforced.Cert.CoerciveModeL2`, the
proposition `Breakdown.Coercive.SolenoidalModeHolds` and the predicate
`Breakdown.Coercive.IsSolenoidalPartOf` of `NavierStokes.Unforced.Cert.CoerciveNodes`. Fifteen
modules import it. The identity for solenoidal parts, the limit of the pairing and the formula
for the curl are used in `NavierStokes.Unforced.Cert.CoerciveSmoothPairingSplit`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPiecePairingSplit` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplit`. The cell layer uses them in
`NavierStokes.Unforced.CertCell.ActuatorPairingGradient` and
`NavierStokes.Unforced.CertCell.ActuatorPairingDensity`. `periodMeasure` is used in 14 other
modules. That the gradient in `y` of a field that is `C^m` in `(σ, y)` is `C^n` in `(σ, y)` for
`n + 1 ≤ m` is `Breakdown.contDiff_fderiv_slice` of `NavierStokes.Unforced.Space.Calculus`.

The module uses the shared lemmas `PDE.Analysis.tendsto_tsum_of_tsum_abs_sub_le` of
`PDE.Analysis.Topology.Series`.

## What stays open

The identity for solenoidal parts takes `SolenoidalModeHolds` as a hypothesis, which another
module proves. The other lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace PairingSplitInternal

open ModeL2Internal (IsSquareField weightedModeTerm weightedMode_bound)

/-- Lebesgue measure on `[0, 1] × ℝ³`. For square fields the pairing and the squared norm are
integrals for it (`Breakdown.Coercive.PairingSplitInternal.pairing_eq`,
`Breakdown.Coercive.PairingSplitInternal.normSq_eq`). -/
def periodMeasure : Measure (ℝ × Space) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume

theorem periodMeasure_eq :
    periodMeasure = (volume : Measure (ℝ × Space)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  rw [periodMeasure, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem aesm_period {F : ℝ → Space → Space}
    (hF : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) :
    AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) periodMeasure := by
  rw [periodMeasure_eq]; exact hF.restrict

theorem lintegral_period (u : ℝ × Space → Space) (hu : AEStronglyMeasurable u periodMeasure) :
    ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖u (σ, y)‖ ^ 2)
      = ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂periodMeasure := by
  rw [periodMeasure]
  exact (lintegral_prod (fun z => ENNReal.ofReal (‖u z‖ ^ 2))
    ((hu.norm.aemeasurable.pow_const 2).ennreal_ofReal)).symm

theorem sq_integrable {F : ℝ → Space → Space} (hF : IsSquareField F) :
    Integrable (fun z : ℝ × Space => ‖F z.1 z.2‖ ^ 2) periodMeasure := by
  have hμ := aesm_period hF.1
  have hfin : ∫⁻ z, ENNReal.ofReal (‖F z.1 z.2‖ ^ 2) ∂periodMeasure < ⊤ := by
    rw [← lintegral_period (fun z => F z.1 z.2) hμ]; exact hF.2.2
  refine (integrable_toReal_of_lintegral_ne_top (hμ.norm.pow 2).aemeasurable.ennreal_ofReal
    hfin.ne).congr ?_
  exact ae_of_all _ (fun z => ENNReal.toReal_ofReal (sq_nonneg _))

theorem inner_integrable {F G : ℝ → Space → Space} (hF : IsSquareField F) (hG : IsSquareField G) :
    Integrable (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (G z.1 z.2)) periodMeasure := by
  have hFμ := aesm_period hF.1
  have hGμ := aesm_period hG.1
  refine Integrable.mono' (((sq_integrable hF).add (sq_integrable hG)).div_const 2)
    (hFμ.inner hGμ) (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖F z.1 z.2‖ - ‖G z.1 z.2‖)]

theorem pairing_eq {F G : ℝ → Space → Space} (hF : IsSquareField F) (hG : IsSquareField G) :
    periodPairing F G = ∫ z, inner ℝ (F z.1 z.2) (G z.1 z.2) ∂periodMeasure := by
  rw [periodMeasure, integral_prod _ (inner_integrable hF hG)]
  rfl

theorem normSq_eq {F : ℝ → Space → Space} (hF : IsSquareField F) :
    periodNorm F ^ 2 = ∫ z, ‖F z.1 z.2‖ ^ 2 ∂periodMeasure := by
  have hμ := aesm_period hF.1
  rw [periodNorm, Real.sq_sqrt ENNReal.toReal_nonneg,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _) (hμ.norm.pow 2),
    ← lintegral_period (fun z => F z.1 z.2) hμ]
  rfl

theorem square_lin {F G : ℝ → Space → Space} (hF : IsSquareField F) (hG : IsSquareField G) (a c : ℝ) :
    IsSquareField (fun σ y => a • F σ y + c • G σ y) := by
  have hFμ := aesm_period hF.1
  have hGμ := aesm_period hG.1
  have hm : AEStronglyMeasurable (fun z : ℝ × Space => a • F z.1 z.2 + c • G z.1 z.2) volume :=
    (hF.1.const_smul a).add (hG.1.const_smul c)
  refine ⟨hm, fun σ y => by simp only [hF.2.1 σ y, hG.2.1 σ y], ?_⟩
  have hmμ := aesm_period (F := fun σ y => a • F σ y + c • G σ y) hm
  have hint : Integrable (fun z : ℝ × Space => ‖a • F z.1 z.2 + c • G z.1 z.2‖ ^ 2) periodMeasure := by
    refine Integrable.mono' ((((sq_integrable hF).const_mul (2 * a ^ 2)).add
      ((sq_integrable hG).const_mul (2 * c ^ 2)))) (hmμ.norm.pow 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := norm_add_le (a • F z.1 z.2) (c • G z.1 z.2)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 : 0 ≤ ‖a • F z.1 z.2 + c • G z.1 z.2‖ := norm_nonneg _
    have h3 : 0 ≤ |a| * ‖F z.1 z.2‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    have h4 : 0 ≤ |c| * ‖G z.1 z.2‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    have h5 : ‖a • F z.1 z.2 + c • G z.1 z.2‖ ^ 2 ≤ (|a| * ‖F z.1 z.2‖ + |c| * ‖G z.1 z.2‖) ^ 2 :=
      pow_le_pow_left₀ h2 h1 2
    have h6 : (|a| * ‖F z.1 z.2‖ + |c| * ‖G z.1 z.2‖) ^ 2
        ≤ 2 * a ^ 2 * ‖F z.1 z.2‖ ^ 2 + 2 * c ^ 2 * ‖G z.1 z.2‖ ^ 2 := by
      have ha : |a| ^ 2 = a ^ 2 := sq_abs a
      have hc : |c| ^ 2 = c ^ 2 := sq_abs c
      nlinarith [sq_nonneg (|a| * ‖F z.1 z.2‖ - |c| * ‖G z.1 z.2‖)]
    exact h5.trans h6
  show ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖a • F σ y + c • G σ y‖ ^ 2) < ⊤
  rw [lintegral_period (fun z => a • F z.1 z.2 + c • G z.1 z.2) hmμ]
  exact hint.lintegral_lt_top

theorem square_add {F G : ℝ → Space → Space} (hF : IsSquareField F) (hG : IsSquareField G) :
    IsSquareField (fun σ y => F σ y + G σ y) := by
  have h := square_lin hF hG 1 1
  simpa only [one_smul] using h

theorem pairing_add_left {X Y Z : ℝ → Space → Space} (hX : IsSquareField X) (hY : IsSquareField Y)
    (hZ : IsSquareField Z) :
    periodPairing (fun σ y => X σ y + Y σ y) Z = periodPairing X Z + periodPairing Y Z := by
  rw [pairing_eq (square_add hX hY) hZ, pairing_eq hX hZ, pairing_eq hY hZ,
    ← integral_add (inner_integrable hX hZ) (inner_integrable hY hZ)]
  congr 1
  funext z
  exact inner_add_left _ _ _

theorem pairing_lin_left {X Y Z : ℝ → Space → Space} (hX : IsSquareField X) (hY : IsSquareField Y)
    (hZ : IsSquareField Z) (a c : ℝ) :
    periodPairing (fun σ y => a • X σ y + c • Y σ y) Z = a * periodPairing X Z + c * periodPairing Y Z := by
  rw [pairing_eq (square_lin hX hY a c) hZ, pairing_eq hX hZ, pairing_eq hY hZ,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((inner_integrable hX hZ).const_mul a) ((inner_integrable hY hZ).const_mul c)]
  congr 1
  funext z
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem normSq_add {X Y : ℝ → Space → Space} (hX : IsSquareField X) (hY : IsSquareField Y) :
    periodNorm (fun σ y => X σ y + Y σ y) ^ 2
      = periodNorm X ^ 2 + 2 * periodPairing X Y + periodNorm Y ^ 2 := by
  rw [normSq_eq (square_add hX hY), normSq_eq hX, normSq_eq hY, pairing_eq hX hY]
  have e : (fun z : ℝ × Space => ‖X z.1 z.2 + Y z.1 z.2‖ ^ 2) = fun z =>
      (‖X z.1 z.2‖ ^ 2 + 2 * inner ℝ (X z.1 z.2) (Y z.1 z.2)) + ‖Y z.1 z.2‖ ^ 2 := by
    funext z; exact norm_add_sq_real _ _
  have i1 : Integrable (fun z : ℝ × Space => ‖X z.1 z.2‖ ^ 2 + 2 * inner ℝ (X z.1 z.2) (Y z.1 z.2))
      periodMeasure := (sq_integrable hX).add ((inner_integrable hX hY).const_mul 2)
  have i2 : Integrable (fun z : ℝ × Space => 2 * inner ℝ (X z.1 z.2) (Y z.1 z.2)) periodMeasure :=
    (inner_integrable hX hY).const_mul 2
  rw [e, integral_add i1 (sq_integrable hY), integral_add (sq_integrable hX) i2, integral_const_mul]

theorem periodNorm_congr {X Y : ℝ → Space → Space}
    (hX : AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) volume)
    (hY : AEStronglyMeasurable (fun z : ℝ × Space => Y z.1 z.2) volume)
    (h : ∀ᵐ z : ℝ × Space, X z.1 z.2 = Y z.1 z.2) : periodNorm X = periodNorm Y := by
  have hXμ := aesm_period hX
  have hYμ := aesm_period hY
  have h' : ∀ᵐ z ∂periodMeasure, X z.1 z.2 = Y z.1 z.2 := by
    rw [periodMeasure_eq]; exact ae_restrict_of_ae h
  unfold periodNorm periodLIntegral
  rw [lintegral_period (fun z => X z.1 z.2) hXμ, lintegral_period (fun z => Y z.1 z.2) hYμ]
  have hl : ∫⁻ z, ENNReal.ofReal (‖X z.1 z.2‖ ^ 2) ∂periodMeasure
      = ∫⁻ z, ENNReal.ofReal (‖Y z.1 z.2‖ ^ 2) ∂periodMeasure :=
    lintegral_congr_ae (h'.mono fun z hz => by simp only [hz])
  rw [hl]

theorem square_of_solenoidal {F Q : ℝ → Space → Space} (h : IsSolenoidalPartOf F Q) : IsSquareField Q :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem pairing_test_integrable_split {X Y : ℝ → Space → Space} {Z : ℝ → Space → Space}
    (hX : IsSquareField X) (hY : IsSquareField Y) (hZ : IsSquareField Z) :
    ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (X σ y + Y σ y) (Z σ y)
      = (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (X σ y) (Z σ y))
        + ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (Y σ y) (Z σ y) :=
  pairing_add_left hX hY hZ

theorem gradient_square {q : ℝ → Space → ℝ} (hq : IsPeriodicTestPotential q) :
    IsSquareField (fun σ y => gradientAt (q σ) y) := by
  obtain ⟨hq, hqp, R, hR⟩ := hq
  have d1 : ContDiff ℝ 0 (fun z : ℝ × Space => fderiv ℝ (q z.1) z.2) :=
    contDiff_fderiv_slice (V := q) (hq.of_le (by norm_cast)) (by norm_num)
  refine Breakdown.Coercive.ModeL2Internal.isSquareField_of_continuous ?_ ?_ ⟨R, fun σ y hy => ?_⟩
  · unfold gradientAt
    exact continuous_finsetSum _ fun i _ =>
      (d1.continuous.clm_apply continuous_const).smul continuous_const
  · intro σ y
    have e : q (σ + 1) = q σ := funext fun x => hqp σ x
    simp only [e]
  · unfold gradientAt
    rw [fderiv_eq_zero_far (hR σ) hy]
    simp

theorem testField_square {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ) : IsSquareField ψ :=
  Breakdown.Coercive.ModeL2Internal.isSquareField_of_continuous hψ.1.continuous hψ.2.1 hψ.2.2.1

theorem solenoidal_add {F G Q R : ℝ → Space → Space} (hF : IsSquareField F) (hG : IsSquareField G)
    (h1 : IsSolenoidalPartOf F Q) (h2 : IsSolenoidalPartOf G R) :
    IsSolenoidalPartOf (fun σ y => F σ y + G σ y) (fun σ y => Q σ y + R σ y) := by
  have hQ := square_of_solenoidal h1
  have hR := square_of_solenoidal h2
  have hQR := square_add hQ hR
  refine ⟨hQR.1, hQR.2.1, hQR.2.2, fun q hq => ?_, fun ψ hψ => ?_⟩
  · have hg := gradient_square hq
    rw [pairing_test_integrable_split hQ hR hg, h1.2.2.2.1 q hq, h2.2.2.2.1 q hq, add_zero]
  · have ht := testField_square hψ
    rw [pairing_test_integrable_split hQ hR ht, pairing_test_integrable_split hF hG ht,
      h1.2.2.2.2 ψ hψ, h2.2.2.2.2 ψ hψ]

/-- If `SolenoidalModeHolds` holds, `F` is a square field, `Q` is the solenoidal part of `F` and `M`
is its own solenoidal part, then `⟨F, M⟩ = ⟨Q, M⟩`. Here `⟨F, M⟩ = periodPairing F M = ∫₀¹∫ F·M`.
`SolenoidalModeHolds` gives every square field `F` a solenoidal part `Q` with `‖Q‖ ≤ ‖F‖` and
`‖2Q - F‖ = ‖F‖`, unique almost everywhere. -/
theorem pairing_eq_solenoidal (hSolMode : SolenoidalModeHolds) {F Q M : ℝ → Space → Space} (hF : IsSquareField F)
    (hQ : IsSolenoidalPartOf F Q) (hM : IsSolenoidalPartOf M M) : periodPairing F M = periodPairing Q M := by
  have hQs := square_of_solenoidal hQ
  have hMs := square_of_solenoidal hM
  obtain ⟨Q₀, hQ₀, -, hiso₀, huniq₀, -⟩ := hSolMode F hF.1 hF.2.1 hF.2.2
  have e0 := huniq₀ Q hQ
  have hX := square_lin hQs hF 2 (-1)
  have hX₀ := square_lin (square_of_solenoidal hQ₀) hF 2 (-1)
  have hiso : periodNorm (fun σ y => (2 : ℝ) • Q σ y + (-1 : ℝ) • F σ y) = periodNorm F := by
    rw [← hiso₀]
    refine periodNorm_congr hX.1 ?_ ?_
    · exact ((square_of_solenoidal hQ₀).1.const_smul (2 : ℝ)).sub hF.1
    · filter_upwards [e0] with z hz
      rw [hz, neg_one_smul, ← sub_eq_add_neg]
  have hFM := square_add hF hMs
  obtain ⟨Q₁, hQ₁, -, hiso₁, huniq₁, -⟩ := hSolMode _ hFM.1 hFM.2.1 hFM.2.2
  have e1 := huniq₁ _ (solenoidal_add hF hMs hQ hM)
  have hXM := square_add hX hMs
  have hiso' : periodNorm (fun σ y => ((2 : ℝ) • Q σ y + (-1 : ℝ) • F σ y) + M σ y)
      = periodNorm (fun σ y => F σ y + M σ y) := by
    rw [← hiso₁]
    refine periodNorm_congr hXM.1 ?_ ?_
    · exact ((square_of_solenoidal hQ₁).1.const_smul (2 : ℝ)).sub hFM.1
    · filter_upwards [e1] with z hz
      rw [← hz]
      module
  have p1 := normSq_add hX hMs
  have p2 := normSq_add hF hMs
  have p3 := pairing_lin_left hQs hF hMs 2 (-1)
  rw [hiso', hiso] at p1
  linarith

theorem solenoidal_self_of_multiplier {C : Type} (m : ModeWeights C) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {M : ℝ → Space → Space} (hM : m.IsMultiplierField v G H M) : IsSolenoidalPartOf M M :=
  ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, fun _ _ => rfl⟩

theorem pairing_comm {X Y : ℝ → Space → Space} (hX : IsSquareField X) (hY : IsSquareField Y) :
    periodPairing X Y = periodPairing Y X := by
  rw [pairing_eq hX hY, pairing_eq hY hX]
  congr 1
  funext z
  exact real_inner_comm _ _

/-- For square fields, if `∫₀¹∫ |ψ_n - Q|² → 0` then `⟨X, ψ_n⟩ → ⟨X, Q⟩`. -/
theorem pairing_tendsto {X Q : ℝ → Space → Space} {ψ : ℕ → ℝ → Space → Space} (hX : IsSquareField X)
    (hQ : IsSquareField Q) (hψ : ∀ n, IsSquareField (ψ n))
    (h : Filter.Tendsto (fun n => periodLIntegral (fun σ y => ‖ψ n σ y - Q σ y‖ ^ 2))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => periodPairing X (ψ n)) Filter.atTop (nhds (periodPairing X Q)) := by
  have hd : ∀ n, ‖periodPairing X (ψ n) - periodPairing X Q‖
      ≤ periodNorm X * Real.sqrt (periodLIntegral (fun σ y => ‖ψ n σ y - Q σ y‖ ^ 2)).toReal := by
    intro n
    have hs := square_lin (hψ n) hQ 1 (-1)
    have e := pairing_lin_left (hψ n) hQ hX 1 (-1)
    have hb := periodPairing_abs_le hs.1 hX.1 hs.2.2 hX.2.2
    have en : periodNorm (fun σ y => (1 : ℝ) • ψ n σ y + (-1 : ℝ) • Q σ y)
        = Real.sqrt (periodLIntegral (fun σ y => ‖ψ n σ y - Q σ y‖ ^ 2)).toReal := by
      unfold periodNorm
      congr 4
      funext σ y
      simp only [one_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [Real.norm_eq_abs, pairing_comm hX (hψ n), pairing_comm hX hQ]
    have e' : periodPairing (ψ n) X - periodPairing Q X
        = periodPairing (fun σ y => (1 : ℝ) • ψ n σ y + (-1 : ℝ) • Q σ y) X := by
      rw [e]; ring
    rw [e', ← en, mul_comm]
    exact hb
  have hs0 : Filter.Tendsto
      (fun n => Real.sqrt (periodLIntegral (fun σ y => ‖ψ n σ y - Q σ y‖ ^ 2)).toReal)
      Filter.atTop (nhds 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    have hq := (Real.continuous_sqrt.tendsto _).comp ht
    simpa only [Function.comp_def, ENNReal.toReal_zero, Real.sqrt_zero] using hq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) hd ?_
  simpa using (tendsto_const_nhds (x := periodNorm X)).mul hs0

def modeSum {C : Type} (m : ModeWeights C) (v ψ : ℝ → Space → Space) : ℝ :=
  ∑' ι : ℤ × ℤ, ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
    ((Complex.I * (m.epsW (m.classOf ι) y : ℂ)
        * cdot (curlOfGrad (modeGrad ι (gradField v) σ y)) (curlOfGrad (modeGrad ι (gradField ψ) σ y))).re
      + (Complex.I * (m.muW (m.classOf ι) y : ℂ) * cdot (modeVel ι v σ y) (modeVel ι ψ σ y)).re)

theorem fderiv_apply_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : Space → (Space →L[ℝ] F)} {x : Space} (hc : DifferentiableAt ℝ c x) (a w : Space) :
    fderiv ℝ (fun y => c y a) x w = fderiv ℝ c x w a := by
  rw [fderiv_clm_apply hc (differentiableAt_const a)]
  simp

theorem differentiableAt_component {h : Space → Space} {x : Space} (hh : DifferentiableAt ℝ h x)
    (i : Fin 3) : DifferentiableAt ℝ (fun y => h y i) x :=
  ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x hh.hasFDerivAt).differentiableAt

theorem trace_deriv_zero {g : Space → (Space →L[ℝ] Space)} (hg : Differentiable ℝ g)
    (h0 : ∀ y, ∑ i : Fin 3, (g y (unitVector i)) i = 0) (x w : Space) :
    ∑ i : Fin 3, (fderiv ℝ g x w (unitVector i)) i = 0 := by
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => g y (unitVector i)) x :=
    fun i => (hg x).clm_apply (differentiableAt_const _)
  have hdi : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      DifferentiableAt ℝ (fun y => (g y (unitVector i)) i) x :=
    fun i _ => differentiableAt_component (hd i) i
  have key : fderiv ℝ (fun y => ∑ i : Fin 3, (g y (unitVector i)) i) x w
      = ∑ i : Fin 3, (fderiv ℝ g x w (unitVector i)) i := by
    rw [fderiv_fun_sum hdi, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PDE.Analysis.fderiv_coordinate (hd i) i w, fderiv_apply_const (hg x) (unitVector i) w]
  have hφ : (fun y => ∑ i : Fin 3, (g y (unitVector i)) i) = fun _ => (0 : ℝ) := funext h0
  rw [hφ] at key
  simp only [fderiv_const_apply, zero_apply] at key
  exact key.symm

def epsTerm {C : Type} (m : ModeWeights C) (v X : ℝ → Space → Space) (ι : ℤ × ℤ) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
    (Complex.I * (m.epsW (m.classOf ι) y : ℂ)
      * cdot (curlOfGrad (modeGrad ι (gradField v) σ y)) (curlOfGrad (modeGrad ι (gradField X) σ y))).re

def muTerm {C : Type} (m : ModeWeights C) (v X : ℝ → Space → Space) (ι : ℤ × ℤ) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
    (Complex.I * (m.muW (m.classOf ι) y : ℂ) * cdot (modeVel ι v σ y) (modeVel ι X σ y)).re

theorem modeAverage_sum {β γ : Type*} (s : Finset γ) (ι : ℤ × ℤ) (f : ℝ → ℝ → β → ℝ) (c : γ → ℝ)
    (bs : γ → β) (hf : ∀ k ∈ s, Continuous (fun p : ℝ × ℝ => f p.1 p.2 (bs k)))
    {β' : Type*} (F : ℝ → ℝ → β' → ℝ) (b' : β') (hF : ∀ τ φ, F τ φ b' = ∑ k ∈ s, c k * f τ φ (bs k)) :
    ∑ k ∈ s, (c k : ℂ) * modeAverage ι f (bs k) = modeAverage ι F b' := by
  have hE : Continuous (fun p : ℝ × ℝ =>
      Complex.exp (-(((2 * Real.pi * ι.1 * p.1 + ι.2 * p.2 : ℝ) : ℂ) * Complex.I))) := by fun_prop
  have hc : ∀ k ∈ s, Continuous (fun p : ℝ × ℝ =>
      (c k : ℂ) * (Complex.exp (-(((2 * Real.pi * ι.1 * p.1 + ι.2 * p.2 : ℝ) : ℂ) * Complex.I))
        * ((f p.1 p.2 (bs k) : ℝ) : ℂ))) := fun k hk =>
    continuous_const.mul (hE.mul (Complex.continuous_ofReal.comp (hf k hk)))
  unfold modeAverage
  have e1 : ∀ τ φ, Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((F τ φ b' : ℝ) : ℂ)
      = ∑ k ∈ s, (c k : ℂ) * (Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I))
        * ((f τ φ (bs k) : ℝ) : ℂ)) := by
    intro τ φ
    rw [hF, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  simp only [e1]
  have e2 : ∀ τ, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ s, (c k : ℂ) *
      (Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((f τ φ (bs k) : ℝ) : ℂ))
      = ∑ k ∈ s, (c k : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((f τ φ (bs k) : ℝ) : ℂ) := by
    intro τ
    have hi : ∀ k ∈ s, IntervalIntegrable (fun φ => (c k : ℂ) *
        (Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((f τ φ (bs k) : ℝ) : ℂ)))
        volume 0 (2 * Real.pi) := fun k hk =>
      ((hc k hk).comp (Continuous.prodMk_right τ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hi]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact intervalIntegral.integral_const_mul _ _
  simp only [e2]
  rw [intervalIntegral.integral_finsetSum fun k hk => ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  · refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun τ φ => Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I))
        * ((f τ φ (bs k) : ℝ) : ℂ))
      (hE.mul (Complex.continuous_ofReal.comp (hf k hk))) _ _

/-- For a continuously differentiable `X`, `curlOfGrad (modeGrad ι ∇X)` is the mode `ι` of the field
`curl X`. -/
theorem curlOfGrad_modeGrad {X : ℝ → Space → Space} (hX : ContDiff ℝ 1 (fun z : ℝ × Space => X z.1 z.2))
    (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    curlOfGrad (modeGrad ι (gradField X) σ y)
      = modeVel ι (fun s x => curlVec (fderiv ℝ (X s) x)) σ y := by
  have d1 : ContDiff ℝ 0 (fun z : ℝ × Space => fderiv ℝ (X z.1) z.2) :=
    contDiff_fderiv_slice (V := X) hX (by norm_num)
  have hg : ∀ p : Fin 3 × Fin 3, Continuous (fun q : ℝ × ℝ =>
      axialRot (-q.2) (fderiv ℝ (X (σ + q.1)) (axialRot q.2 y) (axialRot q.2 (unitVector p.1))) p.2) := by
    intro p
    have hr1 : Continuous (fun q : ℝ × ℝ => axialRot q.2 y) :=
      continuous_axialRot_of continuous_snd continuous_const
    have hr2 : Continuous (fun q : ℝ × ℝ => axialRot q.2 (unitVector p.1)) :=
      continuous_axialRot_of continuous_snd continuous_const
    have h1 : Continuous (fun q : ℝ × ℝ => fderiv ℝ (X (σ + q.1)) (axialRot q.2 y)) :=
      d1.continuous.comp ((continuous_const.add continuous_fst).prodMk hr1)
    have h2 : Continuous (fun q : ℝ × ℝ =>
        fderiv ℝ (X (σ + q.1)) (axialRot q.2 y) (axialRot q.2 (unitVector p.1))) := h1.clm_apply hr2
    have h3 : Continuous (fun q : ℝ × ℝ =>
        axialRot (-q.2) (fderiv ℝ (X (σ + q.1)) (axialRot q.2 y) (axialRot q.2 (unitVector p.1)))) :=
      continuous_axialRot_of continuous_snd.neg h2
    exact (EuclideanSpace.proj p.2 : Space →L[ℝ] ℝ).continuous.comp h3
  funext i
  have hF : ∀ τ φ, axialRot (-φ) (curlVec (fderiv ℝ (X (σ + τ)) (axialRot φ y))) i
      = ∑ k ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), alternatingSymbol i k.1 k.2
        * axialRot (-φ) (fderiv ℝ (X (σ + τ)) (axialRot φ y) (axialRot φ (unitVector k.1))) k.2 := by
    intro τ φ
    rw [← curlVec_conj, ← Fintype.sum_prod_type']
  have key := modeAverage_sum (Finset.univ : Finset (Fin 3 × Fin 3)) ι
    (fun τ φ (ij : Fin 3 × Fin 3) =>
      axialRot (-φ) (fderiv ℝ (X (σ + τ)) (axialRot φ y) (axialRot φ (unitVector ij.2))) ij.1)
    (fun k => alternatingSymbol i k.1 k.2) (fun k => (k.2, k.1)) (fun k _ => hg k)
    (fun τ φ (j : Fin 3) => axialRot (-φ) (curlVec (fderiv ℝ (X (σ + τ)) (axialRot φ y))) j) i hF
  unfold curlOfGrad modeGrad modeVel gradField
  rw [← Fintype.sum_prod_type']
  exact key

theorem curl_square {X : ℝ → Space → Space} (hX : ContDiff ℝ 1 (fun z : ℝ × Space => X z.1 z.2))
    (hXp : IsTimePeriodic X) (hXR : ∃ R, ∀ σ y, R < ‖y‖ → X σ y = 0) :
    IsSquareField (fun σ y => curlVec (fderiv ℝ (X σ) y)) := by
  obtain ⟨R, hR⟩ := hXR
  have d1 : ContDiff ℝ 0 (fun z : ℝ × Space => fderiv ℝ (X z.1) z.2) :=
    contDiff_fderiv_slice (V := X) hX (by norm_num)
  refine Breakdown.Coercive.ModeL2Internal.isSquareField_of_continuous ?_ ?_ ⟨R, fun σ y hy => ?_⟩
  · unfold curlVec
    exact continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun l _ => continuous_const.mul
        ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).continuous.comp
          (d1.continuous.clm_apply continuous_const))).smul continuous_const
  · intro σ y
    have e : X (σ + 1) = X σ := funext fun x => hXp σ x
    simp only [e]
  · rw [fderiv_eq_zero_far (hR σ) hy]
    simp [curlVec]

theorem continuous_apply_modeVel {Z : ℝ → Space → Space} (hZ : Continuous (fun z : ℝ × Space => Z z.1 z.2))
    (ι : ℤ × ℤ) (i : Fin 3) : Continuous (fun z : ℝ × Space => modeVel ι Z z.1 z.2 i) := by
  unfold modeVel modeAverage
  refine continuous_const.mul ?_
  have hg : Continuous (fun p : ((ℝ × Space) × ℝ) × ℝ =>
      Complex.exp (-(((2 * Real.pi * ι.1 * p.1.2 + ι.2 * p.2 : ℝ) : ℂ) * Complex.I))
        * ((axialRot (-p.2) (Z (p.1.1.1 + p.1.2) (axialRot p.2 p.1.1.2)) i : ℝ) : ℂ)) := by
    have hE : Continuous (fun p : ((ℝ × Space) × ℝ) × ℝ =>
        Complex.exp (-(((2 * Real.pi * ι.1 * p.1.2 + ι.2 * p.2 : ℝ) : ℂ) * Complex.I))) := by fun_prop
    have hA : Continuous (fun p : ((ℝ × Space) × ℝ) × ℝ => axialRot p.2 p.1.1.2) :=
      continuous_axialRot_of continuous_snd (continuous_snd.comp (continuous_fst.comp continuous_fst))
    have hZc : Continuous (fun p : ((ℝ × Space) × ℝ) × ℝ => Z (p.1.1.1 + p.1.2) (axialRot p.2 p.1.1.2)) :=
      hZ.comp (((continuous_fst.comp (continuous_fst.comp continuous_fst)).add
        (continuous_snd.comp continuous_fst)).prodMk hA)
    have hB : Continuous (fun p : ((ℝ × Space) × ℝ) × ℝ =>
        axialRot (-p.2) (Z (p.1.1.1 + p.1.2) (axialRot p.2 p.1.1.2))) :=
      continuous_axialRot_of continuous_snd.neg hZc
    exact hE.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp hB))
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (q : (ℝ × Space) × ℝ) (φ : ℝ) =>
      Complex.exp (-(((2 * Real.pi * ι.1 * q.2 + ι.2 * φ : ℝ) : ℂ) * Complex.I))
        * ((axialRot (-φ) (Z (q.1.1 + q.2) (axialRot φ q.1.2)) i : ℝ) : ℂ)) hg 0 (2 * Real.pi)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (z : ℝ × Space) (τ : ℝ) => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I))
        * ((axialRot (-φ) (Z (z.1 + τ) (axialRot φ z.2)) i : ℝ) : ℂ)) h1 0 1

end PairingSplitInternal

end Coercive

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Coercive.PairingSplitInternal

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- The measure `periodMeasure` on `ℝ × ℝ³`, the product of Lebesgue measure restricted to `[0, 1]`
and Lebesgue measure on `ℝ³`, is absolutely continuous with respect to Lebesgue measure on
`ℝ × ℝ³`. It is the restriction of Lebesgue measure to `[0, 1] × ℝ³`. -/
theorem period_ac : periodMeasure ≪ (volume : Measure (ℝ × Space)) := by
  rw [periodMeasure_eq]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

end Breakdown.Coercive.PairingSplitInternal
