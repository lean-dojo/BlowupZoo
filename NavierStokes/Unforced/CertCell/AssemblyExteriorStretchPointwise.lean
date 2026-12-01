/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.FormNegativeFinite
public import NavierStokes.Unforced.CertCell.StretchMeanIntegral
public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsGiven
public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsAlgebra
public import NavierStokes.Unforced.CertCell.PatchModeWeak
import PDE.Analysis.Complex.Numbers
import PDE.Analysis.MeasureTheory.AlmostEverywhere
import PDE.Analysis.MeasureTheory.Integrability

/-!
# Pointwise lemmas for the stretch term outside the mesh

Outside the mesh the charges of a mode must pay for its share of the stretch term, at each point of
the half plane. The charge part of a mode at a point is
`Breakdown.CertCell.Assembly.Internal.ExteriorStretch.gapValue`, a function of the charges and of
the squares `x_o`, `x₁`, `x₀` of its curl, gradient and velocity.
`Breakdown.CertCell.Assembly.Internal.ExteriorStretch.loss_le_gapValue` shows that it is at least
the loss of the mode, for nonnegative charges and squares, a length `ℓ > 0` and `k ≥ √(7/2)`.
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretch` uses these lemmas in the proof of
`Breakdown.CertCell.Assembly.exteriorStretchCharged`.

## Motivation

The proof that the charges of the modes pay for the stretch term outside the mesh compares,
at each point of the half plane, the loss of a mode with its charge part. This module holds
the inequalities between real numbers and the measure theory that this comparison needs. It
serves the cell layer (question `unforced`), in the treatment of the exterior of the mesh.

## The idea

The charge part of a mode at a point is a function `gapValue` of the charges and of three
nonnegative numbers: the squares `x_o`, `x₁`, `x₀` of the curl, the gradient and the velocity
of the mode. It equals
`(s + c_c) x_o + (k g_w ℓ/2 + c_g) x₁ + (k g_w/(2ℓ) + c_v) x₀ + k g₀ √x₁ √x₀`. For
`k ≥ √(7/2)` and nonnegative charges it is at least the loss of the mode
(`loss_le_gapValue`). Since `x_o ≤ 2 x₁`, it is bounded below by `-2 c_b x₁`, and in absolute
value by a constant times `x₁ + x₀`, when the charges are bounded by `c_b`. These bounds make
the sums over the modes converge. The mean stretch at a point is the difference of the
integrals of its positive and negative parts, and an inequality between real sums becomes an
inequality between positive and negative parts in `[0, ∞]` (`point_ennreal`). The gradient and
the second derivative of the given field are the finite sums of their harmonics.

## Main results

* **definition** `Breakdown.CertCell.Assembly.Internal.ExteriorStretch.gapValue`: the charge
  part of a mode as a function of the charges and of `x_o`, `x₁`, `x₀`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ExteriorStretch.loss_le_gapValue`: for
  nonnegative arguments, `ℓ > 0` and `k ≥ √(7/2)`,
  `s x_o + (√(7/2)/2) g_w (ℓ x₁ + x₀/ℓ) + √(7/2) g₀ √x₁ √x₀ ≤ gapValue`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ExteriorStretch.gapValue_lower`,
  `Breakdown.CertCell.Assembly.Internal.ExteriorStretch.gapValue_abs_weighted`: if
  `|s| ≤ c_b` and `x_o ≤ 2 x₁`, then `-2 c_b x₁ ≤ gapValue`; if also `c_c`, `c_g`, `c_v`,
  `g₀`, `g_w ℓ`, `g_w/ℓ` and `k` are at most `c_b`, then
  `|gapValue| ≤ (6 c_b + 2 c_b²) (x₁ + x₀)`.
* **all** `Breakdown.CertCell.Assembly.Internal.ExteriorStretch.density_gap`: the density of
  a mode minus its off-mode density is `gapValue` at the charges and at the squares of the
  curl, the gradient and the velocity of the mode.
* **all** `Breakdown.CertCell.Assembly.Internal.ExteriorStretch.meanStretch_eq_parts`: if the
  positive and negative parts of the stretch form have finite integrals over time and angle
  at a point, the mean stretch there is `1/(2π)` times the difference of the two integrals.
* **all** `Breakdown.CertCell.Assembly.Internal.ExteriorStretch.givenGrad_frame`,
  `Breakdown.CertCell.Assembly.Internal.ExteriorStretch.givenSecond_frame`: for a field with
  a finite harmonic expansion (`IsHarmonicExpansion`) and a weak second derivative, the
  gradient and, almost everywhere, the second derivative in the rotating frame are the finite
  sums of their modes times the phases.
* **all** `Breakdown.CertCell.Assembly.Internal.ExteriorStretch.ae_mode_summable`: for a
  perturbation and azimuthal order `m ≥ 1`, the squares of the modes of the gradient and of
  the velocity are summable over the labels at almost every point of the half plane.

The other 16 public declarations are identities for the twelve entries of a mode
(`gradOf_pairVec`, `cnormSq_pairVec`), the bound `|curl g|² ≤ 2 |g|²` and small facts on
positive parts.

## Relations

The module imports `NavierStokes.Unforced.CertCell.FormNegativeFinite`,
`NavierStokes.Unforced.CertCell.StretchMeanIntegral`,
`NavierStokes.Unforced.CertCell.PatchModeWeak` and the frame identities of
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsGiven`. Its only importer is
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretch`, which uses these lemmas in the proof
of `Breakdown.CertCell.Assembly.exteriorStretchCharged`.

The module uses the shared lemmas `PDE.Analysis.mul_ofReal_add_tsum_ofReal_neg_le` of
`PDE.Analysis.Topology.Series`.

## What stays open

Nothing: the lemmas are proved as stated. The comparison of the loss with the charge part
needs `k ≥ √(7/2)`, which is a hypothesis on the charges.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCalculus

namespace Internal.ExteriorStretch

/-- The charge part of a mode as a function of the charges and of the squares `xo`, `x1`, `x0` of
its curl, gradient and velocity. It is the sum of `(st + cc) * √xo ^ 2`,
`(k * wg * len / 2 + gc) * √x1 ^ 2`, `(k * wg * len⁻¹ / 2 + vc) * √x0 ^ 2` and
`k * mg * (√x1 * √x0)`. -/
def gapValue (st cc gc vc mg wg len xo x1 x0 k : ℝ) : ℝ :=
  (st + cc) * Real.sqrt xo ^ 2 + (k * wg * len / 2 + gc) * Real.sqrt x1 ^ 2
    + (k * wg * len⁻¹ / 2 + vc) * Real.sqrt x0 ^ 2 + k * mg * (Real.sqrt x1 * Real.sqrt x0)

theorem gapValue_lower (st cc gc vc mg wg len xo x1 x0 k cb : ℝ) (hxo : 0 ≤ xo) (hx1 : 0 ≤ x1)
    (hx0 : 0 ≤ x0) (hcc : 0 ≤ cc) (hgc : 0 ≤ gc) (hvc : 0 ≤ vc) (hmg : 0 ≤ mg) (hwg : 0 ≤ wg)
    (hlen : 0 < len) (hk : 0 ≤ k) (hst : |st| ≤ cb) (hxo2 : xo ≤ 2 * x1) :
    -(2 * cb * x1) ≤ gapValue st cc gc vc mg wg len xo x1 x0 k := by
  unfold gapValue
  rw [Real.sq_sqrt hxo, Real.sq_sqrt hx1, Real.sq_sqrt hx0]
  have hcb : 0 ≤ cb := (abs_nonneg st).trans hst
  have h1 : -(cb * xo) ≤ st * xo := by
    have := neg_abs_le st
    nlinarith
  have h2 : 0 ≤ cc * xo := mul_nonneg hcc hxo
  have h3 : 0 ≤ (k * wg * len / 2 + gc) * x1 := by positivity
  have h4 : 0 ≤ (k * wg * len⁻¹ / 2 + vc) * x0 := by positivity
  have h5 : 0 ≤ k * mg * (Real.sqrt x1 * Real.sqrt x0) := by positivity
  have h6 : cb * xo ≤ cb * (2 * x1) := mul_le_mul_of_nonneg_left hxo2 hcb
  nlinarith

theorem gapValue_abs_weighted (st cc gc vc mg wg len xo x1 x0 k cb : ℝ) (hxo : 0 ≤ xo) (hx1 : 0 ≤ x1)
    (hx0 : 0 ≤ x0) (hcc : 0 ≤ cc) (hgc : 0 ≤ gc) (hvc : 0 ≤ vc) (hmg : 0 ≤ mg) (hwg : 0 ≤ wg)
    (hlen : 0 < len) (hk : 0 ≤ k) (hst : |st| ≤ cb) (hxo2 : xo ≤ 2 * x1) (hcc' : cc ≤ cb) (hgc' : gc ≤ cb)
    (hvc' : vc ≤ cb) (hmg' : mg ≤ cb) (hwl : wg * len ≤ cb) (hwli : wg * len⁻¹ ≤ cb) (hk' : k ≤ cb) :
    |gapValue st cc gc vc mg wg len xo x1 x0 k| ≤ (4 * cb + cb ^ 2 + 2 * cb + cb ^ 2) * (x1 + x0) := by
  have hcb : 0 ≤ cb := (abs_nonneg st).trans hst
  unfold gapValue
  rw [Real.sq_sqrt hxo, Real.sq_sqrt hx1, Real.sq_sqrt hx0]
  have hli : 0 ≤ len⁻¹ := inv_nonneg.2 hlen.le
  have t1 : |(st + cc) * xo| ≤ 4 * cb * x1 := by
    rw [abs_mul, abs_of_nonneg hxo]
    have : |st + cc| ≤ 2 * cb := by
      refine (abs_add_le st cc).trans ?_
      rw [abs_of_nonneg hcc]; linarith
    calc |st + cc| * xo ≤ (2 * cb) * (2 * x1) :=
          mul_le_mul this hxo2 hxo (by linarith)
      _ = 4 * cb * x1 := by ring
  have t2 : |(k * wg * len / 2 + gc) * x1| ≤ (cb ^ 2 / 2 + cb) * x1 := by
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ hx1
    have : k * wg * len ≤ cb * cb := by
      rw [mul_assoc]; exact mul_le_mul hk' hwl (mul_nonneg hwg hlen.le) hcb
    nlinarith
  have t3 : |(k * wg * len⁻¹ / 2 + vc) * x0| ≤ (cb ^ 2 / 2 + cb) * x0 := by
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ hx0
    have : k * wg * len⁻¹ ≤ cb * cb := by
      rw [mul_assoc]; exact mul_le_mul hk' hwli (mul_nonneg hwg hli) hcb
    nlinarith
  have t4 : |k * mg * (Real.sqrt x1 * Real.sqrt x0)| ≤ cb ^ 2 * (x1 + x0) := by
    rw [abs_of_nonneg (by positivity)]
    have hs : Real.sqrt x1 * Real.sqrt x0 ≤ x1 + x0 := by
      have a1 := Real.sq_sqrt hx1
      have a0 := Real.sq_sqrt hx0
      nlinarith [sq_nonneg (Real.sqrt x1 - Real.sqrt x0), Real.sqrt_nonneg x1, Real.sqrt_nonneg x0]
    have hkm : k * mg ≤ cb ^ 2 := by
      have := mul_le_mul hk' hmg' hmg hcb
      nlinarith
    exact mul_le_mul hkm hs (by positivity) (by positivity)
  have tt := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
  refine tt.trans ?_
  nlinarith [mul_nonneg hcb hx1, mul_nonneg hcb hx0, mul_nonneg (pow_nonneg hcb 2) hx0, mul_nonneg (pow_nonneg hcb 2) hx1]

/-- The loss of a mode is at most its charge part `gapValue st cc gc vc mg wg len xo x1 x0 k`, when
`k ≥ √(7/2)`. The loss is `st * xo + √(7/2) / 2 * wg * (len * x1 + x0 / len) + √(7/2) * mg * (√x1 *
√x0)`. The other hypotheses are `len > 0` and that `xo`, `x1`, `x0`, `cc`, `gc`, `vc`, `mg` and `wg`
are nonnegative. -/
theorem loss_le_gapValue (st cc gc vc mg wg len xo x1 x0 k : ℝ) (hxo : 0 ≤ xo) (hx1 : 0 ≤ x1)
    (hx0 : 0 ≤ x0) (hcc : 0 ≤ cc) (hgc : 0 ≤ gc) (hvc : 0 ≤ vc) (hmg : 0 ≤ mg) (hwg : 0 ≤ wg)
    (hlen : 0 < len) (hk : Real.sqrt (7 / 2) ≤ k) :
    st * xo + Real.sqrt (7 / 2) / 2 * wg * (len * x1 + x0 / len)
        + Real.sqrt (7 / 2) * mg * (Real.sqrt x1 * Real.sqrt x0)
      ≤ gapValue st cc gc vc mg wg len xo x1 x0 k := by
  unfold gapValue
  rw [Real.sq_sqrt hxo, Real.sq_sqrt hx1, Real.sq_sqrt hx0]
  set κ := Real.sqrt (7 / 2)
  have hδ : 0 ≤ k - κ := by linarith
  have hli : 0 ≤ len⁻¹ := inv_nonneg.2 hlen.le
  have e : (st + cc) * xo + (k * wg * len / 2 + gc) * x1 + (k * wg * len⁻¹ / 2 + vc) * x0
        + k * mg * (Real.sqrt x1 * Real.sqrt x0)
      - (st * xo + κ / 2 * wg * (len * x1 + x0 / len) + κ * mg * (Real.sqrt x1 * Real.sqrt x0))
      = cc * xo + gc * x1 + vc * x0 + (k - κ) / 2 * wg * len * x1 + (k - κ) / 2 * wg * len⁻¹ * x0
        + (k - κ) * mg * (Real.sqrt x1 * Real.sqrt x0) := by
    rw [div_eq_mul_inv x0 len]; ring
  have : 0 ≤ cc * xo + gc * x1 + vc * x0 + (k - κ) / 2 * wg * len * x1 + (k - κ) / 2 * wg * len⁻¹ * x0
        + (k - κ) * mg * (Real.sqrt x1 * Real.sqrt x0) := by
    have a1 : 0 ≤ (k - κ) / 2 * wg * len * x1 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hδ zero_le_two) hwg) hlen.le) hx1; exact this
    have a2 : 0 ≤ (k - κ) / 2 * wg * len⁻¹ * x0 :=
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hδ zero_le_two) hwg) hli) hx0
    have a3 : 0 ≤ (k - κ) * mg * (Real.sqrt x1 * Real.sqrt x0) :=
      mul_nonneg (mul_nonneg hδ hmg) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have := mul_nonneg hcc hxo
    have := mul_nonneg hgc hx1
    have := mul_nonneg hvc hx0
    linarith
  linarith


/-- The density of a mode minus its off-mode density is `gapValue` at the charges and at the squares
of the curl, the gradient and the velocity of the mode. -/
theorem density_gap {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (q : Fin k → ℝ)
    (mc : ModeCharges) (ec : TailBand.EntryCharges) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    D.labelDensity q v G H ι p - TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q)
        D.cert.weightFn mc ec D.azimuthOrder ι v G H p
      = gapValue (mc.curl ι p) (ec.curlCharge p) (ec.gradCharge p) (ec.velCharge p) (mc.product ι p)
          (mc.gradient ι p) (mc.length ι p) (cnormSq (curlOfGrad (labelGrad D.azimuthOrder ι G p)))
          (cnormSq (labelGrad D.azimuthOrder ι G p)) (cnormSq (labelVel D.azimuthOrder ι v p)) ec.stretchConst := by
  unfold CellLayerData.labelDensity
  rw [TailBand.modeTerm_eq_labelQuad]
  simp only [TailBand.offModeDensity, TailBand.labelQuad, TailBand.PointCoef.quad, TailBand.PointCoef.withStretch,
    gapValue]
  ring

theorem aemeasurable_gapValue {μ : Measure (ℝ × ℝ)} {st cc gc vc mg wg len xo x1 x0 : ℝ × ℝ → ℝ} (c : ℝ)
    (hst : AEMeasurable st μ) (hcc : AEMeasurable cc μ) (hgc : AEMeasurable gc μ) (hvc : AEMeasurable vc μ)
    (hmg : AEMeasurable mg μ) (hwg : AEMeasurable wg μ) (hlen : AEMeasurable len μ)
    (hxo : AEMeasurable xo μ) (hx1 : AEMeasurable x1 μ) (hx0 : AEMeasurable x0 μ) :
    AEMeasurable (fun p => gapValue (st p) (cc p) (gc p) (vc p) (mg p) (wg p) (len p) (xo p) (x1 p) (x0 p) c) μ := by
  have hs : ∀ {u : ℝ × ℝ → ℝ}, AEMeasurable u μ → AEMeasurable (fun p => Real.sqrt (u p)) μ :=
    fun h => Real.continuous_sqrt.measurable.comp_aemeasurable h
  unfold gapValue
  refine ((((hst.add hcc).mul ((hs hxo).pow_const 2)).add ?_).add ?_).add ?_
  · exact ((((aemeasurable_const.mul hwg).mul hlen).div_const 2).add hgc).mul ((hs hx1).pow_const 2)
  · exact ((((aemeasurable_const.mul hwg).mul hlen.inv).div_const 2).add hvc).mul ((hs hx0).pow_const 2)
  · exact (aemeasurable_const.mul hmg).mul ((hs hx1).mul (hs hx0))

end Internal.ExteriorStretch

namespace Internal.ExteriorStretch

/-- The mean stretch `D.meanStretch v G p` is `1/(2π)` times the integral of the positive part of
the stretch form minus that of its negative part. The integrals are over time `τ` in `[0, 1]` and
angle `φ` in `[0, 2π]` of `CoerciveWeak.stretchFormWith D.given D.givenHess v G τ (axialRot φ
(planePoint p))`. They are assumed finite, and the stretch form measurable up to a null set in
`(τ, φ)`. -/
theorem meanStretch_eq_parts {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ)
    (hp : AEStronglyMeasurable (fun y : ℝ × ℝ =>
        CoerciveWeak.stretchFormWith D.given D.givenHess v G y.1 (axialRot y.2 (planePoint p)))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) (2 * Real.pi)))))
    (hP : ∫⁻ τ in Icc (0 : ℝ) 1, ∫⁻ φ in Icc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (CoerciveWeak.stretchFormWith D.given D.givenHess v G τ (axialRot φ (planePoint p))) ≠ ⊤)
    (hN : ∫⁻ τ in Icc (0 : ℝ) 1, ∫⁻ φ in Icc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (-CoerciveWeak.stretchFormWith D.given D.givenHess v G τ (axialRot φ (planePoint p))) ≠ ⊤) :
    D.meanStretch v G p = (1 / (2 * Real.pi)) *
      ((∫⁻ τ in Icc (0 : ℝ) 1, ∫⁻ φ in Icc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (CoerciveWeak.stretchFormWith D.given D.givenHess v G τ (axialRot φ (planePoint p)))).toReal
        - (∫⁻ τ in Icc (0 : ℝ) 1, ∫⁻ φ in Icc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (-CoerciveWeak.stretchFormWith D.given D.givenHess v G τ (axialRot φ (planePoint p)))).toReal) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have eP := (lintegral_prod (fun y : ℝ × ℝ => ENNReal.ofReal
      (CoerciveWeak.stretchFormWith D.given D.givenHess v G y.1 (axialRot y.2 (planePoint p))))
    hp.aemeasurable.ennreal_ofReal).symm
  have eN := (lintegral_prod (fun y : ℝ × ℝ => ENNReal.ofReal
      (-CoerciveWeak.stretchFormWith D.given D.givenHess v G y.1 (axialRot y.2 (planePoint p))))
    hp.aemeasurable.neg.ennreal_ofReal).symm
  rw [eP] at hP ⊢
  rw [eN] at hN ⊢
  have hint := integrable_of_lintegral_pos_neg_ne_top hp hP hN
  have hval := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
  rw [integral_prod _ hint] at hval
  unfold CellLayerData.meanStretch
  simp only [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le h2pi,
    ← integral_Icc_eq_integral_Ioc]
  rw [hval]

end Internal.ExteriorStretch

namespace Internal.ExteriorStretch

open Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation Coercive.StretchInternal Coercive.RotationInternal

theorem givenGrad_frame {S : Finset (ℤ × ℤ)} {W : ℝ → Space → Space}
    {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {B : ℝ} (hE : Bridge.IsHarmonicExpansion S W HW)
    (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) (y : Space) (τ φ : ℝ) (a b : Fin 3) :
    ((fibGrad (gradField W) y τ φ a b : ℝ) : ℂ) = ∑ β ∈ S, phase β τ φ * modeGrad β (gradField W) 0 y (a, b) := by
  have hB := CoerciveWeak.decay_nonneg hW
  have hgper : IsTimePeriodic (gradField W) := by
    intro σ z
    have e : W (σ + 1) = W σ := funext (hW.periodic σ)
    simp only [gradField, e]
  have hcont := continuous_gradField hW.smooth
  rw [frameGrad_expansion hE hgper y (fun τ' φ' x => ?_) τ φ a b]
  · refine ofReal_sum_re_eq_sum_of_conj S hE.symmetric _ fun β => ?_
    rw [map_mul, Breakdown.CertCell.Assembly.Internal.phase_neg_conj, Coercive.Internal.MuSmooth.modeGrad_neg]
  · have hc : Continuous (fun θ : ℝ × ℝ => gradField W (τ' + θ.1) (axialRot θ.2 (axialRot φ' y))) := by
      refine hcont.comp (f := fun θ : ℝ × ℝ => ((τ' + θ.1, axialRot θ.2 (axialRot φ' y)) : ℝ × Space)) ?_
      unfold axialRot
      fun_prop
    have h := integrable_shift_grad _ hc.aestronglyMeasurable B (fun θ => ?_) (0, 0) x
    · simpa only [add_zero] using h
    · refine (hW.decay _ _).2.1.trans (div_le_self hB (one_le_pow₀ ?_))
      linarith [norm_nonneg (axialRot θ.2 (axialRot φ' y))]

theorem givenSecond_frame {S : Finset (ℤ × ℤ)} {W : ℝ → Space → Space}
    {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {B : ℝ} (hE : Bridge.IsHarmonicExpansion S W HW)
    (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) :
    ∀ᵐ p ∂(volume.restrict halfPlane), ∀ (τ φ : ℝ) (a b c : Fin 3),
      ((frameSecondDeriv HW (planePoint p) τ φ a b c : ℝ) : ℂ)
        = ∑ β ∈ S, phase β τ φ * modeSecondDeriv β HW 0 (planePoint p) (a, b, c) := by
  have hB := CoerciveWeak.decay_nonneg hW
  filter_upwards [ae_aestronglyMeasurable_orbit (u := fun z : ℝ × Space => HW z.1 z.2)
    hW.secondDeriv_measurable] with p hp τ φ a b c
  rw [frameSecondDeriv_expansion hE hW.secondDeriv_periodic (planePoint p) (fun τ' φ' x => ?_) τ φ a b c]
  · refine ofReal_sum_re_eq_sum_of_conj S hE.symmetric _ fun β => ?_
    rw [map_mul, Breakdown.CertCell.Assembly.Internal.phase_neg_conj]
    congr 1
    unfold modeSecondDeriv
    exact modeAverage_neg _ _ _
  · have h := integrable_shift_secondDeriv (fun θ : ℝ × ℝ => HW θ.1 (axialRot θ.2 (planePoint p))) hp B
      (fun θ => ?_) (τ', φ') x
    · refine h.congr (Filter.Eventually.of_forall fun θ => ?_)
      simp only [Coercive.RotationInternal.axialRot_add]
      rw [add_comm θ.1 τ']
    · refine (hW.decay _ _).2.2.trans (div_le_self hB (one_le_pow₀ ?_))
      linarith [norm_nonneg (axialRot θ.2 (planePoint p))]

theorem cnormSq_pairVec (s : Fin 3 → Fin 3 → ℂ) (w : Fin 3 → ℂ) :
    cnormSq (pairVec s w) = cnormSq (fun ab : Fin 3 × Fin 3 => s ab.1 ab.2) + cnormSq w := by
  unfold cnormSq
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [pairVec]
  ring

end Internal.ExteriorStretch

namespace Internal.ExteriorStretch

/-- For a perturbation and azimuthal order `m ≥ 1`, the squares of the modes of the gradient and of
the velocity are summable over the labels. This holds at almost every point `p` of the half plane,
for `cnormSq (labelGrad m ι G p)` and `cnormSq (labelVel m ι v p)` as functions of `ι`. -/
theorem ae_mode_summable {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (m : ℕ) (hm1 : 1 ≤ m) :
    ∀ᵐ p ∂(volume.restrict halfPlane), Summable (fun ι => cnormSq (labelGrad m ι G p)) ∧
      Summable (fun ι => cnormSq (labelVel m ι v p)) := by
  have hposH : ∀ᵐ p ∂(volume.restrict halfPlane), 0 < p.1 := by
    filter_upwards [ae_restrict_mem measurableSet_halfPlane] with p hp
    exact hp.1
  have hgs : ∀ᵐ p ∂(volume.restrict halfPlane),
      Summable fun ι => cnormSq (labelGrad m ι G p) * p.1 := by
    refine ae_summable_of_lintegral ?_ (fun ι => ?_) (Internal.FormNegative.gradient_sum_lt_top _ hm1 hv).ne
    · filter_upwards [hposH] with p hp ι
      exact mul_nonneg (cnorm_nonneg _) hp.le
    · obtain ⟨-, hLG, -⟩ := TailBand.aestronglyMeasurable_labelFields hv m ι
      exact ((Breakdown.Coercive.Internal.FieldModes.continuous_cnormSq.comp_aestronglyMeasurable hLG).aemeasurable.mul
        measurable_fst.aemeasurable).ennreal_ofReal
  have hvs : ∀ᵐ p ∂(volume.restrict halfPlane),
      Summable fun ι => cnormSq (labelVel m ι v p) / (p.1 ^ 2 + p.2 ^ 2) * p.1 := by
    refine ae_summable_of_lintegral ?_ (fun ι => ?_)
      (Internal.FormNegative.velocity_inverse_sum_lt_top _ hm1 hv).ne
    · filter_upwards [hposH] with p hp ι
      exact mul_nonneg (div_nonneg (cnorm_nonneg _) (by positivity)) hp.le
    · obtain ⟨hLV, -, -⟩ := TailBand.aestronglyMeasurable_labelFields hv m ι
      refine (((Breakdown.Coercive.Internal.FieldModes.continuous_cnormSq.comp_aestronglyMeasurable hLV).aemeasurable.div
        ?_).mul measurable_fst.aemeasurable).ennreal_ofReal
      exact ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).aemeasurable
  filter_upwards [hposH, hgs, hvs] with p hr hpg hpv
  have hr2 : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
  exact ⟨(hpg.mul_right p.1⁻¹).congr fun ι => by field_simp,
    (hpv.mul_right ((p.1 ^ 2 + p.2 ^ 2) / p.1)).congr fun ι => by field_simp⟩

end Internal.ExteriorStretch

end Assembly

end CertCell

end Breakdown
