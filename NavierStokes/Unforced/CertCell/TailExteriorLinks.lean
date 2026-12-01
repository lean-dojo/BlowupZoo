/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TailAngularPlane
public import NavierStokes.Unforced.CertCell.TailRayModes
public import NavierStokes.Unforced.CertCell.TailGradFinite
public import NavierStokes.Unforced.CertCell.TailCoefficients
public import NavierStokes.Unforced.CertCell.TailPointwise
import PDE.Analysis.MeasureTheory.Lintegral
import PDE.Analysis.Scalar.Inequalities

/-!
# Outside the mesh the negative part of a mode density is at most its positive part

Outside the mesh the quadratic form of a mode may be negative at a point, and an inequality of Hardy
type recovers the loss in the integral.
`Breakdown.CertCell.TailBand.exteriorConditionSound_of_square` shows: if `ModeSquareInverseSquare`
holds, then on the region of an exterior condition the negative part of a mode density integrates to
at most its positive part (`ExteriorConditionSound`).
`Breakdown.CertCell.exteriorConditionSound_closed` in
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` supplies that hypothesis.

## Motivation

Far from the origin the quadratic form of a mode need not be nonnegative at every point: an
exterior condition allows a negative velocity coefficient of size `1/ρ²` at distance `ρ` from
the origin. The loss is recovered in the integral, by an inequality of Hardy type. This
module proves that an exterior condition is sound: on its region the integral of the negative
part of the charged density of a mode is at most the integral of the positive part. It serves
the exterior part of the cell layer (question `unforced`).

## The idea

On the region `Z` of an exterior condition the charged coefficients have a floor `gradLow`
for the gradient, after the azimuthal gain is used for the curl and the second derivative,
and ceilings `velHigh/ρ²` for the negative part of the velocity coefficient and `crossHigh/ρ`
for the cross coefficient, `ρ = √(r² + z²)`. With the angular relations and the pointwise
test, the density `D` of a mode satisfies
`D ≥ gradLow |G_ι|² - (velHigh/ρ²) |v_ι|² - (crossHigh/ρ) |G_ι| |v_ι|`. Young's inequality
with the weight `√c` gives `D ≥ γ |G_ι|² - α |v_ι|²/ρ²` with `α ≤ γ c`, where `c` is the
number `inverseSquareConst` of the condition; here the numerical test
`velHigh/c + crossHigh/√c ≤ gradLow` enters. The inverse square inequality
`c ∫ |v_ι|²/ρ² r ≤ ∫ |G_ι|² r` over `Z` then gives `∫ D₋ r ≤ ∫ D₊ r`. It holds on a region
outside a curve that is star-shaped from the origin (`ModeRayInverseSquare`) and, for modes of
azimuthal frequency zero, on the exterior of a square (`ModeSquareInverseSquare`). The
integral of `|G_ι|² r` is finite (`LabelGradFinite`), so the subtraction is legitimate.

## Main results

* **all** `Breakdown.CertCell.TailBand.exteriorConditionSound_of_bounds`: from
  `AngularModeBounds`, `PointwiseQuadraticTest`, `UniformCoefficientBounds`, `LabelGradFinite`,
  `ModeRayInverseSquare` and `ModeSquareInverseSquare`, the proposition
  `ExteriorConditionSound`. It says: for piece weights with `CoerciveWeak.IsAdmissibleWeak`, an
  exterior condition `E` with `IsExteriorCondition`, a perturbation and a mode `ι ∈ E.modes`
  (which is flip-even if the region is the exterior of a square and the azimuthal frequency
  is zero), the integral over `E.region` of the positive part of `-offModeDensity · r` is at
  most the integral of the positive part of `offModeDensity · r`.
* **all** `Breakdown.CertCell.TailBand.exteriorConditionSound_of_square`:
  `ExteriorConditionSound` from `ModeSquareInverseSquare` alone; the five other propositions
  are supplied by their proofs.
* **general lemma** `Breakdown.CertCell.TailBand.Internal.ExteriorLinks.quad_lower`: the pointwise
  lower bound of the quadratic form by `gl x1² - (vh/ρ²) x0² - (ch/ρ) x1 x0`, from the
  pointwise test, the dominance of the coefficients and the angular relations.
* **general lemma** `Breakdown.CertCell.TailBand.Internal.ExteriorLinks.dominates_withStretch`:
  dominance of coefficients is kept when stretch charges are subtracted on both sides, with
  charges on the dominated side that are at least as large.

and 4 further lemmas.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertCell.TailStatements`, and
`Breakdown.CertCell.TailBand.IsExteriorCondition` in
`NavierStokes.Unforced.CertCell.StatementDefs`. The module imports the proofs of five of them:
`Breakdown.CertCell.TailBand.angularModeBounds`,
`Breakdown.CertCell.TailBand.pointwiseQuadraticTest`,
`Breakdown.CertCell.TailBand.uniformCoefficientBounds`,
`Breakdown.CertCell.TailBand.labelGradFinite` and
`Breakdown.CertCell.TailBand.modeRayInverseSquare`.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` supplies the sixth with
`Breakdown.CertCell.TailBand.modeSquareInverseSquare_of_smooth` and uses the result in
`Breakdown.CertCell.Assembly.exteriorNonneg_of_sound_of_measurable`.

The module uses the shared lemmas `PDE.Analysis.lintegral_ofReal_neg_le_lintegral_ofReal` of
`PDE.Analysis.MeasureTheory.Lintegral`, and `PDE.Analysis.add_mul_sqrt_half_le_sub_mul` and
`PDE.Analysis.div_mul_mul_le_mul_sq_add` of `PDE.Analysis.Scalar.Inequalities`.

## What stays open

The module leaves `ModeSquareInverseSquare`, the inverse square inequality on the exterior of
a square, as a hypothesis. `NavierStokes.Unforced.CertCell.TailSquareModes` derives it from a
statement for smooth fields, which `NavierStokes.Unforced.CertCell.TailSquareSmooth` proves.
That the data of an exterior condition satisfy `IsExteriorCondition` is a hypothesis, which a
cell system supplies through `Breakdown.CertCell.Assembly.IsExteriorCover`.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace TailBand

open PieceWeights

namespace Internal.ExteriorLinks

/-- Dominance of coefficients is kept when stretch charges are subtracted on both sides, with
charges on the dominated side that are at least as large. Precisely, if `a.Dominates lo`, `0 ≤ s`,
`c ≤ c'`, `g0 ≤ g0'`, `g1 ≤ g1'` and `len = len' > 0`, then `a.withStretch s c g0 g1 len cc gc vc`
dominates `lo.withStretch s c' g0' g1' len' cc gc vc`. -/
theorem dominates_withStretch {a lo : PointCoef} (hD : a.Dominates lo)
    {s c c' g0 g0' g1 g1' len len' cc gc vc : ℝ} (hs : 0 ≤ s) (hc : c ≤ c') (hg0 : g0 ≤ g0')
    (hg1 : g1 ≤ g1') (hll : len = len') (hlen : 0 < len') :
    (a.withStretch s c g0 g1 len cc gc vc).Dominates (lo.withStretch s c' g0' g1' len' cc gc vc) := by
  subst hll
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hD
  simp only [PointCoef.Dominates, PointCoef.withStretch]
  have hs2 : 0 ≤ s / 2 := by positivity
  refine ⟨d1, d2, by linarith, ?_, ?_, ?_⟩
  · have : s / 2 * g1 * len ≤ s / 2 * g1' * len := by gcongr
    linarith
  · have : s / 2 * g1 / len ≤ s / 2 * g1' / len := by gcongr
    linarith
  · have : s * g0 ≤ s * g0' := by gcongr
    linarith

/-- If `PointwiseQuadraticTest` holds, `gl x1² - (vh/ρ²) x0² - (ch/ρ) x1 x0 ≤ a.quad x2 xc x1 xo
x0`. Here `a` dominates `lo`, the angular relations `AngularRelations k r x2 xc x1 xo x0` hold with
`kLow ≤ k`, and `r`, `ρ` are positive. The numbers `gl`, `vh`, `ch` satisfy
`gl ≤ lo.gradFloor kLow r`, `ρ² max(-lo.vel, 0) ≤ vh` and `ρ lo.cross ≤ ch`, with `0 ≤ a.curlGrad`
and `0 ≤ lo.hess`. -/
theorem quad_lower (hQ : PointwiseQuadraticTest) {a lo : PointCoef}
    {kLow k r ρ gl vh ch x2 xc x1 xo x0 : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hk : kLow ≤ k)
    (hD : a.Dominates lo) (hcg : 0 ≤ a.curlGrad) (hh : 0 ≤ lo.hess) (hg : gl ≤ lo.gradFloor kLow r)
    (hv : ρ ^ 2 * max (-lo.vel) 0 ≤ vh) (hc : ρ * lo.cross ≤ ch)
    (hang : AngularRelations k r x2 xc x1 xo x0) :
    gl * x1 ^ 2 - vh / ρ ^ 2 * x0 ^ 2 - ch / ρ * x1 * x0 ≤ a.quad x2 xc x1 xo x0 := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hD
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hvel : -lo.vel ≤ vh / ρ ^ 2 := by
    rw [le_div_iff₀ hρ2]
    nlinarith [le_max_left (-lo.vel) 0]
  have hcr : lo.cross ≤ ch / ρ := by
    rw [le_div_iff₀ hρ]
    linarith
  have key := hQ
    { hess := lo.hess, curlGrad := lo.curlGrad, curl := lo.curl, grad := lo.grad - gl,
      vel := lo.vel + vh / ρ ^ 2, cross := 0 }
    { hess := a.hess, curlGrad := a.curlGrad, curl := a.curl, grad := a.grad - gl,
      vel := a.vel + vh / ρ ^ 2, cross := a.cross - ch / ρ }
    kLow k r 0 x2 xc x1 xo x0 hr hk hcg
    (by
      simp only [PointCoef.Dominates]
      refine ⟨d1, d2, d3, by linarith, by linarith, by linarith⟩)
    (by
      simp only [PointCoef.PassesTest, PointCoef.gradFloor, PointCoef.curlWithGain,
        PointCoef.velWithShift] at hg ⊢
      refine ⟨hh, le_rfl, by linarith, by simp only [zero_mul, zero_div, add_zero]; linarith, ?_⟩
      have h1 : 0 ≤ lo.grad - gl + 2 * min (lo.curl + lo.curlGrad * max (kLow - 1) 0 ^ 2 / r ^ 2) 0
          + lo.hess * max (kLow - 2) 0 ^ 2 / r ^ 2 - 0 := by linarith
      have h2 : 0 ≤ lo.vel + vh / ρ ^ 2 + 0 * max (kLow - 1) 0 ^ 2 / r ^ 2 := by
        simp only [zero_mul, zero_div, add_zero]
        linarith
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h1) h2
      simpa using this)
    hang
  simp only [PointCoef.quad] at key ⊢
  nlinarith [key]

end Internal.ExteriorLinks

open Internal.ExteriorLinks in
/-- Six propositions imply `ExteriorConditionSound`. They are `AngularModeBounds`,
`PointwiseQuadraticTest`, `UniformCoefficientBounds`, `LabelGradFinite`, `ModeRayInverseSquare` and
`ModeSquareInverseSquare`. The conclusion: for piece weights with `CoerciveWeak.IsAdmissibleWeak`,
an exterior condition `E` with `IsExteriorCondition`, a perturbation and a mode `ι ∈ E.modes` (which
is flip-even if the region is the exterior of a square and the azimuthal frequency is zero), the
integral over the region of `E` of the positive part of `-offModeDensity · r` is at most the
integral of the positive part of `offModeDensity · r`. -/
theorem exteriorConditionSound_of_bounds (hA : AngularModeBounds) (hQ : PointwiseQuadraticTest)
    (hU : UniformCoefficientBounds) (hF : LabelGradFinite) (hR : ModeRayInverseSquare)
    (hS : ModeSquareInverseSquare) : ExteriorConditionSound := by
  intro C nE nM m P h w W HW w₀ epsSup epsGradSup ratio hm mm E mc hE Γ v G H g hv ι hι hflip
  have hP : 0 < P := hm.period_pos
  have hk : E.pieces.azimuthLow ≤ |(labelAzimuth mm ι : ℝ)| := hE.pieces_valid.azimuth_ge ι hι
  have hhalf : MeasurableSet halfPlane := measurableSet_Ioi.prod measurableSet_Ioi
  have hZ : E.region ⊆ halfPlane ∧ MeasurableSet E.region := by
    rcases hE.shape with ⟨R, R₀, R₁, hRd, hreg, -⟩ | ⟨R, -, hreg, -, -⟩
    · rw [hreg]
      exact ⟨fun p hp => hp.1, hhalf.inter (measurableSet_lt hRd.measurable continuous_planeRadius.measurable)⟩
    · rw [hreg]
      exact ⟨fun p hp => hp.1, hhalf.inter ((measurableSet_lt measurable_const measurable_fst).union
        (measurableSet_lt measurable_const measurable_snd))⟩
  have hinv : ENNReal.ofReal E.inverseSquareConst
      * ∫⁻ p in E.region, ENNReal.ofReal (cnormSq (labelVel mm ι v p) / planeRadius p ^ 2 * p.1)
      ≤ ∫⁻ p in E.region, ENNReal.ofReal (cnormSq (labelGrad mm ι G p) * p.1) := by
    rcases hE.shape with ⟨R, R₀, R₁, hRd, hreg, hcle⟩ | ⟨R, hR0, hreg, hcle, hz⟩
    · have key := hR R R₀ R₁ hRd Γ P v G H g hv hP mm ι
      rw [← hreg] at key
      refine le_trans ?_ key
      gcongr
      refine hcle.trans ?_
      unfold rayInverseSquareConst
      have : max (E.pieces.azimuthLow - 1) 0 ≤ max (|(labelAzimuth mm ι : ℝ)| - 1) 0 :=
        max_le_max (by linarith) le_rfl
      have h0 : 0 ≤ max (E.pieces.azimuthLow - 1) 0 := le_max_right _ _
      nlinarith
    · have hz' := hz ι hι
      have key := hS R hR0 Γ P v G H g hv hP mm ι hz' (hflip R hreg hz')
      rw [← hreg] at key
      refine le_trans ?_ key
      gcongr
  have hfin : ∫⁻ p in E.region, ENNReal.ofReal (cnormSq (labelGrad mm ι G p) * p.1) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set hZ.1) (hF Γ P v G H g hv hP mm ι)
  have hVm : AEMeasurable (fun p => ENNReal.ofReal (cnormSq (labelVel mm ι v p) / planeRadius p ^ 2 * p.1))
      (volume.restrict E.region) := by
    have h1 := ((aestronglyMeasurable_labelFields hv mm ι).1).mono_measure (Measure.restrict_mono hZ.1 le_rfl)
    have h2 := (Breakdown.Coercive.Internal.FieldModes.continuous_cnormSq.comp_aestronglyMeasurable h1).aemeasurable
    exact ((h2.div (continuous_planeRadius.measurable.pow_const 2).aemeasurable).mul
      measurable_fst.aemeasurable).ennreal_ofReal
  obtain ⟨hα, hαγ, hγ⟩ := add_mul_sqrt_half_le_sub_mul hE.inverseSquareConst_pos hE.velHigh_nonneg hE.crossHigh_nonneg hE.test
  have hs : 0 < Real.sqrt E.inverseSquareConst := Real.sqrt_pos.2 hE.inverseSquareConst_pos
  have hang := ae_restrict_of_ae_restrict_of_subset hZ.1 (hA Γ P v G H g hv hP mm ι)
  have hmem := ae_restrict_mem (μ := volume) hZ.2
  refine lintegral_ofReal_neg_le_lintegral_ofReal hα hγ hαγ ?_ ?_ ?_ hVm hinv hfin
  · filter_upwards [hmem] with p hp
    exact mul_nonneg (cnorm_nonneg _) (Set.mem_prod.mp (hZ.1 hp)).1.le
  · filter_upwards [hmem] with p hp
    exact mul_nonneg (div_nonneg (cnorm_nonneg _) (sq_nonneg _)) (Set.mem_prod.mp (hZ.1 hp)).1.le
  · filter_upwards [hmem, hang] with p hp hpa
    have hr : 0 < p.1 := (Set.mem_prod.mp (hZ.1 hp)).1
    have hρ : 0 < planeRadius p := Real.sqrt_pos.2 (by positivity)
    obtain ⟨hsc, hcov⟩ := hE.charges_cover
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcov ι hι p hp
    have hD := hU m P h w W HW w₀ epsSup epsGradSup ratio hm E.pieces mm E.modes E.region hE.pieces_valid ι hι p hp
    have hdom := dominates_withStretch (s := E.charges.stretchConst) (cc := E.charges.curlCharge p)
      (gc := E.charges.gradCharge p) (vc := E.charges.velCharge p) hD hsc h1 h2 h3 h4 h5
    have hcg : 0 ≤ (modeCoef m P h w mm ι p).curlGrad := by
      have := hm.conv_le (labelHarmonic mm ι) (planePoint p)
      simp only [modeCoef, PointCoef.ofMode, ModeCoefficients.ofPieces]
      linarith
    have hq := quad_lower hQ hr hρ hk hdom hcg (hE.hess_nonneg p hp) (hE.grad_floor p hp)
      (hE.vel_ceiling p hp) (hE.cross_ceiling p hp) hpa
    have hx := div_mul_mul_le_mul_sq_add (x1 := Real.sqrt (cnormSq (labelGrad mm ι G p)))
      (x0 := Real.sqrt (cnormSq (labelVel mm ι v p))) hE.crossHigh_nonneg hρ hs
    rw [Real.sq_sqrt (cnorm_nonneg _), Real.sq_sqrt (cnorm_nonneg _)] at hq hx
    have hden : offModeDensity m P h w mc E.charges mm ι v G H p
        = ((modeCoef m P h w mm ι p).withStretch E.charges.stretchConst (mc.curl ι p) (mc.product ι p)
          (mc.gradient ι p) (mc.length ι p) (E.charges.curlCharge p) (E.charges.gradCharge p)
          (E.charges.velCharge p)).quad (Real.sqrt (cnormSq (labelHess mm ι H p)))
          (Real.sqrt (cnormSq (curlGradOfSecondDeriv (labelHess mm ι H p))))
          (Real.sqrt (cnormSq (labelGrad mm ι G p))) (Real.sqrt (cnormSq (curlOfGrad (labelGrad mm ι G p))))
          (Real.sqrt (cnormSq (labelVel mm ι v p))) := rfl
    have hpt : (E.gradLow - E.crossHigh / (2 * Real.sqrt E.inverseSquareConst)) * cnormSq (labelGrad mm ι G p)
        - (E.velHigh + E.crossHigh * Real.sqrt E.inverseSquareConst / 2)
          * (cnormSq (labelVel mm ι v p) / planeRadius p ^ 2) ≤ offModeDensity m P h w mc E.charges mm ι v G H p := by
      have e : (E.gradLow - E.crossHigh / (2 * Real.sqrt E.inverseSquareConst)) * cnormSq (labelGrad mm ι G p)
          - (E.velHigh + E.crossHigh * Real.sqrt E.inverseSquareConst / 2)
            * (cnormSq (labelVel mm ι v p) / planeRadius p ^ 2)
          = (E.gradLow * cnormSq (labelGrad mm ι G p) - E.velHigh / planeRadius p ^ 2 * cnormSq (labelVel mm ι v p))
            - (E.crossHigh / (2 * Real.sqrt E.inverseSquareConst) * cnormSq (labelGrad mm ι G p)
              + E.crossHigh * Real.sqrt E.inverseSquareConst / 2
                * (cnormSq (labelVel mm ι v p) / planeRadius p ^ 2)) := by ring
      rw [e, hden]
      linarith
    have := mul_le_mul_of_nonneg_right hpt hr.le
    calc _ = ((E.gradLow - E.crossHigh / (2 * Real.sqrt E.inverseSquareConst)) * cnormSq (labelGrad mm ι G p)
        - (E.velHigh + E.crossHigh * Real.sqrt E.inverseSquareConst / 2)
          * (cnormSq (labelVel mm ι v p) / planeRadius p ^ 2)) * p.1 := by ring
      _ ≤ _ := this

/-- An exterior condition is sound if the inverse square inequality holds on the exterior of a
square. That is, `ModeSquareInverseSquare` implies `ExteriorConditionSound`. The proof is
`exteriorConditionSound_of_bounds` applied to `angularModeBounds`, `pointwiseQuadraticTest`,
`uniformCoefficientBounds`, `labelGradFinite` and `modeRayInverseSquare`, the proofs of its five
other hypotheses. -/
theorem exteriorConditionSound_of_square (hS : ModeSquareInverseSquare) : ExteriorConditionSound :=
  exteriorConditionSound_of_bounds angularModeBounds pointwiseQuadraticTest uniformCoefficientBounds
    labelGradFinite modeRayInverseSquare hS

end TailBand

end CertCell

end Breakdown
