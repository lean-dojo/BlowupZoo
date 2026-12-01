/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TopStatements
public import NavierStokes.Unforced.CertCell.FormNegativeInverseSquare
public import NavierStokes.Unforced.CertCell.FormNegativeSquareSum
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof
public import NavierStokes.Unforced.CertCell.StretchMeanIntegral
public import NavierStokes.Unforced.CertCell.TailAngularPlane
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.Cert.CoerciveFieldModes
import PDE.Analysis.MeasureTheory.Lintegral

/-!
# The negative part of the half plane form is finite

The half plane form of a perturbation is `formPos − formNeg`, two terms in `[0, ∞]`, and we need
`formNeg` to be finite. The main result is `Breakdown.CertCell.formNegFinite`: for azimuthal order
`≥ 1`, under `CoefficientLowerBounds` for the mode coefficients and a weak second derivative of the
given field, `formNeg` is finite for every parameter of the certificate and every perturbation.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` puts it into the parts of the cell layer, and
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretch` uses the finite sums proved on the way.

## Motivation

The half plane form of a perturbation is written as a difference `formPos − formNeg` of two
terms in `[0, ∞]`. The reduction to a statement about real numbers needs the negative term to
be finite for every perturbation. This module proves it from lower bounds of the coefficients
of the modes. It serves the cell layer, which derives the coercive estimate of an extended
certificate from a cell system (question `unforced`).

## The idea

The density of a label is a quadratic form in five norms of modes with coefficients `hess`,
`curlHess`, `curl`, `strain`, `velocity`. If the first four are at least `−B` and
`(r² + z²) · velocity ≥ −B` on the half plane, then the negative part of the density is at
most `|B|` times `|H_ι|² + |curl H_ι|² + |curl G_ι|² + |G_ι|² + |v_ι|²/(r² + z²)`. The sums over
the labels of the integrals of these terms over the half plane, with the weight `r`, are
finite: by the Bessel inequality for the modes they are bounded by the integrals of `|H|²`,
`|G|²` and `|v|²/|y|²` over a period, and the last one is at most four times the integral of
`|G|²` by the Hardy inequality. The stretch term is integrable over a period and `ℝ³`, so its
negative part, averaged over the rotations, has a finite integral over the half plane.

## Main results

* **all** `Breakdown.CertCell.formNegFinite`: the proposition `FormNegFiniteHolds`: for cell
  layer data with azimuthal order `≥ 1`, `CoefficientLowerBounds D cForm` and a given field
  with a weak second derivative, `formNeg` (with the coercivity `cForm`) is finite for every
  parameter of the certificate and every perturbation.
* **all** `Breakdown.CertCell.Internal.FormNegative.stretchNeg_lt_top`: for a given field with
  a weak second derivative and a perturbation, `∫ stretchNegMean · r` over the half plane is
  finite.
* **all** `Breakdown.CertCell.Internal.FormNegative.modes_lt_top`: under the lower bounds of the
  coefficients and the finiteness of the three sums below, the sum over the labels of the
  integrals of the negative part of `labelDensity · r` is finite.
* **all** `Breakdown.CertCell.Internal.FormNegative.velocity_inverse_sum_lt_top`,
  `Breakdown.CertCell.Internal.FormNegative.gradient_sum_lt_top`,
  `Breakdown.CertCell.Internal.FormNegative.secondDeriv_sum_lt_top`: for `m ≥ 1` and a
  perturbation, the sums over the labels of `∫ |v_ι|²/(r² + z²) r`, `∫ |G_ι|² r` and `∫ |H_ι|² r`
  over the half plane are finite.
* **general lemma** `Breakdown.CertCell.Internal.FormNegative.neg_value_le`: the bound of the
  negative of `ModeCoefficients.value` displayed above, with a scale `s > 0` in place of `r² + z²`.

There are 7 further lemmas on rotations about the axis and on the modes of `v/|y|`.

## Relations

The Bessel inequalities are `Breakdown.CertCell.labelAmplitude_sum_le` and its two companions
(`NavierStokes.Unforced.CertCell.FormNegativeSquareSum`), the Hardy inequality is
`Breakdown.CertCell.perturbation_inverseSquare`
(`NavierStokes.Unforced.CertCell.FormNegativeInverseSquare`), and the integrability of the
stretch form is `Breakdown.CertCell.Bridge.Internal.StretchMeanParts.stretch_integrable`.
The module also uses `Breakdown.Coercive.Internal.FieldModes.continuous_cnormSq` (the sum of
squares of a complex vector is continuous) and
`Breakdown.Coercive.Internal.Absorb.cnormSq_curlGradOfSecondDeriv_le` (the curl part of a
second derivative has at most twice its sum of squares).
`Breakdown.CertCell.FormNegFiniteHolds` is defined in
`NavierStokes.Unforced.CertCell.TopStatements`.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` puts `formNegFinite` into the parts of the
cell layer; `NavierStokes.Unforced.CertCell.AssemblyTrueRegularParts`,
`NavierStokes.Unforced.CertCell.AssemblyPiecesFinite` and
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretch` use the finite sums.

The module uses the shared lemma `Breakdown.cnorm_nonneg` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

The module uses the shared lemmas `PDE.Analysis.exists_measurable_ge_lintegral_eq` of
`PDE.Analysis.MeasureTheory.Lintegral`.

## What stays open

The lower bounds of the coefficients are a hypothesis;
`Breakdown.CertCell.coefficientLowerBounds_of_entries` derives them from the coefficient
entries of a cell system. The statement is finiteness only; no inequality between `formNeg`
and `formPos` is proved here.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace Internal.FormNegative

theorem measurable_orbitMap :
    Measurable (fun w : ((ℝ × ℝ) × ℝ) × ℝ => (w.1.2, axialRot w.2 (planePoint w.1.1))) := by
  have hc : Continuous (fun w : ((ℝ × ℝ) × ℝ) × ℝ => axialRot w.2 (planePoint w.1.1)) := by
    simp only [TailBand.Internal.AngularPlane.planePoint_eq]
    unfold axialRot
    fun_prop
  have h1 : Measurable (fun w : ((ℝ × ℝ) × ℝ) × ℝ => w.1.2) := by fun_prop
  exact h1.prodMk hc.measurable

/-- For a given field with a weak second derivative and a perturbation, `∫ stretchNegMean · r` over
the half plane is finite. -/
theorem stretchNeg_lt_top {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) {B : ℝ}
    (hW : CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess B) {Γ : Set Symmetry} {P : ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation Γ P v G H g) :
    ∫⁻ p in halfPlane, D.stretchNegMean v G p * ENNReal.ofReal p.1 < ⊤ := by
  set μ : Measure (ℝ × Space) := (volume.restrict (Icc (0 : ℝ) 1)).prod volume with hμ
  set S : ℝ × Space → ℝ := fun z => CoerciveWeak.stretchFormWith D.given D.givenHess v G z.1 z.2 with hS
  have hi : Integrable S μ := Bridge.Internal.StretchMeanParts.stretch_integrable hW hv
  obtain ⟨F, hFm, hle, hFi⟩ := exists_measurable_ge_lintegral_eq (μ := μ) (f := fun z => ‖S z‖ₑ) hi.1.eNorm
  have hFt : ∫⁻ z, F z ∂μ < ⊤ := by
    rw [hFi]
    exact hi.2
  set K : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun w =>
    ENNReal.ofReal w.1.1 * ∫⁻ φ in Ioo (-Real.pi) Real.pi, F (w.2, axialRot φ (planePoint w.1)) with hK
  have hKm : Measurable K :=
    (ENNReal.measurable_ofReal.comp measurable_fst.fst).mul
      ((hFm.comp measurable_orbitMap).lintegral_prod_right')
  have hper : ∀ (τ : ℝ) (p : ℝ × ℝ),
      Function.Periodic (fun φ => F (τ, axialRot φ (planePoint p))) (2 * Real.pi) := by
    intro τ p φ
    simp only
    rw [axialRot_add_two_pi]
  have hpt : ∀ p : ℝ × ℝ, D.stretchNegMean v G p * ENNReal.ofReal p.1
      ≤ ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ τ in Icc (0 : ℝ) 1, K (p, τ) := by
    intro p
    have h1 : ∀ τ, ∫⁻ φ in Icc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (-CoerciveWeak.stretchFormWith D.given D.givenHess v G τ (axialRot φ (planePoint p)))
        ≤ ∫⁻ φ in Ioo (-Real.pi) Real.pi, F (τ, axialRot φ (planePoint p)) := by
      intro τ
      rw [lintegral_Ioo_eq_lintegral_Ioc_of_periodic _ (hper τ p),
        ← setLIntegral_congr (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))]
      refine lintegral_mono fun φ => ?_
      refine le_trans ?_ (hle (τ, axialRot φ (planePoint p)))
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    unfold CellLayerData.stretchNegMean
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun τ => mul_le_mul_of_nonneg_left (h1 τ) zero_le
  have hsub : halfPlane ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1, trivial⟩
  have hcyl : ∀ τ, ∫⁻ p in halfPlane, K (p, τ) ≤ ∫⁻ y, F (τ, y) := by
    intro τ
    rw [TailBand.lintegral_eq_cylindrical (fun y => F (τ, y)) (hFm.comp measurable_prodMk_left)]
    exact lintegral_mono_set hsub
  calc ∫⁻ p in halfPlane, D.stretchNegMean v G p * ENNReal.ofReal p.1
      ≤ ∫⁻ p in halfPlane, ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ τ in Icc (0 : ℝ) 1, K (p, τ) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ τ in Icc (0 : ℝ) 1, ∫⁻ p in halfPlane, K (p, τ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hKm.aemeasurable]
    _ ≤ ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ τ in Icc (0 : ℝ) 1, ∫⁻ y, F (τ, y) :=
mul_le_mul_of_nonneg_left (lintegral_mono hcyl) zero_le
    _ = ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ z, F z ∂μ := by
        rw [hμ, lintegral_prod _ hFm.aemeasurable]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFt


/-- If `hess`, `curlHess`, `curl`, `strain` of `a` and `s * a.velocity` are at least `-B`, with
`s > 0`, the negative of the form of `a` is bounded above. For all real `x2`, `xc`, `x1`, `xo`,
`x0`, `-a.value x2 xc x1 xo x0 ≤ |B| * (x2 ^ 2 + xc ^ 2 + xo ^ 2 + x1 ^ 2 + x0 ^ 2 / s)`, where the
form of `a` is `ModeCoefficients.value`. -/
theorem neg_value_le (a : ModeCoefficients) (B s : ℝ) (hs : 0 < s) (h1 : -B ≤ a.hess)
    (h2 : -B ≤ a.curlHess) (h3 : -B ≤ a.curl) (h4 : -B ≤ a.strain) (h5 : -B ≤ s * a.velocity)
    (x2 xc x1 xo x0 : ℝ) :
    -a.value x2 xc x1 xo x0 ≤ |B| * (x2 ^ 2 + xc ^ 2 + xo ^ 2 + x1 ^ 2 + x0 ^ 2 / s) := by
  unfold ModeCoefficients.value
  have hB := le_abs_self B
  set t := x0 ^ 2 / s with ht
  have t0 : 0 ≤ t := div_nonneg (sq_nonneg _) hs.le
  have hst : x0 ^ 2 = s * t := by rw [ht]; field_simp
  rw [hst]
  have k1 : -|B| ≤ a.hess := le_trans (by linarith) h1
  have k2 : -|B| ≤ a.curlHess := le_trans (by linarith) h2
  have k3 : -|B| ≤ a.curl := le_trans (by linarith) h3
  have k4 : -|B| ≤ a.strain := le_trans (by linarith) h4
  have k5 : -|B| ≤ s * a.velocity := le_trans (by linarith) h5
  nlinarith [mul_le_mul_of_nonneg_right k1 (sq_nonneg x2), mul_le_mul_of_nonneg_right k2 (sq_nonneg xc),
    mul_le_mul_of_nonneg_right k3 (sq_nonneg xo), mul_le_mul_of_nonneg_right k4 (sq_nonneg x1),
    mul_le_mul_of_nonneg_right k5 t0]

/-- Under lower bounds of the mode coefficients and three finite sums, the negative part of
`labelDensity · r` has a finite sum of integrals over the labels. The bounds: on the half plane the
coefficients `hess`, `curlHess`, `curl`, `strain` of `ModeCoefficients.ofPieces` and `(r² + z²)`
times `velocity` are at least `-B`, for every label. The sums: for a perturbation `(v, G, H)`, the
sums over the labels of `∫ |v_ι|²/(r² + z²) r`, `∫ |G_ι|² r` and `∫ |H_ι|² r` over the half plane
are finite. -/
theorem modes_lt_top {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (q : Fin k → ℝ) (B : ℝ)
    (hb : ∀ ι : ℤ × ℤ, ∀ p ∈ halfPlane,
      -B ≤ (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
        D.cert.weightFn D.azimuthOrder ι p).hess ∧
      -B ≤ (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
        D.cert.weightFn D.azimuthOrder ι p).curlHess ∧
      -B ≤ (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
        D.cert.weightFn D.azimuthOrder ι p).curl ∧
      -B ≤ (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
        D.cert.weightFn D.azimuthOrder ι p).strain ∧
      -B ≤ (p.1 ^ 2 + p.2 ^ 2) * (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q)
        (D.bounds q) D.cert.weightFn D.azimuthOrder ι p).velocity)
    {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation Γ P v G H g)
    (hVs : ∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane, ENNReal.ofReal
      (cnormSq (modeVel (labelHarmonic D.azimuthOrder ι) v 0 (planePoint p)) / (p.1 ^ 2 + p.2 ^ 2) * p.1) < ⊤)
    (hGs : ∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane, ENNReal.ofReal
      (cnormSq (modeGrad (labelHarmonic D.azimuthOrder ι) G 0 (planePoint p)) * p.1) < ⊤)
    (hHs : ∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane, ENNReal.ofReal
      (cnormSq (modeSecondDeriv (labelHarmonic D.azimuthOrder ι) H 0 (planePoint p)) * p.1) < ⊤) :
    ∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane, ENNReal.ofReal (-(D.labelDensity q v G H ι p * p.1)) < ⊤ := by
  set m := D.azimuthOrder with hm
  set aH : ℤ × ℤ → ℝ × ℝ → ℝ≥0∞ := fun ι p =>
    ENNReal.ofReal (cnormSq (modeSecondDeriv (labelHarmonic m ι) H 0 (planePoint p)) * p.1) with haH
  set aG : ℤ × ℤ → ℝ × ℝ → ℝ≥0∞ := fun ι p =>
    ENNReal.ofReal (cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p)) * p.1) with haG
  set aV : ℤ × ℤ → ℝ × ℝ → ℝ≥0∞ := fun ι p =>
    ENNReal.ofReal (cnormSq (modeVel (labelHarmonic m ι) v 0 (planePoint p)) / (p.1 ^ 2 + p.2 ^ 2) * p.1)
    with haV
  have hmH : ∀ ι, AEMeasurable (aH ι) (volume.restrict halfPlane) := fun ι =>
    ((Breakdown.Coercive.Internal.FieldModes.continuous_cnormSq.comp_aestronglyMeasurable
      (TailBand.aestronglyMeasurable_labelFields hv m ι).2.2).aemeasurable.mul
      measurable_fst.aemeasurable).ennreal_ofReal
  have hmG : ∀ ι, AEMeasurable (aG ι) (volume.restrict halfPlane) := fun ι =>
    ((Breakdown.Coercive.Internal.FieldModes.continuous_cnormSq.comp_aestronglyMeasurable
      (TailBand.aestronglyMeasurable_labelFields hv m ι).2.1).aemeasurable.mul
      measurable_fst.aemeasurable).ennreal_ofReal
  have hpt : ∀ ι, ∀ p ∈ halfPlane, ENNReal.ofReal (-(D.labelDensity q v G H ι p * p.1))
      ≤ ENNReal.ofReal |B| * (3 * aH ι p + 3 * aG ι p + aV ι p) := by
    intro ι p hp
    have hr : 0 < p.1 := hp.1
    have hs : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb ι p hp
    set cH := cnormSq (modeSecondDeriv (labelHarmonic m ι) H 0 (planePoint p)) with hcH
    set cG := cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p)) with hcG
    set cV := cnormSq (modeVel (labelHarmonic m ι) v 0 (planePoint p)) with hcV
    set cCH := cnormSq (curlGradOfSecondDeriv (modeSecondDeriv (labelHarmonic m ι) H 0 (planePoint p))) with hcCH
    set cCG := cnormSq (curlOfGrad (modeGrad (labelHarmonic m ι) G 0 (planePoint p))) with hcCG
    have eD : D.labelDensity q v G H ι p = (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
        D.cert.weightFn m ι p).value (Real.sqrt cH) (Real.sqrt cCH) (Real.sqrt cG) (Real.sqrt cCG)
          (Real.sqrt cV) := by
      unfold CellLayerData.labelDensity PieceWeights.modeTerm
      exact ModeCoefficients.modeDensity_eq_value _ _ _ _ _ _ _ _ _ _ _ _
    have hN := neg_value_le _ B _ hs h1 h2 h3 h4 h5 (Real.sqrt cH) (Real.sqrt cCH) (Real.sqrt cG)
      (Real.sqrt cCG) (Real.sqrt cV)
    rw [← eD, Real.sq_sqrt (cnorm_nonneg _), Real.sq_sqrt (cnorm_nonneg _),
      Real.sq_sqrt (cnorm_nonneg _), Real.sq_sqrt (cnorm_nonneg _),
      Real.sq_sqrt (cnorm_nonneg _)] at hN
    have q1 : cCH ≤ 2 * cH := Breakdown.Coercive.Internal.Absorb.cnormSq_curlGradOfSecondDeriv_le _
    have q2 : cCG ≤ 2 * cG := Coercive.Internal.FieldModes.cnormSq_curlOfGrad_le _
    have hB0 := abs_nonneg B
    have hreal : -(D.labelDensity q v G H ι p * p.1)
        ≤ |B| * (3 * (cH * p.1) + 3 * (cG * p.1) + cV / (p.1 ^ 2 + p.2 ^ 2) * p.1) := by
      have hx : -(D.labelDensity q v G H ι p) ≤ |B| * (3 * cH + 3 * cG + cV / (p.1 ^ 2 + p.2 ^ 2)) := by
        refine hN.trans (mul_le_mul_of_nonneg_left ?_ hB0)
        linarith
      have := mul_le_mul_of_nonneg_right hx hr.le
      nlinarith [this]
    have n1 : 0 ≤ cH * p.1 := mul_nonneg (cnorm_nonneg _) hr.le
    have n2 : 0 ≤ cG * p.1 := mul_nonneg (cnorm_nonneg _) hr.le
    have n3 : 0 ≤ cV / (p.1 ^ 2 + p.2 ^ 2) * p.1 :=
      mul_nonneg (div_nonneg (cnorm_nonneg _) hs.le) hr.le
    refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hB0, ENNReal.ofReal_add (by positivity) n3, ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
  have hint : ∀ ι, ∫⁻ p in halfPlane, ENNReal.ofReal (-(D.labelDensity q v G H ι p * p.1))
      ≤ ENNReal.ofReal |B| * (3 * (∫⁻ p in halfPlane, aH ι p) + 3 * (∫⁻ p in halfPlane, aG ι p)
        + (∫⁻ p in halfPlane, aV ι p)) := by
    intro ι
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_halfPlane).mono
      fun p hp => hpt ι p hp)).trans (le_of_eq ?_)
    have m1 : AEMeasurable (fun p => 3 * aH ι p + 3 * aG ι p) (volume.restrict halfPlane) :=
      ((hmH ι).const_mul 3).add ((hmG ι).const_mul 3)
    have m2 : AEMeasurable (fun p => 3 * aH ι p) (volume.restrict halfPlane) := (hmH ι).const_mul 3
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' m1, lintegral_add_left' m2,
      lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
  refine (tsum_le_tsum hint).trans_lt ?_
  rw [ENNReal.tsum_mul_left, tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
    ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hHs, ENNReal.mul_lt_top (by simp) hGs⟩, hVs⟩)

theorem modeVel_inv_norm_smul (ι : ℤ × ℤ) (v : ℝ → Space → Space) (y : Space) :
    modeVel ι (fun σ x => ‖x‖⁻¹ • v σ x) 0 y = fun i => ((‖y‖⁻¹ : ℝ) : ℂ) * modeVel ι v 0 y i := by
  funext i
  unfold modeVel
  simp only [rot_norm, axialRot_smul_apply]
  exact modeAverage_const_mul ι _ (fun τ φ j => axialRot (-φ) (v (0 + τ) (axialRot φ y)) j) i

theorem cnormSq_const_mul {β : Type*} [Fintype β] (c : ℝ) (x : β → ℂ) :
    cnormSq (fun i => (c : ℂ) * x i) = c ^ 2 * cnormSq x := by
  unfold cnormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem norm_planePoint_sq (p : ℝ × ℝ) : ‖planePoint p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [TailBand.Internal.AngularPlane.planePoint_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, unitVector]

theorem velocity_inverse_sum_lt_top (m : ℕ) (hm : 1 ≤ m) {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) :
    ∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane, ENNReal.ofReal
      (cnormSq (modeVel (labelHarmonic m ι) v 0 (planePoint p)) / (p.1 ^ 2 + p.2 ^ 2) * p.1) < ⊤ := by
  have hX : AEStronglyMeasurable (fun z : ℝ × Space => ‖z.2‖⁻¹ • v z.1 z.2) volume :=
    (measurable_snd.norm.inv).aestronglyMeasurable.smul hv.measurable_velocity
  have hXp : IsTimePeriodic (fun σ x => ‖x‖⁻¹ • v σ x) := fun σ y => by
    simp only [hv.periodic_velocity σ y]
  have h := labelAmplitude_sum_le m hm (fun σ x => ‖x‖⁻¹ • v σ x) hX hXp
  have e : ∀ ι : ℤ × ℤ, ∀ p : ℝ × ℝ,
      cnormSq (modeVel (labelHarmonic m ι) (fun σ x => ‖x‖⁻¹ • v σ x) 0 (planePoint p))
        = cnormSq (modeVel (labelHarmonic m ι) v 0 (planePoint p)) / (p.1 ^ 2 + p.2 ^ 2) := by
    intro ι p
    rw [modeVel_inv_norm_smul, cnormSq_const_mul, inv_pow, ← div_eq_inv_mul, norm_planePoint_sq]
  simp only [e] at h
  have hL : periodLIntegral (fun σ y => ‖‖y‖⁻¹ • v σ y‖ ^ 2)
      = periodLIntegral (fun σ y => ‖v σ y‖ ^ 2 / ‖y‖ ^ 2) := by
    unfold periodLIntegral
    congr 1
    funext σ
    congr 1
    funext y
    dsimp only
    rw [norm_smul, norm_inv, norm_norm, mul_pow, inv_pow, div_eq_inv_mul]
  rw [hL] at h
  refine h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact (perturbation_inverseSquare Γ P v G H g hv).trans_lt
    (ENNReal.mul_lt_top (by simp) hv.gradient_finite)

theorem gradient_sum_lt_top (m : ℕ) (hm : 1 ≤ m) {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) :
    ∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane, ENNReal.ofReal
      (cnormSq (modeGrad (labelHarmonic m ι) G 0 (planePoint p)) * p.1) < ⊤ :=
  (labelGradAmplitude_sum_le m hm G hv.measurable_gradient hv.periodic_gradient).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.gradient_finite)

theorem secondDeriv_sum_lt_top (m : ℕ) (hm : 1 ≤ m) {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) :
    ∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane, ENNReal.ofReal
      (cnormSq (modeSecondDeriv (labelHarmonic m ι) H 0 (planePoint p)) * p.1) < ⊤ :=
  (labelSecondDerivAmplitude_sum_le m hm H hv.measurable_secondDeriv hv.periodic_secondDeriv).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((Coercive.perturbationSecondDerivBoundHolds_proof Γ P v G H g hv).trans_lt hv.sumSecondPartials_finite))

end Internal.FormNegative

/-- The negative part `formNeg` of the half plane form is finite for every perturbation, if the mode
coefficients have lower bounds. The hypotheses are an azimuthal order at least 1, the lower bounds
`CoefficientLowerBounds D cForm` of the mode coefficients, a given field with a weak second
derivative, and a parameter of the certificate. The proof splits `formNeg` into its two terms: the
sum over the labels is finite by `Breakdown.CertCell.Internal.FormNegative.modes_lt_top`, fed with
the three finite sums of the velocity, gradient and second derivative modes, and the stretch term is
finite by `Breakdown.CertCell.Internal.FormNegative.stretchNeg_lt_top`. -/
theorem formNegFinite : FormNegFiniteHolds := by
  intro k C nE nM D cForm B hm hCoef hW q hq v G H g hv
  obtain ⟨Bc, hBc⟩ := hCoef
  unfold CellLayerData.formNeg
  refine ENNReal.add_lt_top.2 ⟨?_, Internal.FormNegative.stretchNeg_lt_top _ hW hv⟩
  exact Internal.FormNegative.modes_lt_top (D.withFormCoercivity cForm) q Bc (fun ι p hp => hBc q hq ι p hp) hv
    (Internal.FormNegative.velocity_inverse_sum_lt_top _ hm hv)
    (Internal.FormNegative.gradient_sum_lt_top _ hm hv)
    (Internal.FormNegative.secondDeriv_sum_lt_top _ hm hv)


end CertCell

end Breakdown
