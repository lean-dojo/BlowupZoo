/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeSplineConj
public import NavierStokes.Unforced.CertCell.ShapeSplineAgree
import PDE.Analysis.Complex.Numbers

/-!
# The key field of the negative key is the complex conjugate

A shape field is the real part of a sum of complex key fields, and the keys come in conjugate pairs.
`Breakdown.CertCell.GivenShape.keyConjugate` proves `KeyConjugate`: for valid field data `D` and a
key `κ` of `D`, `keyVector P κ.negKey (D.amp κ.negKey) σ y` is the conjugate of
`keyVector P κ (D.amp κ) σ y`. The negative key has the conjugate phase, and `IsTimeFieldData` says
that its amplitude splines agree with the conjugates of those of `κ`.
`Breakdown.CertCell.GivenShape.fieldModeFormula` in `NavierStokes.Unforced.CertCell.ShapeFieldModes`
uses it for the mode formula.

## Motivation

The model profile is the real part of a sum of complex key fields. To read off its Fourier
modes in time and in the angle, one needs to know that the keys come in conjugate pairs: the
field of the key `-κ` is the conjugate of the field of `κ`. This module proves it. It serves
the shape step of the cell layer (question `unforced`), namely the formula for the modes of the
given field.

## The idea

A key `κ` has a label `ι` in `ℤ × ℤ` and a phase index `j`. Its field is
`keyVector = keyPhase · (R₀ r̂ + R₁ p̂ + R₂ â)`: a phase `exp(i(2π T σ + k θ + j Φ(‖y‖²)))`, with
time frequency `T = labelTime ι` and angular wavenumber `k = labelAzimuth m ι`, times reduced
components `R = reducedComps` in a real frame. The components are functions of the chart
coordinates `t = ‖y‖ / (‖y‖ + L)` and `x = y₂ / ‖y‖`, built from the amplitude splines. The
negative key has `-ι` and `-j`, so `T` and `k` change sign and the phase is conjugated. Valid
field data (`IsTimeFieldData`) say that the amplitude splines of `-κ` agree with the conjugate
splines of `κ` and that the orders are equal. Conjugation commutes with the derivatives in `t`
and `x`, with the operator `shiftedScale` when `j` changes sign, and fixes the real weights. So
the reduced components of `-κ` are the conjugates of those of `κ`, and the frame is real.

## Main results

* **all** `Breakdown.CertCell.GivenShape.keyConjugate`: the proposition `KeyConjugate`. For all
  shape parameters `P`, all valid field data `D` and every key `κ` in `D.keys`,
  `keyVector P κ.negKey (D.amp κ.negKey) σ y` is the componentwise conjugate of
  `keyVector P κ (D.amp κ) σ y`, at every time `σ` and point `y`.
* **all** `Breakdown.CertCell.GivenShape.Internal.conjKey_reducedComps`: if the splines of the
  amplitude `B` take the conjugate values of those of `A`, with the same orders and the
  conjugate axis coefficient, then `reducedComps P κ.negKey B t x` is the conjugate of
  `reducedComps P κ A t x`.
* **all** `Breakdown.CertCell.GivenShape.Internal.conjKey_keyPhase`:
  `keyPhase P κ.negKey σ y` is the conjugate of `keyPhase P κ σ y`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.conjKey_shiftedScale`: `shiftedScale`
  with the index `-j`, applied to the conjugate of `f`, is the conjugate of `shiftedScale` with the
  index `j` applied to `f`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.conjKey_evalHalf`: the conjugate spline
  takes the conjugate values.

And 6 further lemmas: conjugation commutes with `deriv`, `radialScale` and `heightDeriv`; the
weight `weightPoly` is real; `labelTime` and `labelAzimuth` are odd in the label.

## Relations

The module uses `PDE.Analysis.eval_real_map_conj` of
`NavierStokes.Unforced.CertCell.ShapeSplineConj` and
`Breakdown.CertCell.GivenShape.Internal.evalHalf_of_agrees` of
`NavierStokes.Unforced.CertCell.ShapeSplineAgree`. The theorem `keyConjugate` is the field
`key_conjugate` of `Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`, and
`NavierStokes.Unforced.CertCell.ShapeFieldModes` uses it for the mode formula.

## What stays open

Nothing: the identity is proved for all valid field data. That the amplitudes of `-κ` are the
conjugates of those of `κ` is part of `IsTimeFieldData`.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline radialScale heightDeriv weightPoly)

namespace Internal

theorem conjKey_deriv (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun y => starRingEnd ℂ (f y)) x = starRingEnd ℂ (deriv f x) := by
  change fderiv ℝ (fun y => star (f y)) x 1 = star (fderiv ℝ f x 1)
  rw [fderiv_star]
  rfl

theorem conjKey_radialScale (f : ℝ → ℝ → ℂ) (t x : ℝ) :
    radialScale (fun t' x' => starRingEnd ℂ (f t' x')) t x = starRingEnd ℂ (radialScale f t x) := by
  unfold radialScale
  rw [conjKey_deriv (fun t' => f t' x) t, map_mul, Complex.conj_ofReal]

theorem conjKey_heightDeriv (f : ℝ → ℝ → ℂ) (t x : ℝ) :
    heightDeriv (fun t' x' => starRingEnd ℂ (f t' x')) t x = starRingEnd ℂ (heightDeriv f t x) :=
  conjKey_deriv (fun x' => f t x') x

/-- `shiftedScale` with the index `-j`, applied to the conjugate of `f`, is the conjugate of
`shiftedScale` with the index `j` applied to `f`. -/
theorem conjKey_shiftedScale (P : ShapeParams) (j : ℤ) (f : ℝ → ℝ → ℂ) (t x : ℝ) :
    shiftedScale P (-j) (fun t' x' => starRingEnd ℂ (f t' x')) t x =
      starRingEnd ℂ (shiftedScale P j f t x) := by
  unfold shiftedScale
  rw [conjKey_radialScale]
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem conjKey_weightPoly (a b : ℕ) (t : ℝ) : starRingEnd ℂ (weightPoly a b t) = weightPoly a b t := by
  unfold weightPoly
  exact Complex.conj_ofReal _

theorem conjKey_labelAzimuth (m : ℕ) (ι : ℤ × ℤ) : labelAzimuth m (-ι) = -labelAzimuth m ι := by
  unfold labelAzimuth
  simp only [Prod.fst_neg]
  ring

/-- `keyPhase P κ.negKey σ y` is the conjugate of `keyPhase P κ σ y`. -/
theorem conjKey_keyPhase (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y : Space) :
    keyPhase P κ.negKey σ y = starRingEnd ℂ (keyPhase P κ σ y) := by
  unfold keyPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [FieldKey.negKey, labelTime_neg, conjKey_labelAzimuth, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring

/-- The conjugate spline takes the conjugate values. -/
theorem conjKey_evalHalf (S : Spline) (t x : ℝ) :
    S.conj.evalHalf t x = starRingEnd ℂ (S.evalHalf t x) :=
  eval_real_map_conj t x _

/-- If the splines of the amplitude `B` take the conjugate values of those of `A`,
`reducedComps P κ.negKey B t x` is the conjugate of `reducedComps P κ A t x`. The high orders of `A`
and `B` must be equal. If `κ.label.1 ≠ 0` the hypothesis is on the splines `radial` and `polar`,
with equal low orders, and if `κ.label.1 = 0` on the splines `stream` and `swirl`, with conjugate
axis coefficients. -/
theorem conjKey_reducedComps (P : ShapeParams) (κ : FieldKey) (A B : KeyAmp)
    (h1 : κ.label.1 ≠ 0 → (∀ t x, B.radial.evalHalf t x = starRingEnd ℂ (A.radial.evalHalf t x)) ∧
      (∀ t x, B.polar.evalHalf t x = starRingEnd ℂ (A.polar.evalHalf t x)) ∧ B.lowOrder = A.lowOrder)
    (h2 : κ.label.1 = 0 → (∀ t x, B.stream.evalHalf t x = starRingEnd ℂ (A.stream.evalHalf t x)) ∧
      (∀ t x, B.swirl.evalHalf t x = starRingEnd ℂ (A.swirl.evalHalf t x)) ∧
        B.axisCoef = starRingEnd ℂ A.axisCoef)
    (hh : B.highOrder = A.highOrder) (t x : ℝ) :
    reducedComps P κ.negKey B t x = fun i => starRingEnd ℂ (reducedComps P κ A t x i) := by
  have hlab : κ.negKey.label.1 = -κ.label.1 := rfl
  have hj : κ.negKey.phaseIndex = -κ.phaseIndex := rfl
  by_cases h0 : κ.label.1 = 0
  · obtain ⟨hs, hw, ha⟩ := h2 h0
    have hn : κ.negKey.label.1 = 0 := by rw [hlab, h0, neg_zero]
    have hsv : ∀ t' x', streamValue P B t' x' = starRingEnd ℂ (streamValue P A t' x') := by
      intro t' x'
      simp only [streamValue, hs, ha, map_add, map_mul, Complex.conj_ofReal]
    have hq : (fun t' x' => polarFactor x' * streamValue P B t' x') =
        fun t' x' => starRingEnd ℂ (polarFactor x' * streamValue P A t' x') := by
      funext t' x'
      rw [hsv, map_mul]
      unfold polarFactor
      rw [Complex.conj_ofReal]
    have hp : (fun t' x' => weightPoly 1 B.highOrder t' * streamValue P B t' x') =
        fun t' x' => starRingEnd ℂ (weightPoly 1 A.highOrder t' * streamValue P A t' x') := by
      funext t' x'
      rw [hsv, map_mul, conjKey_weightPoly, hh]
    funext i
    simp only [reducedComps, ite_eq_left h0, ite_eq_left hn]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [hq, conjKey_heightDeriv, hh, map_neg, map_mul, conjKey_weightPoly]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hp, hj, conjKey_shiftedScale, hsv, hh, map_neg, map_add, map_mul, map_mul, conjKey_weightPoly,
        map_ofNat]
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [hw, hh, map_mul, conjKey_weightPoly]
  · obtain ⟨hr, hpo, hl⟩ := h1 h0
    have hn : ¬ κ.negKey.label.1 = 0 := by rw [hlab]; exact neg_ne_zero.mpr h0
    have hur : (fun t' x' => weightPoly B.lowOrder B.highOrder t' * axisFactor x' * B.radial.evalHalf t' x') =
        fun t' x' => starRingEnd ℂ (weightPoly A.lowOrder A.highOrder t' * axisFactor x' *
          A.radial.evalHalf t' x') := by
      funext t' x'
      rw [hr, hl, hh, map_mul, map_mul, conjKey_weightPoly]
      unfold axisFactor
      rw [Complex.conj_ofReal]
    have hut : (fun t' x' => polarFactor x' *
        (weightPoly B.lowOrder B.highOrder t' * axisFactor x' * B.polar.evalHalf t' x')) =
        fun t' x' => starRingEnd ℂ (polarFactor x' *
          (weightPoly A.lowOrder A.highOrder t' * axisFactor x' * A.polar.evalHalf t' x')) := by
      funext t' x'
      rw [hpo, hl, hh, map_mul, map_mul, map_mul, conjKey_weightPoly]
      unfold axisFactor polarFactor
      rw [Complex.conj_ofReal, Complex.conj_ofReal]
    have hk : (labelAzimuth P.azimuthOrder κ.negKey.label : ℂ) =
        -(labelAzimuth P.azimuthOrder κ.label : ℂ) := by
      rw [show κ.negKey.label = -κ.label from rfl, conjKey_labelAzimuth]
      push_cast
      ring
    funext i
    simp only [reducedComps, ite_eq_right h0, ite_eq_right hn]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact congrFun (congrFun hur t) x
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hpo, hl, hh, map_mul, map_mul, conjKey_weightPoly]
      unfold axisFactor
      rw [Complex.conj_ofReal]
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [hur, hut, hj, conjKey_shiftedScale, conjKey_heightDeriv, hk]
      have hur' := congrFun (congrFun hur t) x
      rw [hur']
      simp only [map_mul, map_sub, map_add, map_div₀, Complex.conj_I, map_intCast, map_ofNat]
      ring

end Internal

open Internal in
/-- The proposition `KeyConjugate`. For all shape parameters `P`, all valid field data `D` and every
key `κ` in `D.keys`, `keyVector P κ.negKey (D.amp κ.negKey) σ y` is the componentwise conjugate of
`keyVector P κ (D.amp κ) σ y`, at every time `σ` and point `y`. -/
theorem keyConjugate : KeyConjugate := by
  intro P D κ σ y hD hκ
  have hnκ : κ.negKey ∈ D.keys := (hD.keys_neg κ).1 hκ
  have hlab : κ.negKey.label.1 = -κ.label.1 := rfl
  have h1 : κ.label.1 ≠ 0 →
      (∀ t x, (D.amp κ.negKey).radial.evalHalf t x = starRingEnd ℂ ((D.amp κ).radial.evalHalf t x)) ∧
      (∀ t x, (D.amp κ.negKey).polar.evalHalf t x = starRingEnd ℂ ((D.amp κ).polar.evalHalf t x)) ∧
        (D.amp κ.negKey).lowOrder = (D.amp κ).lowOrder := by
    intro h0
    have hn : κ.negKey.label.1 ≠ 0 := by rw [hlab]; exact neg_ne_zero.mpr h0
    refine ⟨fun t x => ?_, fun t x => ?_, (hD.neg_orders κ hκ).1⟩
    · rw [evalHalf_of_agrees (hD.neg_radial κ hκ h0) (hD.radial_class _ hnκ hn).mesh, conjKey_evalHalf]
    · rw [evalHalf_of_agrees (hD.neg_polar κ hκ h0) (hD.polar_class _ hnκ hn).mesh, conjKey_evalHalf]
  have h2 : κ.label.1 = 0 →
      (∀ t x, (D.amp κ.negKey).stream.evalHalf t x = starRingEnd ℂ ((D.amp κ).stream.evalHalf t x)) ∧
      (∀ t x, (D.amp κ.negKey).swirl.evalHalf t x = starRingEnd ℂ ((D.amp κ).swirl.evalHalf t x)) ∧
        (D.amp κ.negKey).axisCoef = starRingEnd ℂ (D.amp κ).axisCoef := by
    intro h0
    have hn : κ.negKey.label.1 = 0 := by rw [hlab, h0, neg_zero]
    refine ⟨fun t x => ?_, fun t x => ?_, hD.neg_axisCoef κ hκ h0⟩
    · rw [evalHalf_of_agrees (hD.neg_stream κ hκ h0) (hD.stream_class _ hnκ hn).mesh, conjKey_evalHalf]
    · rw [evalHalf_of_agrees (hD.neg_swirl κ hκ h0) (hD.swirl_class _ hnκ hn).mesh, conjKey_evalHalf]
  have hc := conjKey_reducedComps P κ (D.amp κ) (D.amp κ.negKey) h1 h2 (hD.neg_orders κ hκ).2
  funext i
  simp only [keyVector, conjKey_keyPhase, hc, map_mul, map_add, Complex.conj_ofReal]

end GivenShape

end CertCell

end Breakdown
