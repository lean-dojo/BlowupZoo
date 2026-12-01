/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeKeyTime
public import NavierStokes.Unforced.CertCell.ShapeKeyRotation
public import NavierStokes.Unforced.CertCell.ShapeKeyConj
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.GivenShape
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.Fourier.Series
public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.Topology.Continuity

/-!
# The modes of a shape field: the mode of a harmonic is the sum of its key vectors

The mode of a harmonic `ξ = (a, b)` of a field is its average over a period of time and a turn about
the axis against `e^{-i(2π a τ + b φ)}`. For a shape field,
`Breakdown.CertCell.GivenShape.fieldModeFormula` shows that `modeVel ξ (shapeInfoField P D) σ y` is
the sum of `keyVector P κ (D.amp κ) σ y` over the keys `κ` of `D` with harmonic `ξ`.
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` uses the formula, also as an input of
`Breakdown.CertCell.GivenShape.actuatorShape_of`.

## Motivation

The cell layer needs the modes in time and angle of the given field and of the actuators:
which harmonics occur, and what each mode is. For a field defined from shape data the
answer is explicit. This module proves it (`FieldModeFormula`). It serves the given field
and the actuators of the cell layer (question `unforced`).

## The idea

The mode of a harmonic `ξ = (a, b)` of a field is its average over one period of time and
one turn about the axis against `e^{-i(2π a τ + b φ)}`, the field being rotated back. For a
shape field, the rotated field at time `σ + τ` and angle `φ` is the real part of
`∑_κ e^{i(2π ν_κ τ + k_κ φ)} f_κ`, where `f_κ` is the key vector at `(σ, y)` and
`(ν_κ, k_κ)` is the harmonic of the key (`KeyTimeShift`, `KeyRotation`). The real part is
half the sum of the expression and its conjugate, and the conjugate of a key vector is the
key vector of the negative key (`KeyConjugate`). The integral over `[0, 1] × [0, 2π]` of a
wave `e^{i(2π a τ + b φ)}` is `2π` if `a = b = 0` and zero otherwise. So the mode of `ξ` is
half the sum of the `f_κ` over the keys with harmonic `ξ` plus half the same sum written
with the negative keys; the keys are closed under negation, and the two halves are equal.

## Main results

* **all** `Breakdown.CertCell.GivenShape.fieldModeFormula`: the proposition
  `FieldModeFormula`. For valid shape parameters `P`, valid time field data `D` and all
  `ξ`, `σ`, `y`, `modeVel ξ (shapeInfoField P D) σ y` is the sum of
  `keyVector P κ (D.amp κ) σ y` over `κ` in `keysOfHarmonic P.azimuthOrder D ξ`.
* **all** `Breakdown.CertCell.GivenShape.fieldModeFormula_of`: the same from `KeyTimeShift`,
  `KeyRotation` and `KeyConjugate`.
* **all** `Breakdown.CertCell.GivenShape.Internal.fieldModes_pointwise`: under the first two
  rules, component `i` of the field at `(σ + τ, axialRot φ y)` rotated back by `-φ` is the
  real part of `∑_κ fieldModesWave ν_κ k_κ τ φ · keyVector P κ (D.amp κ) σ y i`.
* **definition** `Breakdown.CertCell.GivenShape.Internal.fieldModesWave`:
  `fieldModesWave a b τ φ = e^{2πi a τ} e^{i b φ}`
  (`Breakdown.CertCell.GivenShape.Internal.fieldModesWave_split`).
* **general lemma** `PDE.Analysis.intervalIntegral_exp_int_mul_I_eq_ite` (in
  `PDE.Analysis.Fourier.Series`), `PDE.Analysis.integral_exp_two_pi_mul_int_mul_mul_I` (in
  `PDE.Analysis.Fourier.Series` and `PDE.Analysis.MeasureTheory.IntervalIntegral`),
  `Breakdown.CertCell.GivenShape.Internal.fieldModes_double_integral`: the integral of `e^{i b φ}`
  over `[0, 2π]` is `2π` for `b = 0` and zero otherwise; that of `e^{2πi a τ}` over `[0, 1]` is `1`
  for `a = 0` and zero otherwise; the double integral of a finite sum of waves keeps `2π` times the
  coefficients of the waves with `a = b = 0`.

The other 14 public declarations are steps: products and conjugates of waves, continuity
and integrability, rotation of sums, and the harmonic of a negative label.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.ShapeStatements`. The module
uses `Breakdown.CertCell.GivenShape.keyTimeShift_holds`,
`Breakdown.CertCell.GivenShape.keyRotation` and `Breakdown.CertCell.GivenShape.keyConjugate`
from `NavierStokes.Unforced.CertCell.ShapeKeyTime`,
`NavierStokes.Unforced.CertCell.ShapeKeyRotation` and
`NavierStokes.Unforced.CertCell.ShapeKeyConj`. `fieldModeFormula` is used by
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.

## What stays open

Nothing: the formula holds for all valid shape data.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

/-- The wave `e^{i(2π a τ + b φ)}` of two integers `a`, `b` at the time `τ` and the angle `φ`. It
factors as `e^{2πi a τ} e^{i b φ}` (`Breakdown.CertCell.GivenShape.Internal.fieldModesWave_split`).
-/
def fieldModesWave (a b : ℤ) (τ φ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (a : ℝ) * τ + (b : ℝ) * φ : ℝ) : ℂ) * Complex.I)

theorem fieldModesWave_split (a b : ℤ) (τ φ : ℝ) :
    fieldModesWave a b τ φ = Complex.exp (((2 * Real.pi * (a : ℝ) * τ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((((b : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
  unfold fieldModesWave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fieldModesWave_mul (a b a' b' : ℤ) (τ φ : ℝ) :
    fieldModesWave a b τ φ * fieldModesWave a' b' τ φ = fieldModesWave (a + a') (b + b') τ φ := by
  unfold fieldModesWave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fieldModesWave_conj (a b : ℤ) (τ φ : ℝ) :
    starRingEnd ℂ (fieldModesWave a b τ φ) = fieldModesWave (-a) (-b) τ φ := by
  unfold fieldModesWave
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem fieldModesWave_continuous (a b : ℤ) (τ : ℝ) : Continuous (fun φ => fieldModesWave a b τ φ) := by
  unfold fieldModesWave
  fun_prop

theorem fieldModesWave_intervalIntegrable (c : ℂ) (a b : ℤ) (τ : ℝ) :
    IntervalIntegrable (fun φ => c * fieldModesWave a b τ φ) volume 0 (2 * Real.pi) :=
  (continuous_const.mul (fieldModesWave_continuous a b τ)).intervalIntegrable _ _

theorem fieldModes_inner_integral (a b : ℤ) (τ : ℝ) (c : ℂ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), c * fieldModesWave a b τ φ =
      (c * if b = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) *
        Complex.exp (((2 * Real.pi * (a : ℝ) * τ : ℝ) : ℂ) * Complex.I) := by
  simp_rw [fieldModesWave_split]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I_eq_ite]
  ring

theorem fieldModes_double_integral {ι : Type*} (s : Finset ι) (c d : ι → ℂ) (a b a' b' : ι → ℤ) :
    ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∑ i ∈ s, (c i * fieldModesWave (a i) (b i) τ φ + d i * fieldModesWave (a' i) (b' i) τ φ) =
      ∑ i ∈ s, ((if a i = 0 ∧ b i = 0 then ((2 * Real.pi : ℝ) : ℂ) * c i else 0) +
        (if a' i = 0 ∧ b' i = 0 then ((2 * Real.pi : ℝ) : ℂ) * d i else 0)) := by
  have hin : ∀ τ : ℝ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∑ i ∈ s, (c i * fieldModesWave (a i) (b i) τ φ + d i * fieldModesWave (a' i) (b' i) τ φ) =
      ∑ i ∈ s, ((c i * if b i = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) *
          Complex.exp (((2 * Real.pi * (a i : ℝ) * τ : ℝ) : ℂ) * Complex.I) +
        (d i * if b' i = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) *
          Complex.exp (((2 * Real.pi * (a' i : ℝ) * τ : ℝ) : ℂ) * Complex.I)) := by
    intro τ
    rw [intervalIntegral.integral_finsetSum (f := fun i φ =>
      c i * fieldModesWave (a i) (b i) τ φ + d i * fieldModesWave (a' i) (b' i) τ φ) fun i _ =>
      ((continuous_const.mul (fieldModesWave_continuous _ _ τ)).add
        (continuous_const.mul (fieldModesWave_continuous _ _ τ))).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_add (fieldModesWave_intervalIntegrable _ _ _ τ)
      (fieldModesWave_intervalIntegrable _ _ _ τ),
      fieldModes_inner_integral, fieldModes_inner_integral]
  rw [intervalIntegral.integral_congr fun τ _ => hin τ]
  rw [intervalIntegral.integral_finsetSum (f := fun i τ =>
    (c i * if b i = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) *
      Complex.exp (((2 * Real.pi * (a i : ℝ) * τ : ℝ) : ℂ) * Complex.I) +
    (d i * if b' i = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) *
      Complex.exp (((2 * Real.pi * (a' i : ℝ) * τ : ℝ) : ℂ) * Complex.I)) fun i _ =>
    ((continuous_const.mul (continuous_cexp_two_pi_int_mul_I _)).add
      (continuous_const.mul (continuous_cexp_two_pi_int_mul_I _))).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_add (intervalIntegrable_const_mul_exp_two_pi_int _ _)
    (intervalIntegrable_const_mul_exp_two_pi_int _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_two_pi_mul_int_mul_mul_I, integral_exp_two_pi_mul_int_mul_mul_I, mul_ite_mul_ite_eq_ite_and, mul_ite_mul_ite_eq_ite_and]

theorem fieldModes_rotate_mul (φ : ℝ) (c : ℂ) (u : Fin 3 → ℂ) :
    rotateVec φ (fun j => c * u j) = fun j => c * rotateVec φ u j := by
  funext j
  fin_cases j <;> simp [rotateVec] <;> ring

theorem fieldModes_rotate_sum {ι : Type*} (φ : ℝ) (s : Finset ι) (f : ι → Fin 3 → ℂ) :
    rotateVec φ (fun j => ∑ κ ∈ s, f κ j) = ∑ κ ∈ s, rotateVec φ (f κ) := by
  funext j
  rw [Finset.sum_apply]
  fin_cases j <;> simp [rotateVec, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem fieldModes_unrotate_re (φ : ℝ) (u : Fin 3 → ℂ) (i : Fin 3) :
    axialRot (-φ) (realPartVec (rotateVec φ u)) i = (u i).re := by
  have h0 : axialRot (-φ) (realPartVec (rotateVec φ u)) 0 = (u 0).re := by
    rw [rot_coord0, realPartVec_apply, realPartVec_apply]
    simp only [rotateVec, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sub_re, Complex.add_re,
      Complex.re_ofReal_mul, Real.cos_neg, Real.sin_neg]
    linear_combination (u 0).re * Real.sin_sq_add_cos_sq φ
  have h1 : axialRot (-φ) (realPartVec (rotateVec φ u)) 1 = (u 1).re := by
    rw [rot_coord1, realPartVec_apply, realPartVec_apply]
    simp only [rotateVec, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sub_re, Complex.add_re,
      Complex.re_ofReal_mul, Real.cos_neg, Real.sin_neg]
    linear_combination (u 1).re * Real.sin_sq_add_cos_sq φ
  have h2 : axialRot (-φ) (realPartVec (rotateVec φ u)) 2 = (u 2).re := by
    rw [rot_coord2, realPartVec_apply]
    rfl
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- If `KeyTimeShift` and `KeyRotation` hold, a shape field rotated back by `-φ` is the real part of
a sum of waves times key vectors. Precisely, for valid time field data `D`, component `i` of
`axialRot (-φ) (shapeInfoField P D (σ + τ) (axialRot φ y))` is the real part of `∑ κ ∈ D.keys,
fieldModesWave (labelTime κ.label) (labelAzimuth P.azimuthOrder κ.label) τ φ * keyVector P κ (D.amp
κ) σ y i`. -/
theorem fieldModes_pointwise (hT : KeyTimeShift) (hR : KeyRotation) (P : ShapeParams) (D : TimeFieldData)
    (hD : IsTimeFieldData D) (σ τ φ : ℝ) (y : Space) (i : Fin 3) :
    ((axialRot (-φ) (shapeInfoField P D (σ + τ) (axialRot φ y)) i : ℝ) : ℂ) =
      (((∑ κ ∈ D.keys, fieldModesWave (labelTime κ.label) (labelAzimuth P.azimuthOrder κ.label) τ φ *
        keyVector P κ (D.amp κ) σ y i).re : ℝ) : ℂ) := by
  have hk : ∀ κ ∈ D.keys, keyVector P κ (D.amp κ) (σ + τ) (axialRot φ y) =
      rotateVec φ (fun j => fieldModesWave (labelTime κ.label) (labelAzimuth P.azimuthOrder κ.label) τ φ *
        keyVector P κ (D.amp κ) σ y j) := by
    intro κ hκ
    rw [hR P D κ (σ + τ) φ y hD hκ, hT P κ (D.amp κ) σ τ y, fieldModes_rotate_mul, fieldModes_rotate_mul,
      fieldModesWave_split]
    funext j
    ring
  have hc : complexField P D (σ + τ) (axialRot φ y) =
      rotateVec φ (fun j => ∑ κ ∈ D.keys,
        fieldModesWave (labelTime κ.label) (labelAzimuth P.azimuthOrder κ.label) τ φ *
          keyVector P κ (D.amp κ) σ y j) := by
    rw [fieldModes_rotate_sum φ D.keys (fun κ j =>
      fieldModesWave (labelTime κ.label) (labelAzimuth P.azimuthOrder κ.label) τ φ *
        keyVector P κ (D.amp κ) σ y j)]
    unfold complexField
    exact Finset.sum_congr rfl hk
  show ((axialRot (-φ) (realPartVec (complexField P D (σ + τ) (axialRot φ y))) i : ℝ) : ℂ) = _
  rw [hc, fieldModes_unrotate_re]

end Internal

open Internal in
/-- The mode of a harmonic of a shape field is the sum of its key vectors, given three key rules.
The rules are `KeyTimeShift`, `KeyRotation` and `KeyConjugate`, and the conclusion is
`FieldModeFormula`. The proof writes the rotated field as the real part of a sum of waves times key
vectors (`fieldModes_pointwise`), hence as half that sum plus half its conjugate, integrates with
`fieldModes_double_integral`, which keeps the keys of harmonic `ξ` and the conjugates of those of
harmonic `-ξ`, and identifies the two halves through `negKey` and `KeyConjugate`. -/
theorem fieldModeFormula_of (hT : KeyTimeShift) (hR : KeyRotation) (hC : KeyConjugate) : FieldModeFormula := by
  intro P D _ hD ξ σ y
  funext i
  rw [Finset.sum_apply]
  unfold keysOfHarmonic
  rw [Finset.sum_filter]
  set m := P.azimuthOrder with hm
  have hpt : ∀ τ φ : ℝ, Complex.exp (-(((2 * Real.pi * (ξ.1 : ℝ) * τ + (ξ.2 : ℝ) * φ : ℝ) : ℂ) * Complex.I)) *
      ((axialRot (-φ) (shapeInfoField P D (σ + τ) (axialRot φ y)) i : ℝ) : ℂ) =
      ∑ κ ∈ D.keys, ((keyVector P κ (D.amp κ) σ y i / 2) *
          fieldModesWave (labelTime κ.label - ξ.1) (labelAzimuth m κ.label - ξ.2) τ φ +
        (starRingEnd ℂ (keyVector P κ (D.amp κ) σ y i) / 2) *
          fieldModesWave (-labelTime κ.label - ξ.1) (-labelAzimuth m κ.label - ξ.2) τ φ) := by
    intro τ φ
    rw [fieldModes_pointwise hT hR P D hD σ τ φ y i, Complex.re_eq_add_conj, map_sum]
    have e0 : Complex.exp (-(((2 * Real.pi * (ξ.1 : ℝ) * τ + (ξ.2 : ℝ) * φ : ℝ) : ℂ) * Complex.I)) =
        fieldModesWave (-ξ.1) (-ξ.2) τ φ := by
      unfold fieldModesWave
      congr 1
      push_cast
      ring
    rw [e0, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_mul, fieldModesWave_conj,
      show labelTime κ.label - ξ.1 = -ξ.1 + labelTime κ.label by ring,
      show labelAzimuth m κ.label - ξ.2 = -ξ.2 + labelAzimuth m κ.label by ring,
      show -labelTime κ.label - ξ.1 = -ξ.1 + -labelTime κ.label by ring,
      show -labelAzimuth m κ.label - ξ.2 = -ξ.2 + -labelAzimuth m κ.label by ring,
      ← fieldModesWave_mul, ← fieldModesWave_mul]
    ring
  have hmv : modeVel ξ (shapeInfoField P D) σ y i = (1 / (2 * Real.pi) : ℂ) *
      ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(((2 * Real.pi * (ξ.1 : ℝ) * τ + (ξ.2 : ℝ) * φ : ℝ) : ℂ) * Complex.I)) *
          ((axialRot (-φ) (shapeInfoField P D (σ + τ) (axialRot φ y)) i : ℝ) : ℂ) := rfl
  rw [hmv, intervalIntegral.integral_congr fun τ _ =>
    intervalIntegral.integral_congr fun φ _ => hpt τ φ, fieldModes_double_integral]
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hsplit : ∀ κ : FieldKey, (1 / (2 * Real.pi) : ℂ) *
      ((if labelTime κ.label - ξ.1 = 0 ∧ labelAzimuth m κ.label - ξ.2 = 0 then
          ((2 * Real.pi : ℝ) : ℂ) * (keyVector P κ (D.amp κ) σ y i / 2) else 0) +
        (if -labelTime κ.label - ξ.1 = 0 ∧ -labelAzimuth m κ.label - ξ.2 = 0 then
          ((2 * Real.pi : ℝ) : ℂ) * (starRingEnd ℂ (keyVector P κ (D.amp κ) σ y i) / 2) else 0)) =
      (if labelHarmonic m κ.label = ξ then keyVector P κ (D.amp κ) σ y i / 2 else 0) +
        (if labelHarmonic m κ.label = -ξ then starRingEnd ℂ (keyVector P κ (D.amp κ) σ y i) / 2 else 0) := by
    intro κ
    have hc1 : (labelTime κ.label - ξ.1 = 0 ∧ labelAzimuth m κ.label - ξ.2 = 0) ↔
        labelHarmonic m κ.label = ξ := by
      rw [Prod.ext_iff]
      simp only [labelHarmonic, sub_eq_zero]
    have hc2 : (-labelTime κ.label - ξ.1 = 0 ∧ -labelAzimuth m κ.label - ξ.2 = 0) ↔
        labelHarmonic m κ.label = -ξ := by
      rw [Prod.ext_iff]
      simp only [labelHarmonic, Prod.fst_neg, Prod.snd_neg]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
    have key : (1 / (2 * Real.pi) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
      push_cast
      have hπ' : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hπ
      field_simp
    have hfac : ∀ (p q : Prop) [Decidable p] [Decidable q] (u v : ℂ),
        (1 / (2 * Real.pi) : ℂ) * ((if p then ((2 * Real.pi : ℝ) : ℂ) * u else 0) +
          (if q then ((2 * Real.pi : ℝ) : ℂ) * v else 0)) =
        ((1 / (2 * Real.pi) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) * ((if p then u else 0) + (if q then v else 0)) := by
      intro p q _ _ u v
      split_ifs <;> ring
    rw [hfac, key, one_mul]
    simp only [hc1, hc2]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun κ _ => hsplit κ, Finset.sum_add_distrib]
  have hneg : ∑ κ ∈ D.keys,
      (if labelHarmonic m κ.label = -ξ then starRingEnd ℂ (keyVector P κ (D.amp κ) σ y i) / 2 else 0) =
      ∑ κ ∈ D.keys, (if labelHarmonic m κ.label = ξ then keyVector P κ (D.amp κ) σ y i / 2 else 0) := by
    refine Finset.sum_nbij' FieldKey.negKey FieldKey.negKey (fun κ hκ => (hD.keys_neg κ).1 hκ)
      (fun κ hκ => (hD.keys_neg κ).1 hκ) (fun κ _ => negKey_negKey κ)
      (fun κ _ => negKey_negKey κ) fun κ hκ => ?_
    have hv := congrFun (hC P D κ σ y hD hκ) i
    have hl : labelHarmonic m κ.negKey.label = -labelHarmonic m κ.label := labelHarmonic_neg m κ.label
    rw [hv, hl]
    by_cases h : labelHarmonic m κ.label = -ξ
    · rw [ite_eq_left h, ite_eq_left (by rw [h, neg_neg])]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [← h', neg_neg])]
  rw [hneg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun κ _ => ?_
  split_ifs <;> ring

/-- The mode of a harmonic of a shape field is the sum of the key vectors with that harmonic. This
is `FieldModeFormula`: for valid shape parameters `P`, valid time field data `D` and all `ξ`, `σ`,
`y`, `modeVel ξ (shapeInfoField P D) σ y = ∑ κ ∈ keysOfHarmonic P.azimuthOrder D ξ, keyVector P κ
(D.amp κ) σ y`. The proof is `fieldModeFormula_of` applied to `keyTimeShift_holds`, `keyRotation`
and `keyConjugate`. -/
theorem fieldModeFormula : FieldModeFormula :=
  fieldModeFormula_of keyTimeShift_holds keyRotation keyConjugate

end GivenShape

end CertCell

end Breakdown
