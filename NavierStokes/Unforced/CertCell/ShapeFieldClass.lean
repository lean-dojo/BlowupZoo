/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeKeyRotation
public import NavierStokes.Unforced.CertCell.ShapeKeyTime
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.GivenShape
import PDE.Analysis.Complex.Exponential

/-!
# A shape field commutes with the flip and with the rotations of its symmetry class

The cell layer works with fields that commute with the flip, with the rotation by `2π/m` about the
axis, and with the shift by half a period combined with the rotation by `π/m`.
`Breakdown.CertCell.GivenShape.fieldClassInvariant_of_keyFlip` shows that every field of valid shape
data is of this kind, `FieldClassInvariant`, if the flip rule `KeyFlip` for key vectors holds. The
rotation rules hold because the phase `e^{i(2π ν τ + k φ)}` of a key of harmonic `(ν, k)` is then
one. `Breakdown.CertCell.GivenShape.fieldClassInvariant_holds` in
`NavierStokes.Unforced.CertCell.ShapeFieldClassClosed` applies it to the proof of `KeyFlip`.

## Motivation

The cell layer works with fields of one symmetry class: invariant under the flip, under
the rotation by `2π/m` about the axis, and under the shift by half a period combined with
the rotation by `π/m`. This module proves that every field defined from valid shape data
is in this class (`FieldClassInvariant`). It serves the given field and the actuators of
the cell layer (question `unforced`).

## The idea

A key vector at time `σ + τ` and at the point rotated by `φ` is the rotated key vector
times the phase `e^{i(2π ν τ + k φ)}`, where `ν = labelTime` and `k = labelAzimuth` of the
label (`KeyTimeShift`, `KeyRotation`). For a label `(n, j)` one has `ν = 2j - n` and
`k = n m`. With `τ = 1/2`, `φ = π/m` the angle is `2π j`, and with `τ = 0`, `φ = 2π/m` it
is `2π n`; in both cases the phase is one. Summing over the keys gives the two rotation
rules for the complex field, and the real part commutes with rotations. For the flip,
`KeyFlip` says that the key vector of the flipped key at the flipped point is the flipped
key vector; the keys are closed under the flip, so the sum over keys is mapped to itself.

## Main results

* **all** `Breakdown.CertCell.GivenShape.fieldClassInvariant_of_keyFlip`: `KeyFlip` gives
  `FieldClassInvariant`: for valid shape parameters `P` and valid time field data `D`,
  `shapeInfoField P D` commutes with the flip, with the half period shift combined with the
  rotation by `π/P.azimuthOrder`, and with the rotation by `2π/P.azimuthOrder`.
* **all** `Breakdown.CertCell.GivenShape.fieldClassInvariant_of`: the same from
  `KeyRotation`, `KeyFlip` and `KeyTimeShift`.
* **all** `Breakdown.CertCell.GivenShape.Internal.complexField_flip`,
  `Breakdown.CertCell.GivenShape.Internal.complexField_turn`: the flip rule for
  `complexField P D`, and the rule
  `complexField P D (σ + τ) (axialRot φ y) = rotateVec φ (complexField P D σ y)` when
  `2π ν τ + k φ` is a multiple of `2π` for every key.
* **general lemma** `Breakdown.CertCell.GivenShape.realPartVec_flipVec` (in
  `NavierStokes.Unforced.CertCell.ShapeDefs`),
  `Breakdown.CertCell.GivenShape.Internal.realPartVec_rotateVec`: the real part of a flipped
  (rotated) complex vector is the flipped (rotated) real part.

There are 6 further public declarations.

## Relations

The statements are defined in `NavierStokes.Unforced.CertCell.ShapeStatements`. The module
uses `Breakdown.CertCell.GivenShape.keyRotation` of
`NavierStokes.Unforced.CertCell.ShapeKeyRotation` and
`Breakdown.CertCell.GivenShape.keyTimeShift_holds` of
`NavierStokes.Unforced.CertCell.ShapeKeyTime`. The first theorem is used by
`NavierStokes.Unforced.CertCell.ShapeFieldClassClosed`.

## What stays open

`KeyFlip` is a hypothesis here; `NavierStokes.Unforced.CertCell.ShapeKeyFlip` proves it.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

theorem realPartVec_coord (w : Fin 3 → ℂ) (i : Fin 3) : realPartVec w i = (w i).re := rfl

theorem realPartVec_rotateVec (φ : ℝ) (w : Fin 3 → ℂ) :
    realPartVec (rotateVec φ w) = axialRot φ (realPartVec w) := by
  ext i
  fin_cases i <;> simp [realPartVec_coord, rotateVec, axialRot, unitVector, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem flipVec_sum {α : Type*} (s : Finset α) (v : α → Fin 3 → ℂ) :
    flipVec (∑ a ∈ s, v a) = ∑ a ∈ s, flipVec (v a) := by
  funext i
  fin_cases i <;> simp [flipVec, Finset.sum_apply]

theorem rotateVec_sum {α : Type*} (φ : ℝ) (s : Finset α) (v : α → Fin 3 → ℂ) :
    rotateVec φ (∑ a ∈ s, v a) = ∑ a ∈ s, rotateVec φ (v a) := by
  funext i
  fin_cases i <;>
    simp [rotateVec, Finset.sum_apply, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem complexField_flip (hflip : KeyFlip) (P : ShapeParams) (D : TimeFieldData) (hD : IsTimeFieldData D)
    (σ : ℝ) (y : Space) : complexField P D σ (flipPoint y) = flipVec (complexField P D σ y) := by
  unfold complexField
  rw [flipVec_sum]
  refine Finset.sum_nbij' FieldKey.flipKey FieldKey.flipKey ?_ ?_ ?_ ?_ ?_
  · intro κ hκ
    exact (hD.keys_flip κ).1 hκ
  · intro κ hκ
    exact (hD.keys_flip κ).1 hκ
  · intro κ _
    exact flipKey_flipKey κ
  · intro κ _
    exact flipKey_flipKey κ
  · intro κ hκ
    have h := hflip P D κ.flipKey σ y hD ((hD.keys_flip κ).1 hκ)
    rw [flipKey_flipKey] at h
    exact h

theorem keyVector_turn (hrot : KeyRotation) (htime : KeyTimeShift) (P : ShapeParams) (D : TimeFieldData)
    (hD : IsTimeFieldData D) (κ : FieldKey) (hκ : κ ∈ D.keys) (σ τ φ : ℝ) (y : Space)
    (hturn : ∃ n : ℤ, 2 * Real.pi * (labelTime κ.label : ℝ) * τ + (labelAzimuth P.azimuthOrder κ.label : ℝ) * φ =
      n * (2 * Real.pi)) :
    keyVector P κ (D.amp κ) (σ + τ) (axialRot φ y) = rotateVec φ (keyVector P κ (D.amp κ) σ y) := by
  obtain ⟨n, hn⟩ := hturn
  funext i
  rw [htime P κ (D.amp κ) σ τ (axialRot φ y)]
  simp only
  rw [hrot P D κ σ φ y hD hκ]
  simp only
  rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, exp_mul_I_eq_one_of_period _ n hn, one_mul]

theorem complexField_turn (hrot : KeyRotation) (htime : KeyTimeShift) (P : ShapeParams) (D : TimeFieldData)
    (hD : IsTimeFieldData D) (σ τ φ : ℝ) (y : Space)
    (hturn : ∀ κ ∈ D.keys, ∃ n : ℤ, 2 * Real.pi * (labelTime κ.label : ℝ) * τ +
      (labelAzimuth P.azimuthOrder κ.label : ℝ) * φ = n * (2 * Real.pi)) :
    complexField P D (σ + τ) (axialRot φ y) = rotateVec φ (complexField P D σ y) := by
  unfold complexField
  rw [rotateVec_sum]
  exact Finset.sum_congr rfl fun κ hκ => keyVector_turn hrot htime P D hD κ hκ σ τ φ y (hturn κ hκ)

end Internal

/-- `KeyRotation`, `KeyFlip` and `KeyTimeShift`, the rules for key vectors under rotations, the flip
and time shifts, imply `FieldClassInvariant`. For valid shape parameters `P` and valid time field
data `D`, `shapeInfoField P D` commutes with the flip, with the shift by half a period combined with
the rotation by `π/P.azimuthOrder`, and with the rotation by `2π/P.azimuthOrder`. -/
theorem fieldClassInvariant_of (hrot : KeyRotation) (hflip : KeyFlip) (htime : KeyTimeShift) :
    FieldClassInvariant := by
  intro P D hP hD
  have hm : (P.azimuthOrder : ℝ) ≠ 0 := by exact_mod_cast hP.azimuthOrder_pos.ne'
  refine ⟨fun σ y => ?_, fun σ y => ?_, fun σ y => ?_⟩
  · simp only [shapeInfoField]
    rw [Internal.complexField_flip hflip P D hD σ y, realPartVec_flipVec]
  · simp only [shapeInfoField]
    rw [Internal.complexField_turn hrot htime P D hD σ (1 / 2) _ y, Internal.realPartVec_rotateVec]
    intro κ _
    refine ⟨κ.label.2, ?_⟩
    simp only [labelTime, labelAzimuth]
    push_cast
    field_simp
    ring
  · simp only [shapeInfoField]
    have h := Internal.complexField_turn hrot htime P D hD σ 0 (2 * Real.pi / P.azimuthOrder) y
      (fun κ _ => ⟨κ.label.1, by simp only [labelAzimuth]; push_cast; field_simp; ring⟩)
    rw [add_zero] at h
    rw [h, Internal.realPartVec_rotateVec]

/-- `KeyFlip` implies `FieldClassInvariant`. For valid shape parameters `P` and valid time field
data `D`, `shapeInfoField P D` commutes with the flip, with the shift by half a period combined with
the rotation by `π/P.azimuthOrder`, and with the rotation by `2π/P.azimuthOrder`. `KeyFlip` says
that the key vector of the flipped key at the flipped point is the flipped key vector. -/
theorem fieldClassInvariant_of_keyFlip (hflip : KeyFlip) : FieldClassInvariant :=
  fieldClassInvariant_of keyRotation hflip keyTimeShift_holds

end GivenShape

end CertCell

end Breakdown
