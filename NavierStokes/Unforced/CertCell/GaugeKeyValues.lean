/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.GaugeKeyDefs
public import NavierStokes.Unforced.CertCell.Defs
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The algebra of the gauge shift

The gauge of a tree entry shifts the pressure data by multiples of the gauge directions so that the
shifted data vanish at the deleted keys. The algebra behind it is
`Breakdown.CertCell.GaugeKey.GaugeKeyValues.deleted_shift_zero`: under the conditions on the gauge
values, `kh e + Σ_c G.shiftValue kh c · G.matrix e c = 0` for every `kh` and `e`, because
`G.matrix * G.inverse = 1`. Under the same conditions,
`Breakdown.CertCell.GaugeKey.GaugeKeyValues.shift_conj` shows that conjugate values at conjugate
classes have conjugate shifts. `NavierStokes.Unforced.CertCell.GaugeKeyStatements` uses both for the
gauge statement.

## Motivation

The gauge of a tree entry shifts the pressure data by multiples of the gauge directions, with
coefficients that make the shifted data vanish at the deleted keys. This module proves the
algebra behind that choice: the inverse of the gauge matrix, the vanishing at the deleted
keys, and the behaviour under conjugation of the classes. It serves the gauge statement of
the cell layer (question `unforced`).

## The idea

Let `M` be the matrix of the gauge directions at the deleted keys. Under the conditions on
the gauge values, `M` is the incidence matrix with rows scaled by the weights of the deleted
keys, so `M · inverse = 1`. For values `kh e` at the deleted keys put
`shiftValue kh c = −Σ_e inverse c e · kh e`. Then `kh e + Σ_c shiftValue kh c · M e c = 0`. The
entries of `inverse` are real and are unchanged when both classes are replaced by their
conjugates. So if `kh` at the conjugate class is the conjugate of `kh`, the same holds for the
shift.

## Main results

* **general lemma** `Breakdown.CertCell.GaugeKey.GaugeKeyValues.matrix_mul_inverse`: under the
  conditions on the gauge values, `G.matrix * G.inverse = 1`.
* **general lemma** `Breakdown.CertCell.GaugeKey.GaugeKeyValues.deleted_shift_zero`: under the
  conditions, `kh e + Σ_c G.shiftValue kh c · G.matrix e c = 0` for every `kh` and `e`.
* **general lemma** `Breakdown.CertCell.GaugeKey.GaugeKeyValues.shift_conj`: under the conditions,
  if `kh (conjClass e) = conj (kh e)` for all `e`, then
  `shiftValue kh (conjClass c) = conj (shiftValue kh c)`.
* **general lemma** `Breakdown.CertCell.GaugeKey.GaugeKeyValues.dir_support`: if
  `G.dir c ι key ≠ 0`, then `ι` is the label of the class `c` and `key` is a pressure key of angular
  index zero.
* **definition** `Breakdown.CertCell.GaugeKey.GaugeKeyValues.shiftValue`,
  `Breakdown.CertCell.GaugeKey.keyPart`: the shift defined above; the real or the imaginary
  part of a complex number, selected by a Boolean.
* **general lemma** `Breakdown.CertCell.GaugeKey.GaugeKeyValues.conj_weight`,
  `Breakdown.CertCell.GaugeKey.GaugeKeyValues.inverse_conj`,
  `Breakdown.CertCell.GaugeKey.GaugeKeyValues.inverse_star`: the weight of the deleted key and
  the inverse are unchanged under conjugation of the classes, and the inverse has real
  entries.

The module has one further lemma, on the shift of a class that is its own conjugate.

## Relations

`Breakdown.CertCell.GaugeKey.GaugeKeyValues.inverse` is defined in
`NavierStokes.Unforced.CertCell.GaugeKeyDefs`, the gauge values and their conditions in
`NavierStokes.Unforced.CertCell.StatementDefs`.
`NavierStokes.Unforced.CertCell.GaugeKeyStatements` uses `deleted_shift_zero`, `shift_conj` and
`dir_support` for the gauge statement; `NavierStokes.Unforced.CertCell.RowsMatchAssemble` and
`NavierStokes.Unforced.CertCell.RowsMatchKeyRows` use `dir_support`.

## What stays open

Nothing: the lemmas are proved for all gauge values that satisfy the stated conditions.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown.CertCell.GaugeKey

open Breakdown.CellCert.CellCoordinates

def keyPart (imag : Bool) (z : ℂ) : ℝ := if imag then z.im else z.re

namespace GaugeKeyValues

variable (G : GaugeKeyValues)

/-- If `G.dir c ι key ≠ 0`, then `ι` is the label of the class `c` and `key` is a pressure key of
angular index zero. -/
theorem dir_support {c : Fin G.count} {ι : ℤ × ℤ} {key : SkeletonKey} (h : G.dir c ι key ≠ 0) :
    ι = G.classLabel c ∧ ∃ rad lev lo hi t d, key = SkeletonKey.pressure 0 rad lev lo hi t d := by
  cases key with
  | pressure n rad lev lo hi t d =>
      by_cases hc : ι = G.classLabel c ∧ n = 0
      · exact ⟨hc.1, rad, lev, lo, hi, t, d, by rw [hc.2]⟩
      · exfalso; apply h; simp [dir, dirReal, hc]
  | _ => exfalso; apply h; simp [dir, dirReal]

/-- Under the conditions on the gauge values, `G.matrix * G.inverse = 1`. -/
theorem matrix_mul_inverse (hG : G.Conditions) : G.matrix * G.inverse = 1 := by
  ext e e'
  have hw : ∀ e, (G.deletedWeight e : ℂ) ≠ 0 := fun e => by exact_mod_cast hG.weight_ne e
  simp only [Matrix.mul_apply, Matrix.one_apply, hG.matrix_eq, weightedIncidence, inverse]
  have key : ∑ c, (G.incidence e c : ℂ) * (G.incidenceInv c e' : ℂ) = if e = e' then 1 else 0 := by
    have := congrArg (fun q : ℚ => (q : ℂ)) (hG.inv_right e e')
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at this
    rw [this]; split_ifs <;> simp
  calc ∑ c, (G.deletedWeight e : ℂ) * (G.incidence e c : ℂ) * ((G.incidenceInv c e' : ℂ) / (G.deletedWeight e' : ℂ))
      = (G.deletedWeight e : ℂ) / (G.deletedWeight e' : ℂ) *
          ∑ c, (G.incidence e c : ℂ) * (G.incidenceInv c e' : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c _ => ?_); ring
    _ = if e = e' then 1 else 0 := by
        rw [key]; split_ifs with h
        · subst h; simp [hw e]
        · simp

theorem conj_weight (hG : G.Conditions) (e : Fin G.count) : G.deletedWeight (G.conjClass e) = G.deletedWeight e := by
  simp only [deletedWeight, hG.deleted_conj]

theorem inverse_conj (hG : G.Conditions) (c e : Fin G.count) :
    G.inverse (G.conjClass c) (G.conjClass e) = G.inverse c e := by
  simp only [inverse, hG.inv_conj, conj_weight G hG]

theorem inverse_star (c e : Fin G.count) : (starRingEnd ℂ) (G.inverse c e) = G.inverse c e := by
  simp only [inverse, map_div₀, Complex.conj_ofReal, map_ratCast]

def shiftValue (kh : Fin G.count → ℂ) (c : Fin G.count) : ℂ := -∑ e, G.inverse c e * kh e

/-- Under the conditions on the gauge values (`G.Conditions`),
`kh e + ∑ c, G.shiftValue kh c * G.matrix e c = 0` for every `kh` and `e`. -/
theorem deleted_shift_zero (hG : G.Conditions) (kh : Fin G.count → ℂ) (e : Fin G.count) :
    kh e + ∑ c, G.shiftValue kh c * G.matrix e c = 0 := by
  have hM := G.matrix_mul_inverse hG
  have h1 : ∑ c, G.shiftValue kh c * G.matrix e c = -∑ e', (G.matrix * G.inverse) e e' * kh e' := by
    simp only [shiftValue, Matrix.mul_apply, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib, neg_inj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e' _ => Finset.sum_congr rfl (fun c _ => ?_))
    ring
  rw [h1, hM]
  simp [Matrix.one_apply]

/-- Under `G.Conditions`, if `kh (G.conjClass e) = conj (kh e)` for all `e`, then
`G.shiftValue kh (G.conjClass c) = conj (G.shiftValue kh c)` for all `c`. -/
theorem shift_conj (hG : G.Conditions) (kh : Fin G.count → ℂ)
    (hkh : ∀ e, kh (G.conjClass e) = (starRingEnd ℂ) (kh e)) (c : Fin G.count) :
    G.shiftValue kh (G.conjClass c) = (starRingEnd ℂ) (G.shiftValue kh c) := by
  have hinv : Function.Involutive G.conjClass := hG.conj_invol
  simp only [shiftValue, map_neg, map_sum, map_mul, inverse_star, neg_inj]
  rw [← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [Function.Involutive.coe_toPerm, inverse_conj G hG, hkh]

end GaugeKeyValues

end Breakdown.CertCell.GaugeKey
