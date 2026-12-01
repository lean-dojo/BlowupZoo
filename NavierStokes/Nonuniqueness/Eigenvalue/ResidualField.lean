/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.TableCertificates
public import NavierStokes.Nonuniqueness.Eigenvalue.Amplification
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Residual

/-!
# The weighted radii and the dual Gram matrix of the residual split

The weighted radii `|κ_a κ_b| 22³ (finalErr a b + gramRad / 2^80)` of the residual Gram enclosure
of the frozen fields are at most `resEpsA = 2^-29` (`resEpsAOk_eq`, `oddDualWeight_mul_le`,
`res_hεA`), and the dual Gram enclosure has the matrix form of the residual split (`res_hQ`).
They enter the residual field of the frozen fields (`Eigenvalue.frozen_residual_field_of_ball`).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar CAS.Numerics NavierStokes.Nonuniqueness.Determinant
open Shifted (finalErr)
open Shifted.Zero (residualCertificate)

/-- The bound `2^-29` of the weighted radii of the residual Gram enclosure. -/
def resEpsA : ℚ := 1 / 2 ^ 29

/-- The weighted radii of the residual Gram enclosure are at most `resEpsA`. -/
def resEpsAOk : Bool :=
  (List.finRange 25).all fun a ↦ (List.finRange 25).all fun b ↦
    decide (ampKHi a b * (22 ^ 3 * (finalErr residualCertificate (min (a : ℕ) b) (max (a : ℕ) b) +
      (gramRad : ℚ) / 2 ^ 80)) ≤ resEpsA)

/-- The weighted radii pass their check. -/
theorem resEpsAOk_eq : resEpsAOk = true := by
  cega [fast]

/-- The products of the dual weights are at most their stored upper bounds. -/
theorem oddDualWeight_mul_le (a b : Fin 25) :
    |oddDualWeight a * oddDualWeight b| ≤ ((ampKHi a b : ℚ) : ℝ) := by
  obtain ⟨ha1, ha2⟩ := oddDualWeight_mem a
  obtain ⟨hb1, hb2⟩ := oddDualWeight_mem b
  have hsa : (0 : ℝ) < ampSLo a := by exact_mod_cast (ampSqrt_bounds a).2.2
  have hsb : (0 : ℝ) < ampSLo b := by exact_mod_cast (ampSqrt_bounds b).2.2
  have h0a : 0 ≤ oddDualWeight a := le_trans (by positivity) ha1
  have h0b : 0 ≤ oddDualWeight b := le_trans (by positivity) hb1
  have e : ((ampKHi a b : ℚ) : ℝ) = (2 : ℝ) ^ 40 / ampSLo a * ((2 : ℝ) ^ 40 / ampSLo b) := by
    unfold ampKHi; push_cast; field_simp
  rw [abs_of_nonneg (mul_nonneg h0a h0b), e]
  exact mul_le_mul ha2 hb2 h0b (by positivity)

/-- **The weighted radii of the residual Gram enclosure.** -/
theorem res_hεA (a b : Fin 25) :
    |oddDualWeight a * oddDualWeight b| * (22 ^ 3 *
      ((finalErr residualCertificate (min a b) (max a b) : ℝ) + (gramRad : ℝ) / 2 ^ 80)) ≤
        ((resEpsA : ℚ) : ℝ) := by
  have h := resEpsAOk_eq
  unfold resEpsAOk at h
  rw [List.all_eq_true] at h
  have h2 := h a (List.mem_finRange a)
  rw [List.all_eq_true] at h2
  have h3 := of_decide_eq_true (h2 b (List.mem_finRange b))
  have h3' := (Rat.cast_le (K := ℝ)).mpr h3
  push_cast at h3'
  have hr : (0 : ℝ) ≤ 22 ^ 3 *
      ((finalErr residualCertificate (min a b) (max a b) : ℝ) + (gramRad : ℝ) / 2 ^ 80) := by
    have : (0 : ℝ) ≤ (finalErr residualCertificate (min a b) (max a b) : ℝ) := by
      unfold Shifted.finalErr; positivity
    positivity
  have hk := oddDualWeight_mul_le a b
  calc _ ≤ ((ampKHi a b : ℚ) : ℝ) * (22 ^ 3 *
        ((finalErr residualCertificate (min a b) (max a b) : ℝ) + (gramRad : ℝ) / 2 ^ 80)) :=
        mul_le_mul_of_nonneg_right hk hr
    _ ≤ _ := by
        simpa only [Fin.val_min, Fin.val_max] using h3'

/-- The dual Gram enclosure in the matrix form of the split. -/
theorem res_hQ (a b : Fin 25) :
    |(∫ x, ⟪oddDualField a x, oddDualField b x⟫) - dyadicMatrix ampQ 30 a b| ≤
      (ampEQ : ℝ) / 2 ^ 30 :=
  amp_hQ a b

end NavierStokes.Nonuniqueness.Eigenvalue
