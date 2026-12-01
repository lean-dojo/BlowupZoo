/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramEnclosure
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeTheta
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramBound
public import NavierStokes.Nonuniqueness.Determinant.ResidualThetaWeights
public import NavierStokes.Nonuniqueness.Determinant.EnergyStoredEnclosure

/-!
# The residual Gram error bound

The tables of the residual Gram entries are `ResTab`. `residualGramErr` bounds the error of a
residual Gram entry from the kernel Gram and defect sums, the row errors and the parameters `t`,
`t'` of the Cauchy-Schwarz splits; with `π` replaced by `piUpper` and `θη` by its rational value
(`thetaEtaQ`, `thetaEta_eq`) it is the rational bound `residualGramErrQ`, which dominates it for
larger data (`residualGramErr_le_Q`). The assembly of the Gram entries of a family is
`NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramAssembly`.
-/

@[expose] public noncomputable section

open CAS.Continuum.RationalInterval (piLower piUpper)

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

/-- The tables at the degrees of the residual tables of the stored fields at the refined
profile. -/
abbrev ResTab : Type := TrigPoly2 (2 * 1200 + 1 + (2 * 300 + 3) + 3) (2 * 150 + 2 * 150 + 1) ℝ

/-- The bound of the residual Gram error, in kernel units. -/
def residualGramErr (Ga Gb Ka Kb Da Db Pa Pb ex ey t t' : ℝ) : ℝ :=
  thetaEta / 2 * (Ga + Gb) +
    (t * (3 * (Real.pi / 2 * (ex + 101 / 100 * ey) ^ 2)) +
        (Kb - Db + 3 * (Real.pi / 2 * (ex + 101 / 100 * ey) ^ 2)) / t +
      (t' * (4 / 10 ^ 8) * 3 * (Real.pi / 2 * ey ^ 2) +
        (Pb + 4 / 10 ^ 8 * 3 * (Real.pi / 2 * ey ^ 2)) / t')) / 2 +
    (t * (3 * (Real.pi / 2 * (ex + 101 / 100 * ey) ^ 2)) +
        (Ka - Da + 3 * (Real.pi / 2 * (ex + 101 / 100 * ey) ^ 2)) / t +
      (t' * (4 / 10 ^ 8) * 3 * (Real.pi / 2 * ey ^ 2) +
        (Pa + 4 / 10 ^ 8 * 3 * (Real.pi / 2 * ey ^ 2)) / t')) / 2 +
    2 * (3 * (Real.pi / 2 * (ex + 101 / 100 * ey) ^ 2) +
      4 / 10 ^ 8 * 3 * (Real.pi / 2 * ey ^ 2))

/-- The trapezoid weights `splitTau 1806` of a constant sum to `π/2` times it. -/
theorem sum_splitTau_mul_const (c : ℝ) : ∑ i : Fin 1807, splitTau 1806 i * c = Real.pi / 2 * c := by
  rw [← sum_mul, sum_splitTau]

/-- `thetaEta` as a rational. -/
def thetaEtaQ : ℚ := 2 * 1000000 * (613 / 2 ^ 41) / 612

/-- `thetaEta` is the cast of `thetaEtaQ`. -/
theorem thetaEta_eq : thetaEta = (thetaEtaQ : ℝ) := by
  unfold thetaEta thetaEtaQ; push_cast; ring

/-- `residualGramErr` with `π` replaced by its upper bound `piUpper`: a rational upper bound. -/
def residualGramErrQ (Ga Gb Ka Kb Da Db Pa Pb ex ey t t' : ℚ) : ℚ :=
  thetaEtaQ / 2 * (Ga + Gb) +
    (t * (3 * (piUpper / 2 * (ex + 101 / 100 * ey) ^ 2)) +
        (Kb - Db + 3 * (piUpper / 2 * (ex + 101 / 100 * ey) ^ 2)) / t +
      (t' * (4 / 10 ^ 8) * 3 * (piUpper / 2 * ey ^ 2) +
        (Pb + 4 / 10 ^ 8 * 3 * (piUpper / 2 * ey ^ 2)) / t')) / 2 +
    (t * (3 * (piUpper / 2 * (ex + 101 / 100 * ey) ^ 2)) +
        (Ka - Da + 3 * (piUpper / 2 * (ex + 101 / 100 * ey) ^ 2)) / t +
      (t' * (4 / 10 ^ 8) * 3 * (piUpper / 2 * ey ^ 2) +
        (Pa + 4 / 10 ^ 8 * 3 * (piUpper / 2 * ey ^ 2)) / t')) / 2 +
    2 * (3 * (piUpper / 2 * (ex + 101 / 100 * ey) ^ 2) +
      4 / 10 ^ 8 * 3 * (piUpper / 2 * ey ^ 2))

/-- The rational bound dominates the real one for larger data. -/
theorem residualGramErr_le_Q {Ga Gb Ka Kb Da Db Pa Pb ex ey : ℝ}
    {Ga' Gb' Ka' Kb' Da' Db' Pa' Pb' ex' ey' t t' : ℚ}
    (hGa : Ga ≤ Ga') (hGb : Gb ≤ Gb') (hKa : Ka - Da ≤ Ka' - Da') (hKb : Kb - Db ≤ Kb' - Db')
    (hPa : Pa ≤ Pa') (hPb : Pb ≤ Pb') (hex0 : 0 ≤ ex) (hey0 : 0 ≤ ey) (hex : ex ≤ ex')
    (hey : ey ≤ ey') (ht : 0 < t) (ht' : 0 < t') :
    residualGramErr Ga Gb Ka Kb Da Db Pa Pb ex ey t t' ≤
      (residualGramErrQ Ga' Gb' Ka' Kb' Da' Db' Pa' Pb' ex' ey' t t' : ℝ) := by
  have hpi : Real.pi ≤ ((piUpper : ℚ) : ℝ) := pi_lt_piHi.le
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have ht0' : (0 : ℝ) < t' := by exact_mod_cast ht'
  have heta : (0 : ℝ) ≤ thetaEtaQ := by unfold thetaEtaQ; norm_num
  have hpi2 : (0 : ℝ) ≤ ((piUpper : ℚ) : ℝ) / 2 := by unfold piUpper; norm_num
  have hsq : (ex + 101 / 100 * ey) ^ 2 ≤ ((ex' : ℝ) + 101 / 100 * ey') ^ 2 := by
    gcongr
  have hS : Real.pi / 2 * (ex + 101 / 100 * ey) ^ 2 ≤
      ((piUpper : ℚ) : ℝ) / 2 * ((ex' : ℝ) + 101 / 100 * ey') ^ 2 :=
    mul_le_mul (by linarith) hsq (sq_nonneg _) hpi2
  have hSY : Real.pi / 2 * ey ^ 2 ≤ ((piUpper : ℚ) : ℝ) / 2 * (ey' : ℝ) ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hey0 hey 2) (sq_nonneg _) hpi2
  have hKa' : Ka - Da + 3 * (Real.pi / 2 * (ex + 101 / 100 * ey) ^ 2) ≤
      (Ka' : ℝ) - Da' + 3 * (((piUpper : ℚ) : ℝ) / 2 * ((ex' : ℝ) + 101 / 100 * ey') ^ 2) := by
    linarith
  have hKb' : Kb - Db + 3 * (Real.pi / 2 * (ex + 101 / 100 * ey) ^ 2) ≤
      (Kb' : ℝ) - Db' + 3 * (((piUpper : ℚ) : ℝ) / 2 * ((ex' : ℝ) + 101 / 100 * ey') ^ 2) := by
    linarith
  unfold residualGramErr residualGramErrQ
  rw [thetaEta_eq]
  push_cast
  have e1 : ∀ x y : ℝ, x ≤ y → x / (t : ℝ) ≤ y / t := fun x y h ↦
    div_le_div_of_nonneg_right h ht0.le
  have e2 : ∀ x y : ℝ, x ≤ y → x / (t' : ℝ) ≤ y / t' := fun x y h ↦
    div_le_div_of_nonneg_right h ht0'.le
  have hA := e1 _ _ hKa'
  have hB := e1 _ _ hKb'
  have hC := e2 (Pa + 4 / 10 ^ 8 * 3 * (Real.pi / 2 * ey ^ 2))
    ((Pa' : ℝ) + 4 / 10 ^ 8 * 3 * (((piUpper : ℚ) : ℝ) / 2 * (ey' : ℝ) ^ 2)) (by linarith)
  have hD := e2 (Pb + 4 / 10 ^ 8 * 3 * (Real.pi / 2 * ey ^ 2))
    ((Pb' : ℝ) + 4 / 10 ^ 8 * 3 * (((piUpper : ℚ) : ℝ) / 2 * (ey' : ℝ) ^ 2)) (by linarith)
  have hE := mul_le_mul_of_nonneg_left hS ht0.le
  have hF := mul_le_mul_of_nonneg_left hSY ht0'.le
  have hG := mul_le_mul_of_nonneg_left (add_le_add hGa hGb) heta
  nlinarith [hA, hB, hC, hD, hE, hF, hG, hS, hSY]

end NavierStokes.Nonuniqueness.Determinant
