/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Integration
public import CAS.Continuum.Interval.Rational.Matrix

/-!
# From signed integral boxes to nonlocal coercivity

The fourth trace uses the paired matrix, so signs must survive both integration
and multiplication. A rational upper endpoint below sixteen gives the strict
bound required by the profile certificate. The regular integral enclosures and
the final rational comparison are hypotheses here; `Canonical.profileCertificate`
supplies both.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.3, the Schatten bound (4.36) with `p = 4`, by which `tr(X⁴) < 16` gives the bound
  `C_opt < 1` of (4.34).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory PDE.Analysis CAS.Continuum RationalInterval
open CAS.Analysis
open DeGregorio.Profiles
open _root_.DeGregorio.LinearStability VelocityMoments

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)
local notation "n₀" => numerators 10 (deriv f₀) originCutoff rightCutoff φ

/-- The signed rational fourth trace includes the exact continuum fourth trace. -/
private theorem fourthTrace_mem
    {regular : Matrix (Fin 3 × Bool) (Fin 3 × Bool) RationalInterval}
    (hregular : ∀ i j, (regular i j).MemReal
      (∫ x in (1 / 50 : ℝ)..(7999 / 800 : ℝ), gramDensity i j x)) :
    (matrixTraceFourth (pairedIntegralBox regular)).MemReal
      (Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 10))
        (fun x ↦ R₀ x * φ x) n₀ momentPairSwap ^ 4)) :=
  matrixTraceFourth_sound (pairedIntegralBox_sound hregular)

/-- A checked rational upper endpoint below sixteen gives the strict analytic bound. -/
theorem fourthTrace_lt_of_integral_boxes
    {regular : Matrix (Fin 3 × Bool) (Fin 3 × Bool) RationalInterval}
    (hregular : ∀ i j, (regular i j).MemReal
      (∫ x in (1 / 50 : ℝ)..(7999 / 800 : ℝ), gramDensity i j x))
    (htrace : (matrixTraceFourth (pairedIntegralBox regular)).hi < 16) :
    Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 10))
      (fun x ↦ R₀ x * φ x) n₀ momentPairSwap ^ 4) < 16 := by
  exact (fourthTrace_mem hregular).2.trans_lt (by exact_mod_cast htrace)

/-- Signed integral certificates discharge the last input of the fixed profile constructor. -/
def profileCertificateOfIntegralBoxes
    {regular : Matrix (Fin 3 × Bool) (Fin 3 × Bool) RationalInterval}
    (hregular : ∀ i j, (regular i j).MemReal
      (∫ x in (1 / 50 : ℝ)..(7999 / 800 : ℝ), gramDensity i j x))
    (htrace : (matrixTraceFourth (pairedIntegralBox regular)).hi < 16) :
    TimeDerivative.Coercivity.ProfileCertificate c₀ :=
  profileCertificateOfTrace (fourthTrace_lt_of_integral_boxes hregular htrace)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration
