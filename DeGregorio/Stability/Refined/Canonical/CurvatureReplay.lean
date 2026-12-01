/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureRanges
public import DeGregorio.Stability.Refined.Canonical.CurvatureMonotonicity

/-!
# Soundness of the K derivative-factor checks

A successful interval evaluation encloses the derivative factor throughout a
closed comparison panel. Its lower sign is therefore a continuum derivative
inequality for the canonical profile, rather than a sign at sampled points.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open PDE.Analysis CAS.Splines Profiles Certificates.Residual
open CAS.Continuum RationalInterval Set

local notation "f₀" => interpolatedProfile exactSlopes

/-- The interval evaluator encloses the derivative factor on the entire closed panel. -/
private theorem curvatureFactorRange_sound
    (hcheck : ∀ i : Fin 8000, i.val < 7800 → thirdJetBoundCheck i.val = true)
    (j : Fin 8000) (hj : 400 ≤ j.val) (hj' : j.val < 7600) {I : RationalInterval}
    (hI : curvatureFactorRange j = some I) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft j) (referenceMesh.panelRight j)) :
    I.MemReal (weightedCurvatureFactor x) := by
  have hc := (comparison_panel_mem j hj hj' hx).1
  have hx10 : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨hX, hF, hFX, _⟩ := ranges_mem_actual j hx10 hx
  have hS := curvatureSupportSlopeRange_sound
  have hG := curvatureSupportSecondRange_sound
  have hS₂ := curvatureSecondSourceRange_sound j hj hj' hx
  have hS₃ := curvatureThirdSourceRange_sound hcheck j hj hj' hx
  have hP := add_sound hX (memReal_const 10)
  have hR := sub_sound (memReal_const 10) hX
  have hT := sub_sound (memReal_const 100) (powNat_sound hX 2)
  norm_num only [Rat.cast_ofNat] at hP hR hT
  have hlogminus : Real.log (x - 10) = Real.log (10 - x) := by
    rw [show x - 10 = -(10 - x) by ring, Real.log_neg_eq_log]
  dsimp only [curvatureFactorRange] at hI
  split at hI
  next hXpos =>
    split at hI
    next hFpos =>
      split at hI
      next hPpos =>
        split at hI
        next hRpos =>
          split at hI
          next hTpos =>
            have hLP := dyadicHull_sound 40 (logRange_sound _ hPpos hP)
            have hLR := dyadicHull_sound 40 (logRange_sound _ hRpos hR)
            have hU := dyadicHull_sound 32 (divPositive_sound piInterval_lo_pos
              (add_sound hS₂ (mul_sound hS (sub_sound hLP hLR))) piInterval_sound)
            have heU :
                (reflectedPolynomialLogSum
                    (fun i ↦ (profilePanel exactSlopes i).derivative.derivative) (-1) x +
                  exactSlopes (Fin.last 8000) * (Real.log (x + 10) - Real.log (10 - x))) /
                    Real.pi = curvatureFormula x := by
              unfold curvatureFormula reflectedPolynomialLogSum
              simp only [neg_one_mul, ← sub_eq_add_neg, hlogminus]
              ring
            rw [heU] at hU
            have hV := dyadicHull_sound 32 (divPositive_sound piInterval_lo_pos
              (add_sound (sub_sound hS₃ (mul_sound hG (add_sound hLP hLR)))
                (mul_sound hS (add_sound
                  (invPositive_sound hPpos hP) (invPositive_sound hRpos hR)))) piInterval_sound)
            have heV :
                (reflectedPolynomialLogSum
                    (fun i ↦ (profilePanel exactSlopes i).derivative.derivative.derivative) 1 x -
                  secondJet (Fin.last 8000) * (Real.log (x + 10) + Real.log (10 - x)) +
                  exactSlopes (Fin.last 8000) * ((x + 10)⁻¹ + (10 - x)⁻¹)) / Real.pi =
                    curvatureDerivFormula x := by
              unfold curvatureDerivFormula reflectedPolynomialLogSum
              simp only [one_mul, hlogminus]
              rw [show x - 10 = -(10 - x) by ring, inv_neg]
              ring
            rw [heV] at hV
            have hH := dyadicHull_sound 32
              (sub_sound (mul_sound hFX (invPositive_sound hFpos (neg_sound hF)))
                (mul_sound (mul_sound
                  (add_sound (memReal_const 100) (powNat_sound hX 2))
                  (invPositive_sound hXpos hX)) (invPositive_sound hTpos hT)))
            norm_num only [Rat.cast_ofNat] at hH
            have heH : deriv f₀ x * (-f₀ x)⁻¹ -
                (100 + x ^ 2) * x⁻¹ * (100 - x ^ 2)⁻¹ = curvatureWeightLogDeriv x := by
              unfold curvatureWeightLogDeriv
              simp only [div_eq_mul_inv, mul_inv_rev]
              ring
            rw [heH] at hH
            simp only [Option.some.injEq] at hI
            subst I
            exact dyadicHull_sound 32 (add_sound hV (mul_sound hU hH))
          next => cases hI
        next => cases hI
      next => cases hI
    next => cases hI
  next => cases hI

/-- A checked rational lower sign bounds the canonical derivative factor on a whole panel. -/
theorem weightedCurvatureFactor_nonneg_of_check
    (hjet : ∀ i : Fin 8000, i.val < 7800 → thirdJetBoundCheck i.val = true)
    (j : Fin 8000) (hj : 400 ≤ j.val) (hj' : j.val < 7600)
    (hcheck : curvatureFactorCheck j.val = true) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft j) (referenceMesh.panelRight j)) :
    0 ≤ weightedCurvatureFactor x := by
  unfold curvatureFactorCheck at hcheck
  rw [dite_eq_left j.isLt] at hcheck
  cases hI : curvatureFactorRange j with
  | none => simp only [hI, Bool.false_eq_true] at hcheck
  | some I =>
    rw [hI] at hcheck
    have hlo : 0 ≤ I.lo := of_decide_eq_true hcheck
    have hlo' : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
    exact hlo'.trans (curvatureFactorRange_sound hjet j hj hj' hI hx).1

end DeGregorio.Stability.Refined.Canonical
