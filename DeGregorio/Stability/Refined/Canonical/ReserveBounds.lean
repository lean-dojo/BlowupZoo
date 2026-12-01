/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.ReserveRanges

/-!
# From finite reserve checks to the canonical boundary weight

Each check controls the cubic and its outgoing third jet on a whole
half-open panel. At the step cutoff both branches are checked, so no knot
exception is needed in this implication.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8.2, the reserve `S₃ = 7.5 - S₂` of (8.29).
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles CAS.Splines CAS.Continuum RationalInterval Set
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)

/-- A successful panel replay gives a lower bound for the boundary weight. -/
theorem half_energyWeight_le_boundaryWeight_on_regular_panel
    (i : Fin 8000) (hcheck : RegularPanelCheck i.val) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Ico (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (1 / 2) * φ x ≤ Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ x := by
  obtain ⟨hX, hF, hFX, hFXX⟩ := ranges_mem_actual i hx ⟨hpanel.1, hpanel.2.le⟩
  have hFXXX := thirdRange_mem_actual i x
  have hP := add_sound (memReal_const 10) hX
  have hD := add_sound (memReal_const 250) (powNat_sound hX 2)
  have hpanelLeft : (i.val : ℝ) / 800 ≤ x := hpanel.1
  have hpanelRight : x < ((i.val : ℝ) + 1) / 800 := by
    simpa only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
      Fin.val_succ, Nat.cast_add, Nat.cast_one] using hpanel.2
  have hstep : if decide (x ≤ (13 / 2 : ℝ)) then i.val ≤ 5200 else 5200 ≤ i.val := by
    by_cases hs : x ≤ 13 / 2
    · simp only [hs, decide_true, ite_true]
      have hi : (i.val : ℝ) ≤ 5200 := by linarith
      exact_mod_cast hi
    · simp only [hs, decide_false, Bool.false_eq_true, ite_false]
      have hi : (5200 : ℝ) < (i.val : ℝ) + 1 := by linarith
      have hi' : 5200 < i.val + 1 := by exact_mod_cast hi
      omega
  dsimp only [RegularPanelCheck] at hcheck
  split at hcheck
  next hFpos =>
    split at hcheck
    next hPpos =>
      split at hcheck
      next hDpos =>
        have hIU := invPositive_sound hFpos (neg_sound hF)
        have hA := coefficientRange_sound hX hFXX hIU
        have hB := coefficientDerivRange_sound hX hF hFX hFXX hFXXX hIU
        rw [scaledCoefficient_eq_actual hx] at hA
        rw [scaledCoefficientDeriv_eq_actual i hx hpanel] at hB
        have hE := bulkRange_sound hX hA hB (invPositive_sound hPpos hP)
          (invPositive_sound hDpos hD) (decide (x ≤ 13 / 2))
        have hcorner (origin : Bool)
            (hsupport : if origin then i.val < 4800 else 3200 ≤ i.val) :
            0 ≤ reserveMargin x
              (if origin then f₀ x - x * deriv f₀ x / 5
                else f₀ x + (10 - x) * deriv f₀ x / 3)
              (scaledBulk x (x * A₀ x) (x ^ 2 * refinedCoefficientRightDeriv x)
                (decide (x ≤ 13 / 2))) := by
          have hm := reserveRange_sound hX hF hFX hE origin
          have hlo := hcheck origin (decide (x ≤ 13 / 2)) hsupport hstep
          exact (show (0 : ℝ) ≤ _ by exact_mod_cast hlo).trans hm.1
        apply half_energyWeight_le_boundaryWeight_of_margin hx
        apply reserveMargin_nonneg_of_factors
        · intro hl
          have hi : (i.val : ℝ) < 4800 := by linarith
          have hi' : i.val < 4800 := by exact_mod_cast hi
          convert hcorner true hi' using 1
          unfold originProfileFactor
          simp only [ite_true]
          congr 2
          ring
        · intro hr
          have hi : (3200 : ℝ) < (i.val : ℝ) + 1 := by linarith
          have hi' : 3200 < i.val + 1 := by exact_mod_cast hi
          have : 3200 ≤ i.val := by omega
          convert hcorner false this using 1
          unfold rightProfileFactor
          simp only [Bool.false_eq_true, ite_false]
          congr 2
          ring
      next => exact hcheck.elim
    next => exact hcheck.elim
  next => exact hcheck.elim

end DeGregorio.Stability.Refined.Canonical
