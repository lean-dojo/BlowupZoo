/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramEndpointBounds
public import DeGregorio.Stability.Refined.Canonical.GramRanges

/-!
# Soundness of the canonical refined Gram cell calculation

A successful rational calculation bounds the canonical functions
throughout the cell interior. Every jet comes from the canonical spline
certificate, including the outgoing third derivative at interior knots.
The Gram-density range of a cell box is the product of the two signed
numerator intervals and the reciprocal reserve interval.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles CAS.Continuum RationalInterval Set
open _root_.DeGregorio.LinearStability

/-- A signed Gram-density enclosure formed from the seven cell ranges. -/
def GramCellBox.densityRange (box : GramCellBox) (i j : Fin 3 × Bool) : RationalInterval :=
  ((box.numerator i).mul (box.numerator j)).mul box.inverseWeight

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "D₀" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "AX" => refinedCoefficientRightDeriv

/-- A successful cell calculation encloses the six numerators and reciprocal reserve. -/
theorem gramCellBox_sound (k : Fin 1026) {box : GramCellBox}
    (hbox : gramCellBox k.val = some box) {x : ℝ}
    (hx : x ∈ Ioo ((gramCellStart k.val : ℝ) / 800)
      ((gramCellStart (k.val + 1) : ℝ) / 800)) :
    (∀ i, (box.numerator i).MemReal
      (scaledNumerator x (x * A₀ x) (x ^ 2 * AX x) (decide (x ≤ 13 / 2)) i)) ∧
      box.inverseWeight.MemReal
        (scaledBoundaryWeight x (D₀ x) (x * A₀ x) (x ^ 2 * AX x)
          (decide (x ≤ 13 / 2)))⁻¹ := by
  obtain ⟨hX, hF, hFX, hFXX, hC⟩ := gramCell_ranges_mem_actual k hx
  obtain ⟨i, hlo, hhi, hpanel⟩ := exists_panel_in_gramCell k hx
  have hFXXX := memReal_gramCellHull thirdRange hlo hhi (thirdRange_mem_actual i x)
  have hg := gramCell_geometry k
  have hstart : (1 : ℝ) ≤ gramCellStart k.val := by exact_mod_cast hg.1
  have hend : (gramCellStart (k.val + 1) : ℝ) ≤ 7998 := by exact_mod_cast hg.2.2.1
  have hx10 : x ∈ Ioo (0 : ℝ) 10 := by
    constructor <;> linarith [hx.1, hx.2]
  have hstep := gramCell_step k hx
  have hP := add_sound (memReal_const 10) hX
  have hR := sub_sound (memReal_const 10) hX
  have hD := add_sound (memReal_const 250) (powNat_sound hX 2)
  have hH := dyadicHull_sound 40 (gramFactorRange_sound hX hF hFX hC)
  have hfactor :
      originCutoff x * (f₀ x - x * deriv f₀ x / 5) +
        (1 - originCutoff x) * (f₀ x + (10 - x) * deriv f₀ x / 3) = D₀ x := by
    unfold profileCombination originProfileFactor rightProfileFactor rightCutoff
    cas
  rw [hfactor] at hH
  dsimp only [gramCellBox] at hbox
  split at hbox
  next hFpos =>
    split at hbox
    next hPpos =>
      split at hbox
      next hRpos =>
        split at hbox
        next hDpos =>
          have hIU := invPositive_sound hFpos (neg_sound hF)
          have hA := dyadicHull_sound 40 (coefficientRange_sound hX hFXX hIU)
          have hB := dyadicHull_sound 40 (coefficientDerivRange_sound
            hX hF hFX hFXX hFXXX hIU)
          rw [scaledCoefficient_eq_actual hx10] at hA
          rw [scaledCoefficientDeriv_eq_actual i hx10 hpanel] at hB
          have hIP := invPositive_sound hPpos hP
          have hID := invPositive_sound hDpos hD
          have hE := dyadicHull_sound 40
            (bulkRange_sound hX hA hB hIP hID (decide (gramCellStart k.val < 5200)))
          have hQ := mul_sound hP (neg_sound hH)
          split at hbox
          next hQpos =>
            have hIQ := invPositive_sound hQpos hQ
            norm_num only [Rat.cast_ofNat] at hIQ
            rw [add_comm (10 : ℝ) x] at hIQ
            have hW := dyadicHull_sound 40 (gramWeightRange_sound hX hIQ hE)
            split at hbox
            next hWpos =>
              have hIW := dyadicHull_sound 40 (invPositive_sound hWpos hW)
              have hT := mul_sound hP (invPositive_sound hRpos hR)
              split at hbox
              next hTpos =>
                have hlog := logRange_sound _ hTpos hT
                have hIPI := invPositive_sound
                  (by norm_num [piInterval, piLower] : 0 < piInterval.lo) piInterval_sound
                have hGC := mul_sound (mul_sound hlog hIPI) (memReal_const (1 / 10))
                have hgc :
                    Real.log ((10 + x) * (10 - x)⁻¹) * Real.pi⁻¹ * (1 / 10) =
                      VelocityMoments.gc 10 x := by
                  unfold VelocityMoments.gc
                  cas
                norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hGC
                rw [hgc] at hGC
                have hSC := mul_sound (mul_sound hGC (powNat_sound hX 2)) hR
                simp only [Option.some.injEq] at hbox
                subst box
                constructor
                · intro j
                  rw [hstep]
                  exact dyadicHull_sound 32
                    (gramNumeratorRange_sound hX hA hB hSC hIP hIPI
                      (decide (gramCellStart k.val < 5200)) j)
                · rw [hstep]
                  exact hIW
              next => cases hbox
            next => cases hbox
          next => cases hbox
        next => cases hbox
      next => cases hbox
    next => cases hbox
  next => cases hbox

end

end DeGregorio.Stability.Refined.Canonical
