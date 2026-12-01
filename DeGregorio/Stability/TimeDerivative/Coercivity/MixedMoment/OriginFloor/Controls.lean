/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Approximation.Splines.HermiteFactorLowerBounds
public import DeGregorio.Certificates.WeightFloor.IntegerControls

/-!
# Affine lower controls for the origin weight comparison

One finite table covers the six intervals with endpoints
`0, 2, 3, 7/2, 4, 9/2, 6`. Both factors are checked on the cutoff transition.
The integer lower controls include the full certified slope uncertainty.

The checks are replayed in bounded batches and assembled by a generic panel
lookup. The real interpretation uses the existing closed-panel spline theorem,
so knots are covered as well as panel interiors.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor

open Profiles Profiles.TimeMargin Profiles.GlobalReplay CAS.Splines Set

/-- The six regions of the lower-control table. -/
def rowIndex (i : ℕ) : Fin 6 :=
  if i < 1600 then 0 else if i < 2400 then 1 else if i < 2800 then 2
  else if i < 3200 then 3 else if i < 3600 then 4 else 5

/-- Slope and intercept numerators for the origin factor, with denominator 1000. -/
def originRows : Fin 6 → ℤ × ℤ :=
  ![(-800, 0), (-772, 0), (-734, 0), (-710, 0), (-400, -1140), (-200, -2250)]

/-- The right factor is needed only in the last two rows of the table. -/
def rightRows : Fin 6 → ℤ × ℤ :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (500, -5410), (-200, -2250)]

/-- Cleared affine lower controls, including the full error in the exact slopes. -/
def AffineLower (q center m b : ℤ) (i : ℕ) : Prop :=
  ∀ k : Fin 4,
    q * (m * (3 * (i : ℤ) + k.val) + 2400 * b) * (denominator : ℤ) ≤
      1000 * integerFactorLower q center i k

instance (q center m b : ℤ) (i : ℕ) : Decidable (AffineLower q center m b i) := by
  unfold AffineLower
  infer_instance

/-- Each panel uses its origin row and, on the transition, its right row. -/
def Panel (i : ℕ) : Prop :=
  AffineLower 5 0 (originRows (rowIndex i)).1 (originRows (rowIndex i)).2 i ∧
    (3200 ≤ i →
      AffineLower 3 8000 (rightRows (rowIndex i)).1 (rightRows (rowIndex i)).2 i)

instance (i : ℕ) : Decidable (Panel i) := by
  unfold Panel
  infer_instance

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes

/-- An integer affine certificate bounds each exact Bernstein control. -/
private theorem affine_le_control (q center m b : ℤ) (hq : 0 < q)
    (i : Fin 8000) (h : AffineLower q center m b i.val) (k : Fin 4) :
    ((m : ℝ) * (referenceMesh.panelLeft i + (k.val : ℝ) * (1 / 800) / 3) + b) / 1000 ≤
      factorControl (1 / q) ((center : ℝ) / 800) exactSlopes i k := by
  have hn := (Int.cast_le (R := ℝ)).mpr (h k)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast] at hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hd : (0 : ℝ) < 2400 * q * denominator :=
    mul_pos (mul_pos (by norm_num) hq') (by norm_num [denominator])
  have he :
      (((m : ℝ) * (referenceMesh.panelLeft i + (k.val : ℝ) * (1 / 800) / 3) + b) / 1000 *
        (2400 * q * denominator)) * 1000 =
      (q : ℝ) * (m * (3 * (i.val : ℝ) + k.val) + 2400 * b) * denominator := by
    change (((m : ℝ) * ((i.val : ℝ) / 800 + (k.val : ℝ) * (1 / 800) / 3) + b) /
        1000 * (2400 * q * denominator)) * 1000 = _
    cas
  apply le_trans _ (integerFactorLower_le_exact q center hq i k)
  apply (le_div_iff₀ hd).mpr
  linarith only [hn, he]

/-- Affine lower controls give a bound on the exact factor throughout a closed panel. -/
theorem affine_le_factor (q center m b : ℤ) (hq : 0 < q)
    (i : Fin 8000) (h : AffineLower q center m b i.val)
    {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    ((m : ℝ) * x + b) / 1000 ≤
      f₀ x - (1 / q) * (x - (center : ℝ) / 800) * deriv f₀ x := by
  have hh := (referenceInput exactSlopes).affine_le_factor_compactOddProfile_of_controls
    referenceMesh referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
    (1 / q) ((center : ℝ) / 800) ((m : ℝ) / 1000) ((b : ℝ) / 1000) i
    (by simpa only [referenceMesh_endpoints.2] using hx) hpanel
    (fun k ↦ by
      rw [referenceMesh_panel_width]
      have he := affine_le_control q center m b hq i h k
      simp only [factorControl, referenceInput, EndpointReplay.sourceRoundedValues] at he ⊢
      convert he using 1; ring)
  calc
    _ = (m : ℝ) / 1000 * x + (b : ℝ) / 1000 := by cas
    _ ≤ _ := hh

end

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor
