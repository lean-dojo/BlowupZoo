/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.EndpointPrimitive
public import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Bounds
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Cover
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.Curvature.EndpointPrimitive
public meta import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Bounds
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Cover

/-!
# Canonical slopes on the right density collar

The interior velocity cells cover all but the final panel. On that panel the
already proved support primitive removes the curvature logarithm. Its explicit
modulus, together with the bounded regular derivative, propagates the checked
endpoint Hilbert value across the closed panel.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.DensityRight

open Profiles Certificates.Residual Set CAS.Continuum RationalInterval
open Nonlocal.Canonical.ReserveCells Nonlocal.Canonical.Curvature
open Profiles.NonlinearWeightBounds

/-- The closed right collar used for the normalized density calculation. -/
def coordinate : RationalInterval := ⟨⟨499 / 50, 10⟩, by norm_num⟩

/-- Common enclosure of `f'` and `f/(x-10)` on the punctured right collar. -/
def profileSlope : RationalInterval := ⟨⟨13 / 20, 17 / 25⟩, by norm_num⟩

/-- Common enclosure of `u'` and the velocity secant ending at ten. -/
def velocitySlope : RationalInterval := ⟨⟨-13 / 10, -23 / 20⟩, by norm_num⟩

/-- Every profile derivative cell in the right collar satisfies the stated bound. -/
private theorem profile_slopes_checked : ∀ j : Fin 16,
    let i : Fin 8000 := ⟨7984 + j.val, by omega⟩
    profileSlope.lo ≤ (inputs i).p.lo ∧ (inputs i).p.hi ≤ profileSlope.hi := by
  cega [fast]

/-- The first fifteen velocity cells use the already certified interior curvature bound. -/
private theorem velocity_slopes_checked : ∀ j : Fin 15,
    let i : Fin 8000 := ⟨7984 + j.val, by omega⟩
    velocitySlope.lo ≤ (inputs i).v.lo ∧ (inputs i).v.hi ≤ velocitySlope.hi := by
  cega [fast]

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "uᶜ" => interpolatedVelocity GlobalReplay.candidateSlopes

private theorem abs_candidate_deriv_sub_endpoint_le {x : ℝ}
    (hx : x ∈ Icc (7999 / 800 : ℝ) 10) :
    |deriv uᶜ x - deriv uᶜ 10| ≤ 1 / 40 := by
  let X : RationalInterval := ⟨⟨7999 / 800, 10⟩, by norm_num⟩
  let D : RationalInterval := ⟨⟨-6, 6⟩, by norm_num⟩
  have hX : X.MemReal x := by simpa [X, MemReal] using hx
  obtain ⟨d, hd, he⟩ := exists_meanValueCell_slope
    (D := D) (X := X) (m := (10 : ℝ)) (f := regularFirst) (f' := deriv regularFirst)
    (by norm_num [X, MemReal]) continuous_regularFirst.continuousOn
    (fun y hy ↦ by
      have hy' : y ∈ Ioo (7999 / 800 : ℝ) 10 := by simpa [X] using hy
      exact (hasDerivAt_regularFirst hy').differentiableAt.hasDerivAt)
    (fun y hy ↦ by
      have hy' : y ∈ Ioo (7999 / 800 : ℝ) 10 := by simpa [X] using hy
      simpa [D, MemReal] using abs_le.mp (abs_regularFirst_deriv_le hy')) hX
  have hd' : |d| ≤ 6 := by
    apply abs_le.mpr
    simpa [D, MemReal] using hd
  have hdist : |x - 10| ≤ 1 / 800 := by
    rw [abs_of_nonpos (by linarith [hx.2] : x - 10 ≤ 0)]
    linarith [hx.1]
  have hreg : |regularFirst x - regularFirst 10| ≤ 6 / 800 := by
    rw [he, add_sub_cancel_left, abs_mul]
    simpa only [mul_one_div] using
      mul_le_mul hd' hdist (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 6)
  have hpositive := abs_positive_mul_log_sub_le hx
    (show (10 : ℝ) ∈ Icc (7999 / 800 : ℝ) 10 by norm_num)
  have hnegative := endpoint_mul_log_mem hx
  have hprimitive : |supportPrimitive x - supportPrimitive 10| ≤
      6 / 800 + 9 / 1000 := by
    have heq : supportPrimitive x - supportPrimitive 10 =
        ((x + 10) * Real.log (x + 10) - (10 + 10) * Real.log (10 + 10)) -
          (x - 10) * Real.log (x - 10) := by
      unfold supportPrimitive
      cas
    rw [heq]
    apply (abs_sub _ _).trans
    apply add_le_add
    · have h := mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 6)
      exact hpositive.trans (by simpa only [mul_one_div] using h)
    · simpa only [abs_of_nonneg hnegative.1] using hnegative.2
  have hs : |GlobalReplay.candidateSlopes (Fin.last 8000) / Real.pi| ≤ 1 := by
    rw [abs_div, abs_of_pos Real.pi_pos]
    exact (div_le_one Real.pi_pos).mpr
      (abs_candidate_last_slope_le_one.trans (by linarith [Real.pi_gt_three]))
  have heq : deriv uᶜ x - deriv uᶜ 10 =
      (regularFirst x - regularFirst 10) +
        (GlobalReplay.candidateSlopes (Fin.last 8000) / Real.pi) *
          (supportPrimitive x - supportPrimitive 10) := by
    unfold regularFirst
    cas
  rw [heq]
  have hprod : |(GlobalReplay.candidateSlopes (Fin.last 8000) / Real.pi) *
      (supportPrimitive x - supportPrimitive 10)| ≤ 6 / 800 + 9 / 1000 := by
    rw [abs_mul]
    exact (mul_le_mul hs hprimitive (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  exact ((abs_add_le _ _).trans (add_le_add hreg hprod)).trans (by norm_num)

/-- The canonical velocity derivative obeys the collar bounds on the final closed panel. -/
private theorem last_velocity_deriv_mem {x : ℝ} (hx : x ∈ Icc (7999 / 800 : ℝ) 10) :
    velocitySlope.MemReal (deriv u₀ x) := by
  have hxabs : |x| ≤ 10 := by
    rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x)]
    exact hx.2
  have he := Approximation.abs_hilbert_error_le hxabs
  have he10 := Approximation.abs_hilbert_error_le (x := 10) (by norm_num)
  rw [← (hasDerivAt_interpolatedVelocity exactSlopes x).deriv,
    ← (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).deriv] at he
  rw [← (hasDerivAt_interpolatedVelocity exactSlopes 10).deriv,
    ← (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes 10).deriv] at he10
  have hv := abs_le.mp (abs_candidate_deriv_sub_endpoint_le hx)
  have h0 := Nonlocal.Canonical.EndpointReserve.canonical_right_deriv_mem
  have he' := abs_le.mp he
  have he10' := abs_le.mp he10
  norm_num [GlobalReplay.slopeError, GlobalReplay.residualBudget,
    GlobalReplay.denominator] at he' he10'
  norm_num only [velocitySlope, MemReal, Rat.cast_neg, Rat.cast_div,
    Rat.cast_ofNat]
  constructor <;> linarith [h0.1, h0.2, hv.1, hv.2, he'.1, he'.2, he10'.1, he10'.2]

/-- Both first derivatives obey the stated bounds throughout the right collar. -/
theorem derivatives_mem {x : ℝ} (hx : x ∈ Ico (499 / 50 : ℝ) 10) :
    profileSlope.MemReal (deriv f₀ x) ∧ velocitySlope.MemReal (deriv u₀ x) := by
  have hblock :
      x ∈ Icc (((7984 : ℕ) : ℝ) / 800) (((7984 + 16 : ℕ) : ℝ) / 800) := by
    norm_num
    exact ⟨hx.1, hx.2.le⟩
  obtain ⟨i, hlo, hhi, hcell⟩ :=
    exists_cell_mem_block (base := 7984) (count := 16)
      (by norm_num) (by norm_num) hblock
  have heq : 7984 + (i.val - 7984) = i.val := Nat.add_sub_cancel' hlo
  have hpcheck := profile_slopes_checked ⟨i.val - 7984, by omega⟩
  simp only [heq] at hpcheck
  have hp := (inputs_jets_sound i ⟨by linarith [hx.1], hx.2⟩ hcell).2.1
  refine ⟨memReal_of_bounds hpcheck.1 hpcheck.2 hp, ?_⟩
  by_cases hi : i.val < 7999
  · have hvcheck := velocity_slopes_checked ⟨i.val - 7984, by omega⟩
    simp only [heq] at hvcheck
    exact memReal_of_bounds hvcheck.1 hvcheck.2
      (Nonlocal.Canonical.Convolution.firstCell_sound i hi hcell)
  · have hi' : i = ⟨7999, by norm_num⟩ := Fin.ext (by change i.val = 7999; omega)
    subst i
    apply last_velocity_deriv_mem
    norm_num [referencePanelCell, MemReal, panelLeftQ, panelRightQ] at hcell
    exact hcell

/-- The profile quotient at its simple support zero inherits the first-derivative enclosure. -/
theorem profile_div_mem {x : ℝ} (hx : x ∈ Ico (499 / 50 : ℝ) 10) :
    profileSlope.MemReal (f₀ x / (x - 10)) := by
  have hcont := (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous
  have hdiff := contDiffOn_two_interpolatedProfile_exactSlopes.differentiableOn
    (by norm_num)
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f₀ hx.2 hcont.continuousOn
    (hdiff.mono (show Ioo x 10 ⊆ Ioo (-10 : ℝ) 10 by
      intro z hz
      exact ⟨by linarith [hx.1, hz.1], hz.2⟩))
  have h := (derivatives_mem ⟨hx.1.trans hy.1.le, hy.2⟩).1
  rw [he, interpolatedProfile_eq_zero exactSlopes (by norm_num)] at h
  convert h using 1
  cas

/-- The secant of the velocity ending at ten has the same derivative enclosure. -/
theorem velocity_secant_mem {x : ℝ} (hx : x ∈ Ico (499 / 50 : ℝ) 10) :
    velocitySlope.MemReal ((u₀ x - u₀ 10) / (x - 10)) := by
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope u₀ hx.2
    (contDiff_one_interpolatedVelocity exactSlopes).continuous.continuousOn
    (fun z _ ↦
      (hasDerivAt_interpolatedVelocity exactSlopes z).differentiableAt.differentiableWithinAt)
  have h := (derivatives_mem ⟨hx.1.trans hy.1.le, hy.2⟩).2
  rw [he] at h
  convert h using 1
  cas

end

end DeGregorio.Stability.Refined.Canonical.DensityRight
