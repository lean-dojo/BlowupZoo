/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.JetRanges
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.JetRanges

/-!
# Canonical endpoint jet bounds for the refined reserve

The mean value theorem bounds the profile divided by its simple endpoint
zero. At the origin, the natural spline row also gives the exact factorization
`f'' = x f'''` on the first panel. All numerical bounds include the certified
slope residual.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles CAS.Splines CAS.Continuum Set Polynomial

private theorem origin_jet_check :
    (-1 : ℚ) ≤ (firstRange 0).lo ∧ (firstRange 0).hi ≤ -999 / 1000 ∧
      0 ≤ (thirdRange 0).lo ∧ (thirdRange 0).hi ≤ 1 / 10 := by cega [fast]

private theorem right_jet_check (i : Fin 2) :
    (663 / 1000 : ℚ) ≤ (firstRange (7998 + i.val)).lo ∧
      (firstRange (7998 + i.val)).hi ≤ 665 / 1000 ∧
      -1 ≤ (secondRange (7998 + i.val)).lo ∧ (secondRange (7998 + i.val)).hi ≤ 0 ∧
      -200 ≤ (thirdRange (7998 + i.val)).lo ∧
        (thirdRange (7998 + i.val)).hi ≤ 200 := by
  fin_cases i <;> cega [fast]

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes
local notation "p₀" =>
  PolynomialSplineData.piece (HermiteData.polynomialData (referenceInput exactSlopes)
    referenceMesh) 0

/-- The first derivative is bounded on the entire first panel. -/
theorem deriv_profile_mem_origin {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 800)) :
    deriv f₀ x ∈ Icc (-1 : ℝ) (-999 / 1000) := by
  have hx' : x ∈ Ioo (0 : ℝ) 10 := ⟨hx.1, by linarith [hx.2]⟩
  have hp : x ∈ Icc (referenceMesh.panelLeft 0) (referenceMesh.panelRight 0) := by
    simpa [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot] using And.intro hx.1.le hx.2
  have h := (ranges_mem_actual 0 hx' hp).2.2.1
  change (firstRange 0).MemReal (deriv f₀ x) at h
  exact ⟨(show (-1 : ℝ) ≤ _ by exact_mod_cast origin_jet_check.1).trans h.1,
    h.2.trans (by
      have hc := (Rat.cast_le (K := ℝ)).mpr origin_jet_check.2.1
      norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] at hc
      linarith [hc])⟩

/-- The constant third jet of the first cubic lies between zero and one tenth. -/
theorem third_jet_mem_origin (x : ℝ) :
    (p₀).derivative.derivative.derivative.eval x ∈ Icc (0 : ℝ) (1 / 10) := by
  have h := thirdRange_mem_actual 0 x
  exact ⟨(show (0 : ℝ) ≤ _ by exact_mod_cast origin_jet_check.2.2.1).trans h.1,
    h.2.trans (by
      have hc := (Rat.cast_le (K := ℝ)).mpr origin_jet_check.2.2.2
      norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hc
      exact hc)⟩

private theorem first_second_identity (b da db x : ℝ)
    (heq : 2 * da + db = 2400 * b) :
    (hermitePolynomial 0 (1 / 800) 0 b da db).derivative.derivative.eval x =
      x * (hermitePolynomial 0 (1 / 800) 0 b da db).derivative.derivative.derivative.eval x := by
  have hq : -3 * (0 : ℝ) + 3 * b - (1 / 800) * (2 * da + db) = 0 := by
    rw [heq]
    cas
  simp only [hermitePolynomial, hq, C_0, zero_mul, add_zero]
  simp only [map_mul, one_div, derivative_mul, derivative_add, derivative_pow,
    derivative_X, derivative_C, derivative_one, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  cas

/-- The natural first row removes the constant part of the second derivative. -/
theorem first_second_jet_eq (x : ℝ) :
    (p₀).derivative.derivative.eval x = x * (p₀).derivative.derivative.derivative.eval x := by
  have hv0 := (referenceInput_endpoints exactSlopes).1
  have hrow := naturalOriginRow_exactSlopes
  rw [HermiteData.NaturalOriginRow, referenceMesh_panel_width, hv0] at hrow
  have heq : 2 * (referenceInput exactSlopes).slope 0 + (referenceInput exactSlopes).slope 1 =
      2400 * (referenceInput exactSlopes).value 1 := by
    linarith
  have hl : referenceMesh.panelLeft 0 = 0 := referenceMesh_endpoints.1
  simp only [HermiteData.polynomialData, referenceMesh_panel_width,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, hl, hv0]
  exact first_second_identity _ _ _ x heq

/-- Dividing by the origin zero preserves the derivative bounds. -/
theorem profile_div_coord_mem_origin {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 800)) :
    f₀ x / x ∈ Icc (-1 : ℝ) (-999 / 1000) := by
  have hcont := (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous
  have hdiff := contDiffOn_two_interpolatedProfile_exactSlopes.differentiableOn
    (by norm_num)
  obtain ⟨y, hy, heq⟩ := exists_deriv_eq_slope f₀ hx.1 hcont.continuousOn
    (hdiff.mono (show Ioo 0 x ⊆ Ioo (-10 : ℝ) 10 by
      intro z hz; constructor <;> linarith [hz.1, hz.2, hx.2]))
  have h := deriv_profile_mem_origin (show y ∈ Ioc (0 : ℝ) (1 / 800) from
    ⟨hy.1, hy.2.le.trans hx.2⟩)
  rwa [heq, (odd_interpolatedProfile exactSlopes).map_zero, sub_zero, sub_zero] at h

/-- On the final two panels, the first, second, and outgoing third jets have
uniform rational bounds. -/
theorem jets_mem_right (i : Fin 8000) (hi : 7998 ≤ i.val) {x : ℝ}
    (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    deriv f₀ x ∈ Icc (663 / 1000 : ℝ) (665 / 1000) ∧
      deriv (deriv f₀) x ∈ Icc (-1 : ℝ) 0 ∧
      ((((referenceInput exactSlopes).polynomialData referenceMesh).piece i
        ).derivative.derivative.derivative.eval x) ∈ Icc (-200 : ℝ) 200 := by
  have hcert := right_jet_check ⟨i.val - 7998, by omega⟩
  simp only [Nat.add_sub_cancel' hi] at hcert
  obtain ⟨_, _, hfx, hfxx⟩ := ranges_mem_actual i hx hpanel
  have ht := thirdRange_mem_actual i x
  have hlo := (Rat.cast_le (K := ℝ)).mpr hcert.1
  have hhi := (Rat.cast_le (K := ℝ)).mpr hcert.2.1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hlo hhi
  exact ⟨⟨hlo.trans hfx.1, hfx.2.trans (by linarith [hhi])⟩,
    ⟨(show (-1 : ℝ) ≤ _ by exact_mod_cast hcert.2.2.1).trans hfxx.1,
    hfxx.2.trans (by exact_mod_cast hcert.2.2.2.1)⟩,
    ⟨(show (-200 : ℝ) ≤ _ by exact_mod_cast hcert.2.2.2.2.1).trans ht.1,
    ht.2.trans (by exact_mod_cast hcert.2.2.2.2.2)⟩⟩

/-- The right endpoint region is covered by precisely the final two outgoing panels. -/
theorem exists_right_endpoint_panel {x : ℝ} (hx : x ∈ Ico (3999 / 400 : ℝ) 10) :
    ∃ i : Fin 8000, 7998 ≤ i.val ∧
      x ∈ Ico (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_Ico (by norm_num)
    (show x ∈ Ico (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) from
      ⟨by rw [referenceMesh_endpoints.1]; linarith [hx.1], by
        simpa only [referenceMesh_endpoints.2] using hx.2⟩)
  refine ⟨i, ?_, hi⟩
  have hr : x < ((i.val : ℝ) + 1) / 800 := by
    simpa only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
      Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi.2
  have h : (7998 : ℝ) < (i.val : ℝ) + 1 := by linarith [hx.1]
  have h' : 7998 < i.val + 1 := by exact_mod_cast h
  omega

/-- Dividing out the endpoint zero gives the same positive bounds as the first jet. -/
theorem profile_div_endpoint_mem_right {x : ℝ} (hx : x ∈ Ico (3999 / 400 : ℝ) 10) :
    f₀ x / (x - 10) ∈ Icc (663 / 1000 : ℝ) (665 / 1000) := by
  have hcont := (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous
  have hdiff := contDiffOn_two_interpolatedProfile_exactSlopes.differentiableOn
    (by norm_num)
  obtain ⟨y, hy, heq⟩ := exists_deriv_eq_slope f₀ hx.2 hcont.continuousOn
    (hdiff.mono (show Ioo x 10 ⊆ Ioo (-10 : ℝ) 10 by
      intro z hz; exact ⟨by linarith [hx.1, hz.1], hz.2⟩))
  obtain ⟨i, hi, hp⟩ := exists_right_endpoint_panel
    (show y ∈ Ico (3999 / 400 : ℝ) 10 from ⟨hx.1.trans hy.1.le, hy.2⟩)
  have h := (jets_mem_right i hi ⟨by linarith [hx.1, hy.1], hy.2⟩
    ⟨hp.1, hp.2.le⟩).1
  have hzero : f₀ 10 = 0 := interpolatedProfile_eq_zero exactSlopes (by norm_num)
  rw [heq, hzero, zero_sub] at h
  have he : f₀ x / (x - 10) = -f₀ x / (10 - x) := by cas
  rwa [he]

end

end DeGregorio.Stability.Refined.Canonical
