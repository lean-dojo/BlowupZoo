/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.DerivativeChecks
public import DeGregorio.Profiles.NonlinearWeightBounds.Profile
public meta import DeGregorio.Profiles.NonlinearWeightBounds.Profile
public import CAS.Numerics.Tactic
public import CAS.CEGA

/-!
# Bounds for the derivative weight

Finite profile checks give a logarithmic derivative bound and a cross-weight
margin for the canonical profile.
-/

/-!
## Integer controls for the derivative weight

The logarithmic checks bound the nearest-endpoint profile ratio by `4/3`.
The cross-weight check certifies `-1225 f + 4 x³ - 400 x ≥ 0`. Both use the
existing nodal arrays and subtract the complete slope-error radius.
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Splines GlobalReplay

/-- Three times the Bernstein controls of `x³ - 100 x`, scaled by `800³`. -/
def crossPolynomialControl (i : ℕ) (k : Fin 4) : ℤ :=
  cubicDifferentialControl 1 0 0 0 ((i : ℤ) ^ 3 - 64000000 * i)
    (3 * (i : ℤ) ^ 2 - 64000000) (3 * i) 1 k

/-- A lower control for the cross-weight margin, scaled by `800³ * denominator`. -/
def crossLower (i : ℕ) (k : Fin 4) : ℤ :=
  640000 * differentialLower (-1225) 0 0 0 i k + 4 * denominator * crossPolynomialControl i k

/-- Two profile-ratio checks and the cross-weight check on one closed panel. -/
def PsiPanelCheck (i : ℕ) : Prop :=
  (∀ k, 0 ≤ differentialLower (-4) 3 0 (if i < 4000 then 0 else 8000) i k) ∧
    (∀ k, 0 ≤ differentialLower (-4) (-3) 0 (if i < 4000 then 0 else 8000) i k) ∧
    (∀ k, 0 ≤ crossLower i k)

instance (i : ℕ) : Decidable (PsiPanelCheck i) := by
  unfold PsiPanelCheck
  infer_instance

end DeGregorio.Profiles.NonlinearWeightBounds
end

/-!
## Finite certificate replay of the derivative-weight bounds

The natural-number checks `psiPanelPairCheck` cover all 8000 closed panels. Each gives both
logarithmic profile controls and the cross-weight margin, including the full slope uncertainty.
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Numerics

private theorem pairValue_crossForms (i : ℕ) :
    pairValue (crossForms i).control0 = crossPolynomialControl i 0 ∧
      pairValue (crossForms i).control1 = crossPolynomialControl i 1 ∧
      pairValue (crossForms i).control2 = crossPolynomialControl i 2 ∧
      pairValue (crossForms i).control3 = crossPolynomialControl i 3 := by
  simp only [crossPolynomialControl, cubicDifferentialControl_apply_zero,
    cubicDifferentialControl_apply_one, cubicDifferentialControl_apply_two,
    cubicDifferentialControl_apply_three, ControlForms.control0, ControlForms.control1,
    ControlForms.control2, ControlForms.control3, crossForms, pairValue_pairSmul,
    pairValue_pairAdd]
  simp only [pairValue, Nat.mul_eq]
  push_cast
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem psiPanelCheck_of_pair {i : ℕ} (hi : i < 8000) (h : psiPanelPairCheck i = true) :
    PsiPanelCheck i := by
  have hc : ((cond (Nat.blt i 4000) 0 8000 : ℕ) : ℤ) = if i < 4000 then 0 else 8000 := by
    by_cases h4 : i < 4000
    · rw [show Nat.blt i 4000 = true from Nat.blt_eq.mpr h4, ite_eq_left h4]
      rfl
    · rw [show Nat.blt i 4000 = false from Bool.eq_false_iff.mpr fun e ↦ h4 (Nat.blt_eq.mp e),
        ite_eq_right h4]
      rfl
  simp only [psiPanelPairCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, c0⟩, c1⟩, c2⟩, c3⟩ := h
  refine ⟨lowerNonneg_spec hi h1 hc, lowerNonneg_spec hi h2 hc, ?_⟩
  obtain ⟨x0, x1, x2, x3⟩ := pairValue_lowerControls_le hi (-1225) 0 0 0
  obtain ⟨q0, q1, q2, q3⟩ := pairValue_crossForms i
  have key {l q : ℕ × ℕ} {k : Fin 4} (hl : pairValue l ≤ differentialLower (-1225) 0 0 0 i k)
      (hq : pairValue q = crossPolynomialControl i k) (h : pairNonneg (crossPair l q) = true) :
      0 ≤ crossLower i k := by
    rw [pairNonneg_iff, crossPair, pairValue_pairAdd, pairValue_pairSmul, pairValue_pairSmul, hq,
      Nat.mul_eq] at h
    unfold crossLower
    push_cast at h
    linarith
  intro k
  fin_cases k
  exacts [key x0 q0 c0, key x1 q1 c1, key x2 q2 c2, key x3 q3 c3]

/-- Every closed panel satisfies both profile-ratio checks and the cross-weight margin. -/
theorem all_psi_panels : ∀ i : Fin 8000, PsiPanelCheck i.val := by
  intro i
  apply psiPanelCheck_of_pair i.isLt
  have hi := i.isLt
  rcases (by omega : i.val < 4000 ∨ 4000 ≤ i.val) with h | h
  · rcases (by omega : i.val < 1000 ∨ (1000 ≤ i.val ∧ i.val < 2000) ∨
      (2000 ≤ i.val ∧ i.val < 3000) ∨ 3000 ≤ i.val) with h' | h' | h' | h'
    · exact natAll_range_spec psi_panel_pairs_0 (by omega) (by omega)
    · exact natAll_range_spec psi_panel_pairs_1 h'.1 (by omega)
    · exact natAll_range_spec psi_panel_pairs_2 h'.1 (by omega)
    · exact natAll_range_spec psi_panel_pairs_3 h' (by omega)
  · rcases (by omega : i.val < 5000 ∨ (5000 ≤ i.val ∧ i.val < 6000) ∨
      (6000 ≤ i.val ∧ i.val < 7000) ∨ 7000 ≤ i.val) with h' | h' | h' | h'
    · exact natAll_range_spec psi_panel_pairs_4 h (by omega)
    · exact natAll_range_spec psi_panel_pairs_5 h'.1 (by omega)
    · exact natAll_range_spec psi_panel_pairs_6 h'.1 (by omega)
    · exact natAll_range_spec psi_panel_pairs_7 h' (by omega)

end DeGregorio.Profiles.NonlinearWeightBounds
end

/-!
## Soundness of the derivative-weight controls

The profile differential controls bound its nearest-endpoint logarithmic ratio.
The cross-weight polynomial is cubic, so its four Bernstein controls certify
whole closed panels, including both support endpoints.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Splines GlobalReplay Set

local notation "f" => interpolatedProfile exactSlopes

/-- The checked profile ratio is bounded by `4/3` after multiplication by the
nearest-endpoint distance. The statement includes interior spline knots. -/
theorem min_mul_abs_profile_deriv_le_of_psiPanelCheck (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (hc : PsiPanelCheck i.val) :
    min x (10 - x) * |deriv f x| ≤ (4 / 3 : ℝ) * (-f x) := by
  let c : ℤ := if i.val < 4000 then 0 else 8000
  have hlo := differential_nonneg_of_integer (-4) 3 0 c i hx hpanel hc.1
  have hhi := differential_nonneg_of_integer (-4) (-3) 0 c i hx hpanel hc.2.1
  norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at hlo hhi
  have habs : |(x - (c : ℝ) / 800) * deriv f x| ≤ (4 / 3 : ℝ) * (-f x) := by
    rw [abs_le]
    constructor <;> linarith
  have hd : min x (10 - x) ≤ |x - (c : ℝ) / 800| := by
    dsimp only [c]
    split_ifs
    · simpa only [Int.cast_zero, zero_div, sub_zero, abs_of_pos hx.1] using min_le_left x (10 - x)
    · norm_num only [Int.cast_ofNat, show (8000 : ℝ) / 800 = 10 by norm_num]
      rw [abs_of_neg (sub_neg.mpr hx.2)]
      linarith [min_le_right x (10 - x)]
  rw [abs_mul] at habs
  exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans habs

private theorem cross_margin_nonneg_of_controls (n A B da db D : ℝ) {z : ℝ}
    (hz : z ∈ Icc 0 1)
    (hc : ∀ k, 0 ≤ 640000 * hermiteDifferentialControl (-1225 : ℝ) 0 0 0 A B da db k +
      4 * D * cubicDifferentialControl (1 : ℝ) 0 0 0 (n ^ 3 - 64000000 * n)
        (3 * n ^ 2 - 64000000) (3 * n) 1 k) :
    0 ≤ -784000000 * hermiteValue 1 A B da db z +
      4 * D * ((n + z) ^ 3 - 64000000 * (n + z)) := by
  let C := 3 * (B - A) - 2 * da - db
  let F := 2 * (A - B) + da + db
  have hcontrols : ∀ k, 0 ≤ cubicDifferentialControl (1 : ℝ) 0 0 0
      (-784000000 * A + 4 * D * (n ^ 3 - 64000000 * n))
      (-784000000 * da + 4 * D * (3 * n ^ 2 - 64000000))
      (-784000000 * C + 4 * D * (3 * n)) (-784000000 * F + 4 * D) k := by
    intro k
    convert hc k using 1
    fin_cases k <;> simp only [hermiteDifferentialControl, cubicDifferentialControl, C, F] <;> cas
  have h := cubic_differential_nonneg_of_controls 1 0 0 0
    (-784000000 * A + 4 * D * (n ^ 3 - 64000000 * n))
    (-784000000 * da + 4 * D * (3 * n ^ 2 - 64000000))
    (-784000000 * C + 4 * D * (3 * n)) (-784000000 * F + 4 * D) hz hcontrols
  convert h using 1
  unfold hermiteValue C F
  cas

private theorem cast_crossPolynomialControl (i : ℕ) (k : Fin 4) :
    (crossPolynomialControl i k : ℝ) =
      cubicDifferentialControl (1 : ℝ) 0 0 0 ((i : ℝ) ^ 3 - 64000000 * i)
        (3 * (i : ℝ) ^ 2 - 64000000) (3 * i) 1 k := by
  fin_cases k <;> simp [crossPolynomialControl, cubicDifferentialControl]

/-- The integer margin certifies the cubic profile comparison on a
whole closed panel, with no loss at a support endpoint. -/
private theorem cross_margin_nonneg_of_psiPanelCheck (i : Fin 8000) {x : ℝ}
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (hc : PsiPanelCheck i.val) : 0 ≤ -1225 * f x + 4 * x ^ 3 - 400 * x := by
  let z := (x - referenceMesh.panelLeft i) / (1 / 800)
  have hz : z ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hpanel.1) (by norm_num)
    · apply (div_le_one (by norm_num : (0 : ℝ) < 1 / 800)).mpr
      linarith [referenceMesh_panel_width i, hpanel.2]
  have hcoord : (i.val : ℝ) + z = 800 * x := by
    change (i.val : ℝ) + (x - (i.val : ℝ) / 800) / (1 / 800) = 800 * x
    cas
  have hcontrols (k : Fin 4) :
      0 ≤ 640000 * hermiteDifferentialControl (-1225 : ℝ) 0 0 0
        (800 * (valueInteger i.val : ℝ)) (800 * (valueInteger (i.val + 1) : ℝ))
        ((denominator : ℝ) * exactSlopes i.castSucc)
        ((denominator : ℝ) * exactSlopes i.succ) k +
      4 * (denominator : ℝ) * cubicDifferentialControl (1 : ℝ) 0 0 0
        ((i.val : ℝ) ^ 3 - 64000000 * i.val)
        (3 * (i.val : ℝ) ^ 2 - 64000000) (3 * i.val) 1 k := by
    have h := differentialLower_le_exact (-1225) 0 0 0 i k
    norm_num only [Int.cast_zero, Int.cast_neg, Int.cast_ofNat, sub_zero] at h
    have he : hermiteDifferentialControl (-1225 : ℝ) 0 0 (i.val : ℤ)
        (800 * (valueInteger i.val : ℝ)) (800 * (valueInteger (i.val + 1) : ℝ))
        ((denominator : ℝ) * exactSlopes i.castSucc)
        ((denominator : ℝ) * exactSlopes i.succ) k =
      hermiteDifferentialControl (-1225 : ℝ) 0 0 0
        (800 * (valueInteger i.val : ℝ)) (800 * (valueInteger (i.val + 1) : ℝ))
        ((denominator : ℝ) * exactSlopes i.castSucc)
        ((denominator : ℝ) * exactSlopes i.succ) k := by
      fin_cases k <;> simp [hermiteDifferentialControl, cubicDifferentialControl]
    rw [he] at h
    have hcert : (0 : ℝ) ≤ crossLower i.val k := by exact_mod_cast hc.2.2 k
    simp only [crossLower, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      cast_crossPolynomialControl, Int.cast_natCast] at hcert
    linarith
  have h := cross_margin_nonneg_of_controls i.val
    (800 * (valueInteger i.val : ℝ)) (800 * (valueInteger (i.val + 1) : ℝ))
    ((denominator : ℝ) * exactSlopes i.castSucc)
    ((denominator : ℝ) * exactSlopes i.succ) denominator hz hcontrols
  have hf : hermiteValue 1 (800 * (valueInteger i.val : ℝ))
      (800 * (valueInteger (i.val + 1) : ℝ))
      ((denominator : ℝ) * exactSlopes i.castSucc)
      ((denominator : ℝ) * exactSlopes i.succ) z = (800 * denominator : ℝ) * f x := by
    unfold interpolatedProfile
    rw [(referenceInput exactSlopes).compactOddProfile_eq_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1 i hpanel]
    simp only [HermiteData.polynomialData, hermitePolynomial_eval,
      referenceMesh_panel_width, referenceInput, all_values_eq]
    change _ = (800 * denominator : ℝ) * hermiteValue (1 / 800)
      ((valueInteger i.val : ℝ) / denominator) ((valueInteger (i.val + 1) : ℝ) / denominator)
      (exactSlopes i.castSucc) (exactSlopes i.succ) z
    unfold hermiteValue denominator
    cas
  rw [hf, hcoord] at h
  have he : -784000000 * ((800 * denominator : ℝ) * f x) +
      4 * (denominator : ℝ) * ((800 * x) ^ 3 - 64000000 * (800 * x)) =
      (800 ^ 3 * denominator : ℝ) * (-1225 * f x + 4 * x ^ 3 - 400 * x) := by cas
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num [denominator])

end DeGregorio.Profiles.NonlinearWeightBounds
end
end

/-!
## Quantitative bounds for the canonical derivative weight

A `4/3` bound for the nearest-endpoint profile ratio combines with the explicit
kernel contribution `5/3` to give logarithmic constant three. The cubic
comparison `-1225 f + 4 x³ - 400 x ≥ 0` gives cross-weight constant `7/4`.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles

open Set NonlinearWeightBounds _root_.DeGregorio.LinearStability

local notation "f" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f

private theorem derivative_kernel_logBound {x : ℝ} (hx : x ∈ Ioo 0 10) :
    min x (10 - x) * (100 + x ^ 2) / (x * (100 - x ^ 2)) ≤ (5 / 3 : ℝ) := by
  have hx0 := hx.1.ne'
  have hV : 0 < 100 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rcases le_or_gt x 5 with h | h
  · rw [min_eq_left (by linarith)]
    have he : x * (100 + x ^ 2) / (x * (100 - x ^ 2)) =
        (100 + x ^ 2) / (100 - x ^ 2) := by cas
    rw [he, div_le_iff₀ hV]
    nlinarith [hx.1]
  · rw [min_eq_right (by linarith)]
    have hxm : 10 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hxp : 10 + x ≠ 0 := ne_of_gt (by linarith [hx.1])
    have he : (10 - x) * (100 + x ^ 2) / (x * (100 - x ^ 2)) =
        (100 + x ^ 2) / (x * (10 + x)) := by cas
    rw [he, div_le_iff₀ (mul_pos hx.1 (by linarith))]
    nlinarith

private theorem derivative_logBound_of_profile {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hprofile : min x (10 - x) * |deriv f x| ≤ (4 / 3 : ℝ) * (-f x)) :
    min x (10 - x) * |deriv ψ x| ≤ 3 * ψ x := by
  have hf := interpolatedProfile_exactSlopes_neg hx
  have hψ : 0 < ψ x := derivativeEnergyWeight_pos hx hf
  have hd : 0 ≤ min x (10 - x) := le_min hx.1.le (sub_pos.mpr hx.2).le
  have hx0 := hx.1.ne'
  have hV : 0 < 100 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hp : |min x (10 - x) * deriv f x / f x| ≤ (4 / 3 : ℝ) := by
    rw [abs_div, abs_mul, abs_of_nonneg hd, abs_of_neg hf, div_le_iff₀ (neg_pos.mpr hf)]
    exact hprofile
  have hk0 : 0 ≤ min x (10 - x) * (100 + x ^ 2) / (x * (100 - x ^ 2)) := by
    exact div_nonneg (mul_nonneg hd (by positivity)) (mul_pos hx.1 hV).le
  have he : min x (10 - x) * deriv ψ x / ψ x =
      -(min x (10 - x) * deriv f x / f x) -
        min x (10 - x) * (100 + x ^ 2) / (x * (100 - x ^ 2)) := by
    rw [deriv_derivativeEnergyWeight_exactSlopes hx]
    unfold derivativeEnergyWeight
    have hfne := hf.ne
    have hVne := hV.ne'
    cas
  have habs : |min x (10 - x) * deriv ψ x / ψ x| ≤ 3 := by
    rw [he]
    have h := abs_add_le (-(min x (10 - x) * deriv f x / f x))
      (-(min x (10 - x) * (100 + x ^ 2) / (x * (100 - x ^ 2))))
    simp only [abs_neg, abs_of_nonneg hk0, ← sub_eq_add_neg] at h
    linarith [derivative_kernel_logBound hx]
  rw [abs_div, abs_mul, abs_of_nonneg hd, abs_of_pos hψ] at habs
  exact (div_le_iff₀ hψ).mp habs

/-- The canonical derivative weight has logarithmic constant at most three
on its entire open support. All knots are covered by the closed-panel replay. -/
theorem logBound_derivativeEnergyWeight_exactSlopes_three {x : ℝ} (hx : x ∈ Ioo 0 10) :
    min x (10 - x) * |deriv ψ x| ≤ 3 * ψ x := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨hx.1.le, hx.2.le⟩)
  exact derivative_logBound_of_profile hx
    (min_mul_abs_profile_deriv_le_of_psiPanelCheck i hx hi (all_psi_panels i))

/-- The cross-weight margin is a proved cubic comparison on the closed support. -/
private theorem crossWeight_margin_exactSlopes_nonneg {x : ℝ} (hx : x ∈ Icc 0 10) :
    0 ≤ -1225 * f x + 4 * x ^ 3 - 400 * x := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rwa [referenceMesh_endpoints.1, referenceMesh_endpoints.2])
  exact cross_margin_nonneg_of_psiPanelCheck i hi (all_psi_panels i)

/-- A uniform upper comparison with `x⁻²` for the derivative weight. -/
theorem sq_mul_derivativeEnergyWeight_exactSlopes_le {x : ℝ} (hx : x ∈ Ioo 0 10) :
    x ^ 2 * ψ x ≤ (49 / 16 : ℝ) := by
  have hf := interpolatedProfile_exactSlopes_neg hx
  have hx0 := hx.1.ne'
  have hfne := hf.ne
  have he : (-400 * f x) * (49 / 16 - x ^ 2 * ψ x) =
      -1225 * f x + 4 * x ^ 3 - 400 * x := by
    unfold derivativeEnergyWeight
    cas
  have hs : 0 < -400 * f x := by linarith
  have h := nonneg_of_mul_nonneg_right
    (he.symm ▸ crossWeight_margin_exactSlopes_nonneg ⟨hx.1.le, hx.2.le⟩) hs
  linarith

/-- The upper comparison retains the spatial dependence of the Hilbert weight
`ψ₁`, for use in the nonlinear curvature coefficient. -/
theorem derivativeEnergyWeight_div_comparisonPsi_exactSlopes_le
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    ψ x / comparisonPsi x ≤ (1225 / 388 : ℝ) / (1 + x ^ 2 / 100) := by
  have hx0 := hx.1.ne'
  have hd : 0 < (97 / 100 : ℝ) * (1 + x ^ 2 / 100) := by positivity
  have he : ψ x / comparisonPsi x =
      (x ^ 2 * ψ x) / ((97 / 100 : ℝ) * (1 + x ^ 2 / 100)) := by
    unfold comparisonPsi
    cas
  rw [he]
  calc
    _ ≤ (49 / 16 : ℝ) / ((97 / 100) * (1 + x ^ 2 / 100)) :=
      div_le_div_of_nonneg_right (sq_mul_derivativeEnergyWeight_exactSlopes_le hx) hd.le
    _ = _ := by cas

/-- The canonical cross multiplier is at most `7/4` on the whole open support. -/
theorem abs_mul_sqrt_derivativeEnergyWeight_exactSlopes_le {x : ℝ} (hx : x ∈ Ioo 0 10) :
    |x| * √(ψ x) ≤ (7 / 4 : ℝ) := by
  have hψ : 0 < ψ x := derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)).mp
  rw [mul_pow, sq_abs, Real.sq_sqrt hψ.le]
  convert sq_mul_derivativeEnergyWeight_exactSlopes_le hx using 1
  norm_num

end DeGregorio.Profiles
end
end
